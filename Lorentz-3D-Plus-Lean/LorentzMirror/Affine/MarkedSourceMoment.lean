import LorentzMirror.Affine.FullBoxScoreMoments
import LorentzMirror.Affine.MarkedSignedBulk
import LorentzMirror.Moments.FullBoxJumpScale
import LorentzMirror.Escape.Retention.FullBoxMomentWitnessInterface

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention ClippedProbeScale

/-- The fourth moment needed for the tagged bulk score, at the source's
actual geometric trail cap. The exponential leaf factor is p², and
the right side keeps the original mark and cut intensities. -/
theorem eventually_markedReferenceFourth_at_source (n b : ℕ)
    (hb : 16*(3^(n+3)+2) ≤ b) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ (anchor : Site (n+3)) (top : ℕ) (p₀ rate : I), (p₀ : ℝ) = p →
      ∀ (slope : ℝ) [NeZero (box p)],
      let B := box p
      let L := lineMarkQuota p
      let slice := expansionSliceQuota p
      let M := sourceTrailMarkQuota (n+3) p
      let sites := CutVolume.cellSites anchor (B*b^top)
      let base := sampledCellBase sites anchor B L slice M slope true
      let corners z := frontierCorners anchor B b top (base z)
      let inside z := frontierCorners_inside (B := B) (top := top) anchor
        (show 0 < b from (show 0 < 16*(3^(n+3)+2) by positivity).trans_le hb) (base z)
      let A : ℝ := 4 + (2*3^(n+3) : ℕ)*2
      let C := 2*b*B
      FullBoxWitnessBound anchor B b top p L slice M slope (ENNReal.ofReal (p^2)) →
      ∀ axis : Fin (n+3),
        (∫ w : MarkedSample sites × CutSample sites,
          let V := sampleVolume sites w.2
          let ω := profileEnvironment sites w.1
          let core := markedBulkCore corners inside w
          let S := V.pathSignsOfHalfSigns ω (V.markedProfileReferenceSigns w.1)
          ∑ e, (CutVolume.increment V ω core S axis (p₀ : ℝ) e)^4
          ∂markedFiniteLaw sites p₀ rate) ≤
        (p*(((C*b : ℕ) : ℝ)+2))^4 *
          (2*((n+3 : ℕ) : ℝ)*(p + (rate : ℝ))*sites.card + exteriorPortCount sites) +
        (2*p)^4 * (4*((n+3 : ℕ) : ℝ)*sites.card * (((C*b : ℕ) : ℝ)^4 * (2*A*(b : ℝ)^4*(p^2)^2))) := by
  let d := n+3
  let J : ℝ := Fintype.card (Matching d)
  have hd : 0 < d := by omega
  have hJ : 0 < J := by dsimp [J]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Matching d))
  have T : 0 < (1 : ℝ)/(2*((b : ℝ)^4+1)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num), Ioo_mem_nhdsGT T,
    logDensity_tendsto.eventually_ge_atTop (max 2 (96*d*J)),
    fullBoxJumpScale_of_cap_eventually d b hd (trailEncounterConstant d) (by unfold trailEncounterConstant trailBranchFactor; positivity)]
    with p hp hT hH hS
  intro anchor top p₀ rate hp₀ slope _ B L slice M sites base corners inside A C hW axis
  let N := B/(12*d)
  let c := (flagLowerMass d p).toReal * B/(48*d)
  let κ := -(2*Real.log p)
  obtain ⟨hB,_,hbudget,hc,hcost⟩ := hS
  have hp1 : p ≤ 1 := hp.2.le.trans (by norm_num)
  have hden := density_of_mem ⟨hp.1.le,hp1⟩
  have hκ : 0 < κ := by dsimp [κ]; linarith [Real.log_neg hp.1 (hp.2.trans (by norm_num))]
  have hExp : Real.exp (-κ) = p^2 := by
    rw [show -κ = (2:ℕ)*Real.log p by simp [κ],Real.exp_nat_mul,Real.exp_log hp.1]
  have hcκ : κ ≤ c := by
    have H : 2 ≤ logDensity p := (le_max_left ..).trans hH
    have H' : 96*(d : ℝ)*J ≤ logDensity p := (le_max_right ..).trans hH
    have hJ' : 0 < 48*(d : ℝ)*J := by positivity
    have hflag : (flagLowerMass d p).toReal = p/J := by
      rw [flagLowerMass,hden,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.1.le,ENNReal.toReal_inv,ENNReal.toReal_natCast]
      rfl
    dsimp only [c]
    rw [hflag,show p/J*(B : ℝ)/(48*(d : ℝ)) = (p*(B : ℝ))/(48*(d : ℝ)*J) by ring]
    apply (le_div_iff₀ hJ').mpr
    have he : κ * (48*(d : ℝ)*J) = (96*(d : ℝ)*J) * logDensity p := by dsimp [κ,logDensity]; ring
    rw [he]
    have h₁ := mul_le_mul_of_nonneg_right H' (show 0 ≤ logDensity p by linarith)
    have h₂ := pow_le_pow_left₀ (show 0 ≤ (1 : ℝ) by norm_num) (by linarith : 1 ≤ logDensity p) 2
    have h₃ : (1 : ℝ) ≤ logDensity p^2 := by simpa using h₂
    have h₄ := mul_nonneg (sub_nonneg.mpr h₃) (sq_nonneg (logDensity p))
    have h₅ : logDensity p*logDensity p ≤ logDensity p^4 := by nlinarith only [h₄]
    exact h₁.trans (h₅.trans (box_mul_bounds hp.1).1)
  have hsm : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2 := by
    rw [hExp,← show ENNReal.ofReal (1/2 : ℝ) = 1/2 by
      rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]]
    apply ENNReal.ofReal_le_ofReal
    have h := mul_nonneg hp.1.le (sub_nonneg.mpr hp1)
    linarith [hp.2]
  have hs : (b : ℝ)^4 * Real.exp (-min c κ) ≤ 1/2 := by
    rw [min_eq_right hcκ,hExp]
    have hP : (b : ℝ)^4 * p ≤ 1/2 := by
      have hh := (lt_div_iff₀ (show 0 < 2*((b : ℝ)^4+1) by positivity)).mp hT.2
      linarith [hp.1]
    exact (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hp.1.le (sub_nonneg.mpr hp1)] : p^2 ≤ p)
      (by positivity : 0 ≤ (b : ℝ)^4)).trans hP
  have hww : FullBoxWitnessBound anchor B b top p L slice M slope (ENNReal.ofReal (Real.exp (-κ))) := by
    rwa [hExp]
  have hbound := fullBox_increment_moment_of_witness p (hden.symm ▸ hp.1)
    (show 6 ≤ B by omega) hb hd (CutVolume.transverseAxis (by omega))
    (CutVolume.transverseAxis_ne (by omega)) L slice M N hbudget slope c κ hc hκ hsm hcost axis 4 hs anchor top rate hww
  dsimp only at hbound
  rw [hden,min_eq_right hcκ,hExp] at hbound
  let O (w : MarkedSample sites × CutSample sites) :=
    let V := sampleVolume sites w.2
    let ω := profileEnvironment sites w.1
    let core := markedBulkCore corners inside w
    V.orientationFromSigns ω core (V.pathSignsOfHalfSigns ω (V.markedProfileReferenceSigns w.1))
  have h₄ (x : ℝ) : |x|^(4 : ℕ) = x^4 := by
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]
  simp only [hp₀,C,A,CutVolume.increment]
  have hsigned := hbound O
  simp only [h₄] at hsigned
  refine (le_of_eq ?_).trans hsigned
  apply integral_congr_ae
  exact ae_of_all _ (fun _ => rfl)

end LorentzMirror.Affine.Raw
