import LorentzMirror.Affine.SourceAffineParameters

open MeasureTheory Filter Set
open scoped Classical Topology BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention ClippedProbeScale
open _root_.LorentzMirror.Moments.CutVolume
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

set_option maxHeartbeats 1500000 in
/-- At the checked strong source witness, the true weighted face error
with the normalized dual prefactor has a positive power bound. -/
theorem eventually_ordered_sourceRoute_power (n b : ℕ)
    (hb : 16*(3^(n+3)+2) ≤ b) (hgap : 4*(n+3)*(12+30*(n+6)) < b)
    (s : ℝ) (hs : 0 < s) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hdepth : (1/20 : ℝ) < 2-c*Real.log ((2*((n+3 : ℕ) : ℝ)+1)^2)) (γ : ℝ)
    (hγ : γ < 1/80-c*Real.log ((2*((n+3 : ℕ) : ℝ)+1)^3))
    (witness : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
      FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (s*p*(box p:ℝ)) (ENNReal.ofReal (p^(n+3+2)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (q : I), (q : ℝ) = p → ∀ [NeZero (box p)]
      (anchor : Site (n+3)) (axis : Fin (n+3)),
      let B := box p
      let L := lineMarkQuota p
      let slice := expansionSliceQuota p
      let M := sourceTrailMarkQuota (n+3) p
      let K := Affine.depth c p
      let slope := s*p*(B:ℝ)
      let sites (top : ℕ) := cellSites anchor (B*b^top)
      let base (top : ℕ) := sampledCellBase (sites top) anchor B L slice M slope true
      let corners (top : ℕ) z := frontierCorners anchor B b top (base top z)
      let hb₀ : 0 < b := (by positivity : 0 < 16*(3^(n+3)+2)).trans_le hb
      let hb₃ : 3 ≤ b := (by decide : 3 ≤ 16*2).trans
        ((Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))).trans hb)
      let hbPow : 3 ≤ b^(n+3) := hb₃.trans (by simpa using Nat.pow_le_pow_right hb₀ (by omega : 1 ≤ n+3))
      let inside (top : ℕ) z := frontierCorners_inside (B := B) (top := top) anchor hb₀ (base top z)
      let face := B^(n+2) - 2*(slice*B^(n+1))
      let Q := (projectedCellCosts (n+3) L slope).2
      let R := (16*(n+3 : ℝ)*((10*Q+20)/face))*((B : ℝ)^(n+2))^2/(p*(B : ℝ)^(n+3))
      ∀ {Λ : Type} (cuts : Filter Λ) (rate : Λ → I), Tendsto (fun i => (rate i : ℝ)) cuts (𝓝 0) →
      ∀ embed : ∀ top c, (sampleVolume (sites top) c).Dart ↪ ℕ,
      OrderedUpper cuts (fun top i => R*
        ((∑ j : BoxFaceIndex (n+3) (b^top),
          ∫ z, fullBoxFaceWeight hb₀ hbPow (base top z.1) j *
            (signedBoxFaceCentered (corners top) (inside top) anchor j axis q K (embed top) z)^2
            ∂facePhysicalCoinsLaw (sites top) q (rate i)) / (((b^top : ℕ) : ℝ)^(n+3))))
        (C*p^γ) := by
  have hb₃ : 3 ≤ b := (by decide : 3 ≤ 16*2).trans
    ((Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))).trans hb)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdecay : ENNReal.ofReal (Real.exp (-Real.log 2)) ≤ 1/2 := by
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [← one_div,ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  obtain ⟨T,hroute⟩ := ordered_physicalFaceBudget hb₃ hb (Real.log 2) hlog hdecay
  obtain ⟨U,hU,hpower⟩ := physicalWeightedFacePower_eventually n b s c hc.le hc1 hdepth T γ hγ
  obtain ⟨X,hX,hpref⟩ := sourceRoute_normalizedPrefactor_le n s hs
  obtain ⟨hη,hcov⟩ := fullBoxCovarianceScale_eventually n b 2 s (by norm_num) hs hgap
  refine ⟨X*(2*(n+3 : ℝ))*U,by positivity,?_⟩
  filter_upwards [witness,hpower,hcov,eventually_source_route_parameters n b c hc] with p hw hpowers hcov hpar
  intro q hq _ anchor axis B L slice M K slope sites base corners hb₀ hb₃' hbPow inside face Q R Λ cuts rate hr embed
  subst p
  let N := B/(12*(n+3))
  let r := (flagLowerMass (n+3) q).toReal * B/(48*((n+3 : ℕ) : ℝ))
  let κ := -((n+3+2 : ℕ) : ℝ)*Real.log (q : ℝ)
  let ζ := (q : ℝ)^(1/20 : ℝ)
  obtain ⟨hp,hp8,hH,hB,hK,hm,hL,hS,hζ,hroom,hr0,hentropy,hκ,hkr,hexp,hseries⟩ := hpar
  obtain ⟨hslice,hslope,hface,_⟩ := hcov
  have hsmall : 4*(slice*B^(n+1)) ≤ B^(n+2) := by
    rw [show B^(n+2) = B*B^(n+1) by rw [← pow_succ'],← mul_assoc]
    exact Nat.mul_le_mul_right _ hS
  have hv (top : ℕ) : FullBoxWitnessBound anchor B b top q L slice M (s*((q : ℝ)*(B : ℝ)))
      (ENNReal.ofReal (Real.exp (-κ))) := by
    rw [hexp,← mul_assoc]
    exact hw anchor top
  have hweighted := hroute anchor q hp hp8
    hH hB L slice M N K hK s κ ζ r hs hr0 hκ
    hslice (by rw [← mul_assoc]; exact hslope)
    hL hsmall hη
    (fun a => (transverseAxis (by omega : 2 ≤ n+3) a)) (fun a => transverseAxis_ne (by omega) a)
    hζ hroom
    hentropy hseries hv axis cuts rate hr embed
  have hκpower : Real.exp (-κ) ≤ (q : ℝ)^(21/20 : ℝ) := by
    rw [hexp,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hp (hp8.trans (by norm_num)) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hbudget := (hpowers κ hκpower q axis rfl).2
  have hR : R ≤ X := hpref B L slice q hp hm (by simpa only [mul_assoc] using hL) hS
  have hR0 : 0 ≤ R := by dsimp [R,Q,projectedCellCosts]; positivity
  have htarget : 0 ≤ U*(q : ℝ)^γ := by positivity
  intro eps heps
  have he : 0 < eps/(R+1) := by positivity
  rw [min_eq_right hkr,hexp] at hweighted
  simp only [← mul_assoc,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] at hweighted
  filter_upwards [hweighted (eps/(R+1)) he] with i hi
  filter_upwards [hi] with top htop
  calc
    _ ≤ R * ((2*(n+3 : ℝ))*(U*(q : ℝ)^γ) + eps/(R+1)) := by
      apply mul_le_mul_of_nonneg_left _ hR0
      simp only [Nat.cast_pow]
      apply htop.trans
      simp only [mul_assoc]
      refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)) _
      apply mul_le_mul_of_nonneg_left _ (show 0 ≤ (n+3 : ℝ) by positivity)
      simpa only [mul_assoc,Nat.cast_add,Nat.cast_ofNat] using hbudget
    _ ≤ X*(2*(n+3 : ℝ))*U*(q : ℝ)^γ + eps := by
      have h₁ := mul_le_mul_of_nonneg_right hR
        (show 0 ≤ (2*(n+3 : ℝ))*(U*(q : ℝ)^γ) by positivity)
      have h₂ : R * (eps/(R+1)) ≤ eps := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith only [heps]
      linarith only [h₁,h₂]

end
end LorentzMirror.Affine.Raw
