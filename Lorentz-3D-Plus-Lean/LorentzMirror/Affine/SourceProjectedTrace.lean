import LorentzMirror.Affine.FullBoxScoreMoments
import LorentzMirror.Affine.FullBoxProjectedTrace
import LorentzMirror.Affine.OrderedMarkedBoundary
import LorentzMirror.Affine.OrderedLimit
import LorentzMirror.Affine.Depth
import LorentzMirror.Moments.FullBoxJumpScale
import LorentzMirror.Escape.Retention.FullBoxMomentWitnessInterface

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention ClippedProbeScale
open _root_.LorentzMirror.Moments.CutVolume

noncomputable section

set_option maxHeartbeats 400000

/-- The physical quadratic jump budget needed by the projected trace.
The short part retains the original mark and cut densities. -/
theorem eventually_fullBoxReferenceSquare_at_source (n b : ℕ)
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
          let core := V.retainedCore ω (sampleMark w.1) (corners w) (inside w)
          let S := V.pathSignsOfHalfSigns ω (V.markedProfileReferenceSigns w.1)
          ∑ e, (CutVolume.increment V ω core S axis (p₀ : ℝ) e)^2
          ∂markedFiniteLaw sites p₀ rate) ≤
        (p*(((C*b : ℕ) : ℝ)+2))^2 *
          (2*((n+3 : ℕ) : ℝ)*(p + (rate : ℝ))*sites.card + exteriorPortCount sites) +
        (2*p)^2 * (4*((n+3 : ℕ) : ℝ)*sites.card * (((C*b : ℕ) : ℝ)^2 * (2*A*(b : ℝ)^2*(p^2)^2))) := by
  let d := n+3
  let J : ℝ := Fintype.card (Matching d)
  have hd : 0 < d := by omega
  have hJ : 0 < J := by dsimp [J]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Matching d))
  have T : 0 < (1 : ℝ)/(2*((b : ℝ)^2+1)) := by positivity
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
  have hs : (b : ℝ)^2 * Real.exp (-min c κ) ≤ 1/2 := by
    rw [min_eq_right hcκ,hExp]
    have hP : (b : ℝ)^2 * p ≤ 1/2 := by
      have hh := (lt_div_iff₀ (show 0 < 2*((b : ℝ)^2+1) by positivity)).mp hT.2
      linarith [hp.1]
    exact (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hp.1.le (sub_nonneg.mpr hp1)] : p^2 ≤ p)
      (by positivity : 0 ≤ (b : ℝ)^2)).trans hP
  have hww : FullBoxWitnessBound anchor B b top p L slice M slope (ENNReal.ofReal (Real.exp (-κ))) := by
    rwa [hExp]
  have hbound := fullBox_increment_moment_of_witness p (hden.symm ▸ hp.1)
    (show 6 ≤ B by omega) hb hd (CutVolume.transverseAxis (by omega))
    (CutVolume.transverseAxis_ne (by omega)) L slice M N hbudget slope c κ hc hκ hsm hcost axis 2 hs anchor top rate hww
  dsimp only at hbound
  rw [hden,min_eq_right hcκ,hExp] at hbound
  let O (w : MarkedSample sites × CutSample sites) :=
    let V := sampleVolume sites w.2
    let ω := profileEnvironment sites w.1
    let core := V.retainedCore ω (sampleMark w.1) (corners w) (inside w)
    V.orientationFromSigns ω core (V.pathSignsOfHalfSigns ω (V.markedProfileReferenceSigns w.1))
  simp only [hp₀,C,A,CutVolume.increment]
  have hsigned := hbound O
  simp only [sq_abs] at hsigned
  refine (le_of_eq ?_).trans hsigned
  apply integral_congr_ae
  exact ae_of_all _ (fun _ => rfl)


open Homogenization

/-- Original-law annealed reference-square cost on the physical selector. -/
def annealedTraceReferenceSquare {d : ℕ} (sites : Finset (Site d)) (p : ℝ) (axis : Fin d) (rate : I)
    (select : ∀ cut : CutSample sites, BoxFlags (sampleVolume sites cut) →
      BoxBits (sampleVolume sites cut) → Finset (Site d)) : ℝ :=
  ∫ cut : CutSample sites, ∫ a, traceReferenceSquare (sampleVolume sites cut) (select cut) p axis a
    ∂fairProfileLaw (sampleVolume sites cut).sites (sampleVolume sites cut).cuts p ∂cutLaw sites rate

/-- The squared reference increments on the fair atoms have the
original marked-law expectation on the same post-cut volume. -/
theorem integral_traceReferenceSquare_eq_marked {d : ℕ}
    (sites : Finset (Site d)) (p : ℝ) (axis : Fin d) (rate : I)
    (select : ∀ cut : CutSample sites, BoxFlags (sampleVolume sites cut) →
      BoxBits (sampleVolume sites cut) → Finset (Site d)) :
    annealedTraceReferenceSquare sites p axis rate select =
    ∫ w : MarkedSample sites × CutSample sites,
      let V := sampleVolume sites w.2
      traceReferenceSquare V (select w.2) p axis ⟨w.1,V.markedProfileReferenceSigns w.1⟩
      ∂markedFiniteLaw sites p rate := by
  let f (w : MarkedSample sites × CutSample sites) :=
    let V := sampleVolume sites w.2
    traceReferenceSquare V (select w.2) p axis ⟨w.1,V.markedProfileReferenceSigns w.1⟩
  change _ = ∫ w, f w ∂markedFiniteLaw sites p rate
  rw [markedFiniteLaw,integral_prod_symm f Integrable.of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun cut => ?_)
  let V := sampleVolume sites cut
  let μ := fairProfileLaw V.sites V.cuts p
  let fst (a : VolumeFairProfile V) : MarkedSample sites := a.1
  let g (w : MarkedSample sites) := f (w,cut)
  have hm : μ.map fst = markedBoxLaw sites p := fairProfileLaw_map_fst V.sites V.cuts p
  change (∫ a, traceReferenceSquare V (select cut) p axis a ∂μ) = ∫ w, g w ∂markedBoxLaw sites p
  rw [← hm, integral_map (measurable_of_countable fst).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with a
  have he (u : VolumeFairProfile V) : traceReferenceSquare V (select cut) p axis u =
      p^2 * V.fairProfileDisplacementPower (select cut) axis 2 u := by
    simp only [traceReferenceSquare, fairProfileDisplacementPower, selectedTraceCore, mul_pow,
      ← Finset.mul_sum, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rfl
  change traceReferenceSquare V (select cut) p axis a =
    traceReferenceSquare V (select cut) p axis ⟨a.1,V.markedProfileReferenceSigns a.1⟩
  rcases a with ⟨w,s⟩
  rw [he,he]
  exact congrArg (fun t : ℝ => p^2*t)
    (V.fairProfileDisplacementPower_eq_of_same_matching (select cut) axis 2 w s
      (V.markedProfileReferenceSigns w))

/-- Source scale reference-square bound on exactly the full-box moment
core used by the physical projected trace. -/
theorem eventually_fullBoxTraceReferenceSquare_le (n b : ℕ)
    (hb : 16*(3^(n+3)+2) ≤ b) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ (anchor : Site (n+3)) (top : ℕ) (p₀ rate : I), (p₀ : ℝ) = p →
      ∀ (slope : ℝ) [NeZero (box p)],
      let B := box p
      let L := lineMarkQuota p
      let K := expansionSliceQuota p
      let M := sourceTrailMarkQuota (n+3) p
      let sites := cellSites anchor (B*b^top)
      let hb₀ : 0 < b := (show 0 < 16*(3^(n+3)+2) by positivity).trans_le hb
      let select := fullBoxMomentCoreRule (B := B) (top := top) anchor hb₀ L K M slope
      let A : ℝ := 4 + (2*3^(n+3) : ℕ)*2
      let C := 2*b*B
      FullBoxWitnessBound anchor B b top p L K M slope (ENNReal.ofReal (p^2)) →
      ∀ axis : Fin (n+3),
        annealedTraceReferenceSquare sites p₀ axis rate select ≤
        (p*(((C*b : ℕ) : ℝ)+2))^2 *
          (2*((n+3 : ℕ) : ℝ)*(p + (rate : ℝ))*sites.card + exteriorPortCount sites) +
        (2*p)^2 * (4*((n+3 : ℕ) : ℝ)*sites.card * (((C*b : ℕ) : ℝ)^2 * (2*A*(b : ℝ)^2*(p^2)^2))) := by
  filter_upwards [eventually_fullBoxReferenceSquare_at_source n b hb] with p hp
  intro anchor top p₀ rate hp₀ slope _ B L K M sites hb₀ select A C hW axis
  rw [integral_traceReferenceSquare_eq_marked]
  refine (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun w => ?_))).trans
    (hp anchor top p₀ rate hp₀ slope hW axis)
  let V := sampleVolume sites w.2
  let ω := profileEnvironment sites w.1
  let a : VolumeFairProfile V := ⟨w.1,V.markedProfileReferenceSigns w.1⟩
  let base := sampledCellBase sites anchor B L K M slope true (w.1,w.2)
  have hc : selectedTraceCore V (select w.2) a =
      V.retainedCore ω (sampleMark w.1) (frontierCorners anchor B b top base)
        (frontierCorners_inside anchor hb₀ base) :=
    fullBoxMomentCoreRule_observed anchor hb₀ L K M slope w.2 a
  let g (core : Finset (Site (n+3))) :=
    ∑ e, (CutVolume.increment V ω core (V.pathSignsOfHalfSigns ω a.2) axis p₀ e)^2
  exact congrArg g hc


/-- Source covariance times the squared dual norm of one projected
endpoint mean. -/
def sourceTraceMultiplier (n B b L K : ℕ) (slope : ℝ) : ℝ :=
  let face := B^((n+3)-1) - 2*(K*B^((n+3)-2))
  let A := (projectedCellCosts (n+3) L slope).1
  let Q := (projectedCellCosts (n+3) L slope).2
  2 * (1+4*((2*(n+3) : ℕ) : ℝ)*A) * (projectedCellFactor n b * ((10*Q+20)/face))

/-- The exact normalized trace budget after the volume and cut limits. -/
def sourceTraceOrderedBound (n B b L K : ℕ) (slope p : ℝ) : ℝ :=
  let D : ℝ := (n+3 : ℕ)
  let A : ℝ := 4 + (2*3^(n+3) : ℕ)*2
  let C := 2*b*B
  let short := (p*(((C*b : ℕ) : ℝ)+2))^2
  let long := (2*p)^2 * (4*D * (((C*b : ℕ) : ℝ)^2 * (2*A*(b : ℝ)^2*(p^2)^2)))
  sourceTraceMultiplier n B b L K slope * ((short*(2*D*p)+long)/p)

/-- The ordered cost for a family of actual full-box projections,
with volume first and positive cut rate second. -/
def HasOrderedFullBoxTrace {d B : ℕ} [NeZero B] (anchor : Site d) (b L K M : ℕ) (slope : ℝ)
    (sites : ℕ → Finset (Site d))
    (select : ∀ (top : ℕ) (cut : CutSample (sites top)),
      BoxFlags (sampleVolume (sites top) cut) → BoxBits (sampleVolume (sites top) cut) → Finset (Site d))
    (p : ℝ) (axis : Fin d) (bound : ℝ) : Prop :=
  ∃ P : ∀ top, MarkedTraceProjection (sites top) (select top),
    (∀ top, PhysicalFullBoxProjection (B := B) anchor b top L K M slope p (P top)) ∧
    ∀ {Λ : Type} (cuts : Filter Λ) (rate : Λ → I),
      Tendsto (fun i => (rate i : ℝ)) cuts (𝓝 0) →
      OrderedUpper cuts (fun top i => markedProjectedTraceCost (P top) p (rate i) axis) bound

/-- The original fair projected trace satisfies the quantitative ordered
bound at any of the checked common source witness parameters. -/
theorem eventually_ordered_fullBoxProjectedTrace_of_witness (n b : ℕ)
    (hb : 16*(3^(n+3)+2) ≤ b) (hb' : 4*(n+3)*(12+30*(n+6)) < b)
    (s : ℝ) (hs : 0 < s)
    (witness : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
      FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (s*p*(box p:ℝ)) (ENNReal.ofReal (p^2))) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] (anchor : Site (n+3)) (axis : Fin (n+3)),
      let B := box p
      let L := lineMarkQuota p
      let K := expansionSliceQuota p
      let M := sourceTrailMarkQuota (n+3) p
      let slope := s*p*(B:ℝ)
      let sites (top : ℕ) := cellSites anchor (B*b^top)
      let select (top : ℕ) := fullBoxMomentCoreRule (B := B) (top := top) anchor
        ((show 0 < 16*(3^(n+3)+2) by positivity).trans_le hb) L K M slope
      HasOrderedFullBoxTrace (B := B) anchor b L K M slope sites select p axis
        (sourceTraceOrderedBound n B b L K slope p) := by
  obtain ⟨hη,hscale⟩ := fullBoxCovarianceScale_eventually n b 2 s (by norm_num) hs hb'
  filter_upwards [witness, hscale, eventually_fullBoxTraceReferenceSquare_le n b hb,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hw hscl hsq hp
  intro _ anchor axis B L K M slope sites select
  obtain ⟨hK,hslope,hface,hbudget⟩ := hscl
  have hb₃ : 3 ≤ b := (by decide : 3 ≤ 16*2).trans
    ((Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))).trans hb)
  have hb₁ : 1 < b := by omega
  let F := sourceTraceMultiplier n B b L K slope
  let d := n+3
  let A : ℝ := 4 + (2*3^d : ℕ)*2
  let C := 2*b*B
  let short := (p*(((C*b : ℕ) : ℝ)+2))^2
  let long := (2*p)^2 * (4*(d : ℝ) * (((C*b : ℕ) : ℝ)^2 * (2*A*(b : ℝ)^2*(p^2)^2)))
  let q : I := ⟨p,hp.1.le,hp.2.le⟩
  have hfinite (top : ℕ) := exists_fullBox_projectedTrace_le n B b top hb₃ anchor p hp.1 L K M slope
    hK hslope axis hη hface hbudget
  choose P hP using hfinite
  refine ⟨P,fun top => (hP top).1,?_⟩
  intro Λ cuts rate hr eps heps
  let cost (top : ℕ) (r : I) :=
    (short*(2*(d : ℝ)*(p+(r : ℝ))*(sites top).card+exteriorPortCount (sites top)) +
      long*(sites top).card) / (p*(sites top).card)
  have hF : 0 ≤ F := by dsimp [F,sourceTraceMultiplier,projectedCellCosts,projectedCellFactor]; positivity
  have hupper (top : ℕ) (r : I) : markedProjectedTraceCost (P top) p r axis ≤ F * cost top r := by
    have hf := (hP top).2 r
    change markedProjectedTraceCost (P top) p r axis ≤
      F * (annealedTraceReferenceSquare (sites top) p axis r (select top) / (p*(sites top).card)) at hf
    refine hf.trans ?_
    apply mul_le_mul_of_nonneg_left _ hF
    apply div_le_div_of_nonneg_right _ (mul_nonneg hp.1.le (Nat.cast_nonneg _))
    refine (hsq anchor top q r rfl slope (hw anchor top) axis).trans_eq ?_
    dsimp only [q,cost,short,long,A,C,d]
    ring
  let limit := F * ((short*(2*(d : ℝ)*p)+long)/p)
  let atRate (r : ℝ) := F * ((short*(2*(d : ℝ)*(p+r))+long)/p)
  have hc : Tendsto (fun i => atRate (rate i)) cuts (𝓝 limit) := by
    have hcont : Continuous atRate := by unfold atRate; fun_prop
    have h : Tendsto (fun i => atRate (rate i)) cuts (𝓝 (atRate 0)) := (hcont.tendsto 0).comp hr
    simpa only [atRate,limit,add_zero] using h
  filter_upwards [(tendsto_order.mp hc).2 (limit+eps/2) (by linarith)] with i hi
  have hv : Tendsto (fun top => F * cost top (rate i)) atTop (𝓝 (atRate (rate i))) := by
    have hproj : Continuous (fun z : ℝ × ℝ => F*z.2) := by fun_prop
    have hvolume := markedSource_statistics_volume_limit anchor 0 B b (NeZero.pos B) hb₁
      p (rate i) 0 short long hp.1
    exact (hproj.tendsto _).comp hvolume
  have hlt : atRate (rate i) < limit + eps := hi.trans (by linarith)
  filter_upwards [(tendsto_order.mp hv).2 (limit+eps) hlt] with top htop
  exact (hupper top (rate i)).trans htop.le

end
end LorentzMirror.Affine.Raw
