import LorentzMirror.Homogenization.AmbientCurrentErrorReport
import LorentzMirror.Homogenization.RootedCurrentSignDisintegration

open MeasureTheory
open scoped Classical BigOperators Matrix unitInterval ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Conditional on the actual original frozen marks, matches and cuts,
the uniform spatial average of the independently signed centered
incidence errors is bounded by the finite fair-profile arrow error. -/
theorem centeredIncidenceError_signIntegral_le_report
    (n : ℕ) (hb : 0 < b) (L K M : ℕ) (slope : ℝ) (z : MarkedCutSample d)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) {clip : ℝ} (hclip : 0 ≤ clip) :
    let anchor : Site d := fun _ => -((B*b^n/2 : ℕ) : ℤ)
    let sites := cellSites anchor (B*b^n)
    let c := (internalBonds sites).restrict z.2
    let V := sampleVolume sites c
    let select := fullBoxMomentCoreRule anchor hb L K M slope c
    ((∑ r : AmbientCell d (b^n), ∫ bits, centeredIncidenceError (B := B) L M K slope rank hr
      n a i N coeff clip r (z,bits) ∂commonSignLaw d) / Fintype.card (AmbientCell d (b^n))) ≤
    (2*(B : ℝ)^d) * ((∫ bits, V.fairProfileCurrentError select i N coeff clip
      (sharedFairProfile V rank hr (z.1,bits)) ∂commonSignLaw d) / sites.card) := by
  intro anchor sites c V select
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let μ := commonSignLaw d
  let U := CutVolume.mk (cube d (B*b^n)) z.2
  let ω := fun y => (z.1 y).2
  let raw := uncenteredMarkedGridCore (B := B) (b := b) L M K slope (fun y => (z.1 y).1) ω z.2 n
  let S (bits : State d → Bool) := sharedFairProfile V rank hr (z.1,bits)
  let F (r : AmbientCell d (b^n)) (u : FairProfile V.sites V.cuts) :=
    let η := profileEnvironment sites u.1
    let core := select (fun y => (u.1 y).1) (observedActiveBits V u)
    finiteIncidenceCurrentError V η core (V.pathSignsOfHalfSigns η u.2)
      (shiftState (ambientCellCorner B r) a) i N coeff clip
  let G := V.fairProfileCurrentError select i N coeff clip
  have hS : Measurable S :=
    (measurable_sharedFairProfile V rank hr).comp (measurable_const.prodMk measurable_id)
  letI : IsFiniteMeasure (μ.map S) := μ.isFiniteMeasure_map S
  have hf (r : AmbientCell d (b^n)) : Integrable (fun bits => F r (S bits)) μ := by
    have h : Integrable (F r) (μ.map S) := (SimpleFunc.ofFinite (F r)).integrable_of_isFiniteMeasure
    exact (integrable_map_measure (measurable_of_countable (F r)).aestronglyMeasurable hS.aemeasurable).mp h
  have hg : Integrable (fun bits => G (S bits)) μ := by
    have h : Integrable G (μ.map S) := (SimpleFunc.ofFinite G).integrable_of_isFiniteMeasure
    exact (integrable_map_measure (measurable_of_countable G).aestronglyMeasurable hS.aemeasurable).mp h
  have he (r : AmbientCell d (b^n)) :
      (∫ bits, centeredIncidenceError (B := B) L M K slope rank hr n a i N coeff clip r (z,bits) ∂μ) =
        ∫ bits, F r (S bits) ∂μ := by
    unfold centeredIncidenceError
    dsimp only
    rw [rebaseIncidenceError_integral_signs]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun bits => ambientIncidenceError_eq_sharedFairProfile
      (B := B) b n hb L K M slope z.2 z.1 bits rank hr
      (shiftState (ambientCellCorner B r) a) i N coeff clip
  change ((∑ r, ∫ bits, centeredIncidenceError (B := B) L M K slope rank hr
    n a i N coeff clip r (z,bits) ∂μ) / _) ≤ _
  simp_rw [he]
  change ((∑ r, ∫ bits, F r (S bits) ∂μ) / _) ≤ (2*(B : ℝ)^d) * ((∫ bits, G (S bits) ∂μ) / _)
  rw [← integral_finset_sum _ (fun r _ => hf r),← integral_div]
  conv_rhs => rw [← integral_div,← integral_const_mul]
  refine integral_mono ((integrable_finset_sum _ (fun r _ => hf r)).div_const _)
    ((hg.div_const _).const_mul _) ?_
  intro bits
  exact ambientFixedPortCurrentError_le V _ _ _ (NeZero.pos B) (pow_pos hb n)
    (cube_eq_cellSites_centered _ _).symm a i N coeff hclip

set_option maxHeartbeats 450000 in
/-- The squared outward-incidence error under the original rooted law
is bounded by the normalized signed-report arrow error. The sole
sampling factor is twice the base-cell volume. -/
theorem rootedIncidenceCurrentError_lintegral_le_report
    (n : ℕ) (hb : 0 < b) (L K M : ℕ) (slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) {clip : ℝ} (hclip : 0 ≤ clip)
    (p : ℝ) (rate : I) :
    let anchor : Site d := fun _ => -((B*b^n/2 : ℕ) : ℤ)
    let sites := cellSites anchor (B*b^n)
    let select := fullBoxMomentCoreRule (B := B) (top := n) anchor hb L K M slope
    (∫⁻ z, ENNReal.ofReal (rootedIncidenceCurrentError (B := B) (b := b)
      L M K slope rank hr n a i N coeff clip z) ∂rootedSignedLaw b d p rate) ≤
      ENNReal.ofReal (2*(B : ℝ)^d) *
        ENNReal.ofReal (∑ z : PositiveMomentReport sites p select, z.normalizedMass rate *
          ∑ e, physicalArrowCurrentError z.volume z.environment z.core z.orientation i N coeff clip e) := by
  intro anchor sites select
  have hvol : 0 < sites.card := by
    have hs : sites = cube d (B*b^n) := (cube_eq_cellSites_centered _ _).symm
    rw [hs,card_cube]
    exact pow_pos (Nat.mul_pos (NeZero.pos B) (pow_pos hb n)) d
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let T := commonSignLaw d
  let C := latticeCutLaw d rate
  let X := markedEnvironmentLaw d p
  letI : IsProbabilityMeasure X := by unfold X markedEnvironmentLaw; infer_instance
  let F (c : CutSample sites) (z : (Site d → Bool × Matching d) × (State d → Bool)) :=
    let V := sampleVolume sites c
    V.fairProfileCurrentError (select c) i N coeff clip (sharedFairProfile V rank hr z)
  let g (cut : PhysicalBond d → Bool) (z : (Site d → Bool × Matching d) × (State d → Bool)) :=
    F ((internalBonds sites).restrict cut) z
  have hF : Measurable (Function.uncurry F) := measurable_from_prod_countable_right fun c => by
    let V := sampleVolume sites c
    let G := V.fairProfileCurrentError (select c) i N coeff clip
    have hcost : Measurable G := measurable_of_countable G
    exact hcost.comp (measurable_sharedFairProfile V rank hr)
  have hg : Measurable (Function.uncurry g) := by
    let e (z : (PhysicalBond d → Bool) × (Site d → Bool × Matching d) × (State d → Bool)) :=
      ((internalBonds sites).restrict z.1,z.2)
    have he : Measurable e :=
      ((internalBonds sites).measurable_restrict.comp measurable_fst).prodMk measurable_snd
    convert hF.comp he using 1
    funext z
    rfl
  have hn (cut : PhysicalBond d → Bool) (z : (Site d → Bool × Matching d) × (State d → Bool)) :
      0 ≤ g cut z := by
    unfold g F fairProfileCurrentError
    simp only
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hi (cut : PhysicalBond d → Bool) (field : Site d → Bool × Matching d) :
      Integrable (fun bits => g cut (field,bits)) T := by
    let c := (internalBonds sites).restrict cut
    let V := sampleVolume sites c
    let S (bits : State d → Bool) := sharedFairProfile V rank hr (field,bits)
    let F := V.fairProfileCurrentError (select c) i N coeff clip
    have hS : Measurable S := (measurable_sharedFairProfile V rank hr).comp
      (measurable_const.prodMk measurable_id)
    letI : IsFiniteMeasure (T.map S) := T.isFiniteMeasure_map S
    have hF : Integrable F (T.map S) := (SimpleFunc.ofFinite F).integrable_of_isFiniteMeasure
    exact (integrable_map_measure (measurable_of_countable F).aestronglyMeasurable hS.aemeasurable).mp hF
  rw [rootedIncidenceCurrentError_lintegral_eq_cellAverage L M K slope rank hr n a i N coeff hclip p rate,
    PositiveMomentReport.normalized_currentError_ofReal_eq_commonLIntegral sites p rate select
      hvol rank hr i N coeff clip]
  let A (z : MarkedCutSample d) := ∫⁻ bits, ENNReal.ofReal (g z.2 (z.1,bits)) ∂T
  have hA : Measurable A := (hg.ennreal_ofReal.comp (by fun_prop :
    Measurable (fun y : MarkedCutSample d × (State d → Bool) => (y.1.2,y.1.1,y.2)))).lintegral_prod_right'
  have hm : (∫⁻ z, A z ∂markedCutSampleLaw d p rate) =
      ∫⁻ cut, ∫⁻ z : (Site d → Bool × Matching d) × (State d → Bool),
        ENNReal.ofReal (g cut z) ∂X.prod T ∂C := by
    unfold markedCutSampleLaw
    rw [lintegral_prod_symm A hA.aemeasurable]
    apply lintegral_congr
    intro cut
    exact (lintegral_prod (fun z => ENNReal.ofReal (g cut z))
      ((hg.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)).aemeasurable)).symm
  change _ ≤ ENNReal.ofReal (2*(B : ℝ)^d) * ((↑sites.card : ℝ≥0∞)⁻¹ * _)
  rw [← hm,← mul_assoc,← lintegral_const_mul _ hA]
  apply lintegral_mono
  intro z
  have h := centeredIncidenceError_signIntegral_le_report (B := B) n hb L K M slope z rank hr
    a i N coeff hclip
  have h' := ENNReal.ofReal_le_ofReal h
  change _ ≤ ENNReal.ofReal (2*(B : ℝ)^d * ((∫ bits, g z.2 (z.1,bits) ∂T) / sites.card)) at h'
  have hcast : ENNReal.ofReal ((∫ bits, g z.2 (z.1,bits) ∂T) / sites.card) =
      (↑sites.card : ℝ≥0∞)⁻¹ * A z := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hvol),ENNReal.ofReal_natCast,
      ofReal_integral_eq_lintegral_ofReal (hi z.2 z.1) (Filter.Eventually.of_forall fun bits => hn z.2 (z.1,bits)),
      div_eq_mul_inv,mul_comm]
  rw [ENNReal.ofReal_mul (by positivity),hcast] at h'
  simpa only [mul_assoc] using h'

/-- The same fixed-offset comparison, in the norm used for the
mean-square stationary-current limit. -/
theorem rootedIncidenceCurrentError_eLpNorm_le_report
    (n : ℕ) (hb : 0 < b) (L K M : ℕ) (slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) {clip : ℝ} (hclip : 0 ≤ clip)
    (p : ℝ) (rate : I) :
    let anchor : Site d := fun _ => -((B*b^n/2 : ℕ) : ℤ)
    let sites := cellSites anchor (B*b^n)
    let select := fullBoxMomentCoreRule (B := B) (top := n) anchor hb L K M slope
    eLpNorm (fun z => rootedFiniteResolventAt (B := B)
      L M K slope rank hr n a i z - clipIncidenceCurrent clip
        (rootedFinitePolynomialAt (B := B) L M K slope rank hr n a i N coeff z)) 2
        (rootedSignedLaw b d p rate) ≤
      (ENNReal.ofReal (2*(B : ℝ)^d) *
        ENNReal.ofReal (∑ z : PositiveMomentReport sites p select, z.normalizedMass rate *
          ∑ e, physicalArrowCurrentError z.volume z.environment z.core z.orientation i N coeff clip e)) ^
        (1/2 : ℝ) := by
  intro anchor sites select
  let f (z : RootedSignedSample b d) := rootedFiniteResolventAt (B := B)
    L M K slope rank hr n a i z - clipIncidenceCurrent clip
      (rootedFinitePolynomialAt (B := B) L M K slope rank hr n a i N coeff z)
  have hf : Measurable f :=
    (measurable_rootedFiniteResolventAt (B := B) L M K slope rank hr n a i).sub
      ((lipschitz_clipIncidenceCurrent clip).continuous.measurable.comp
        (measurable_rootedFinitePolynomialAt (B := B) L M K slope rank hr n a i N coeff))
  change eLpNorm f 2 _ ≤ _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have h (z : RootedSignedSample b d) :
      ‖f z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (rootedIncidenceCurrentError (B := B)
        L M K slope rank hr n a i N coeff clip z) := by
    change ‖f z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((f z)^2)
    rw [ENNReal.rpow_ofNat,Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  simp_rw [h]
  exact rootedIncidenceCurrentError_lintegral_le_report (B := B) n hb L K M slope rank hr
    a i N coeff hclip p rate

end LorentzMirror.Homogenization
