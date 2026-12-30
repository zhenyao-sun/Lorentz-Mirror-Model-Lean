import LorentzMirror.Homogenization.PhysicalFluxExpectationReadouts
import LorentzMirror.Homogenization.RootedGraphLocalization

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

theorem integrable_rootedTestedTerminalMass_mul (L M K h p : ℝ) (rank : State d → ℕ)
    (rate : I) (W : Finset (Site d)) (ε : ℝ) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (φ : Space d → ℝ) (Z : RootedSignedSample b d → ℂ) (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1) :
    Integrable (fun z => Z z * rootedTestedTerminalMass (B := B) L M K h rank W ε f φ z)
      (rootedSignedLaw b d p rate) := by
  let μ := rootedSignedLaw b d p rate
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  let S := W ×ˢ (Finset.univ : Finset (Port d))
  let c (a : State d) := |φ (ε • rootedDartPosition (.inr a))|
  refine Integrable.of_bound
    (hZ.mul (measurable_rootedTestedTerminalMass (B := B) L M K h rank W ε f φ)).aestronglyMeasurable
    (|ε^(d-2)| * ∑ a ∈ S, c a) (Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hZb z)).trans
  unfold rootedTestedTerminalMass
  rw [norm_smul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)) (abs_nonneg _)
  split
  · split
    · rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (reportedWalkMean_norm_le f zero_le_one hf _ _)
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf a)
  · exact (norm_zero : ‖(0:ℂ)‖ = 0).le.trans (abs_nonneg _)

private theorem coreDeparture_memLp_two (L M K h p : ℝ) (rank : State d → ℕ)
    (rate : I) (i : Fin d) (a : State d) (A : ℝ≥0∞) (hA : A < ∞)
    (hFourth : (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank
      (.inl a) i 4 z) ∂rootedSignedLaw b d p rate) ≤ A) :
    MemLp (rootedCoreDepartureDisplacement (B := B) (b := b) L M K h rank a i) 2
      (rootedSignedLaw b d p rate) := by
  let μ := rootedSignedLaw b d p rate
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  let D := rootedCoreDepartureDisplacement (B := B) (b := b) L M K h rank a i
  have hD : Measurable D := measurable_rootedCoreDepartureDisplacement L M K h rank a i
  have he z : |D z|^4 = rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inl a) i 4 z := by
    unfold D rootedCoreDepartureDisplacement rootedInfiniteFluxSlotMoment
    split
    · rfl
    · norm_num
  apply (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mpr
  refine ⟨(hD.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun z => sq_nonneg (D z))).mpr ?_⟩
  calc
    _ ≤ ∫⁻ z, (1 + ENNReal.ofReal (|D z|^4)) ∂μ := by
      apply lintegral_mono
      intro z
      have hz : (D z)^2 ≤ 1+|D z|^4 := by
        rw [show |D z|^4 = (|D z|^2)^2 by ring,sq_abs]
        nlinarith [sq_nonneg ((D z)^2 - 1)]
      simpa only [ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1) (pow_nonneg (abs_nonneg _) _),
        ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hz
    _ = 1 + ∫⁻ z, ENNReal.ofReal (|D z|^4) ∂μ := by
      rw [lintegral_add_left measurable_const,lintegral_const,one_mul,measure_univ]
    _ < ∞ := by
      simp_rw [he]
      exact ENNReal.add_lt_top.mpr ⟨by simp, hFourth.trans_lt hA⟩

theorem integrable_coreCurrentDisplacement (L M K h p : ℝ) (rank : State d → ℕ)
    (rate : I) (i : Fin d) (a : State d) (A C : ℝ≥0∞) (hA : A < ∞) (hC : C < ∞)
    (J : State d → RootedSignedSample b d → ℝ) (hJ : ∀ a, Measurable (J a))
    (hFourth : (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank
      (.inl a) i 4 z) ∂rootedSignedLaw b d p rate) ≤ A)
    (hcore : (∫⁻ z, ENNReal.ofReal ((J a z)^2) ∂positiveObservedLaw b d p rate rank) ≤ C) :
    Integrable (fun z => J a (observePositiveSigns rank z) *
      rootedCoreDepartureDisplacement (B := B) L M K h rank a i z)
      (rootedSignedLaw b d p rate) := by
  let μ := rootedSignedLaw b d p rate
  let A₀ := J a ∘ observePositiveSigns rank
  have hobs := observePositiveSigns_preserves (b := b) p rate rank
  have hm : Measurable A₀ := (hJ a).comp hobs.measurable
  have hA₀ : MemLp A₀ 2 μ := by
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    refine ⟨(hm.pow_const 2).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun z => sq_nonneg (A₀ z))).mpr ?_⟩
    have h₀ := hobs.lintegral_comp (((hJ a).pow_const 2).ennreal_ofReal)
    exact h₀.trans_lt (hcore.trans_lt hC)
  exact memLp_one_iff_integrable.mp
    (hA₀.fun_mul (coreDeparture_memLp_two (B := B) L M K h p rank rate i a A hA hFourth))

/-- All physical compact-test readouts are integrable from the actual
source fourth moments and the observed core and terminal current squares. -/
theorem integrable_physicalFluxTestSlots (L M K h p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (rate : I) (hp : 0 < (rate : ℝ))
    (f : State d → ℂ) (ref : Port d) (hf : ∀ a, ‖f a‖ ≤ 1) (ε : ℝ) (hε : 0 < ε)
    (J : State d → RootedSignedSample b d → ℝ) (hJ : ∀ a, Measurable (J a))
    (Z : RootedSignedSample b d → ℂ) (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (A C : ℝ≥0∞) (hA : A < ∞) (hC : C < ∞)
    (hFourth : ∀ (a : PhysicalDart d) (i : Fin d),
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A)
    (hcore : ∀ t, (∫⁻ z, ENNReal.ofReal ((J t z)^2) ∂positiveObservedLaw b d p rate rank) ≤ C)
    (hterm : ∀ t, (∫⁻ z, positiveObservedTerminalCurrentSq (B := B) L M K h J t z
      ∂positiveObservedLaw b d p rate rank) ≤ C)
    (i : Fin d) (a : PhysicalDart d) :
    Integrable (fun z => Z z * (rootedLeadingAffineCoefficient (B := B) L M K h rank J i a z : ℂ) *
      (rootedGroundedWalkGradient (B := B) L M K h rank f a z / (ε : ℂ)))
      (rootedSignedLaw b d p rate) ∧
    Integrable (fun z => Z z * rootedHeadProduct (B := B) L M K h rank f J i a z)
      (rootedSignedLaw b d p rate) := by
  let μ := rootedSignedLaw b d p rate
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  let F := rootedLeadingAffineCoefficient (B := B) L M K h rank J i a
  let U (z : RootedSignedSample b d) := rootedGroundedWalkGradient (B := B) L M K h rank f a z / (ε : ℂ)
  have hobs := observePositiveSigns_preserves (b := b) p rate rank
  have hUm : Measurable U := (measurable_rootedGroundedWalkGradient (B := B) L M K h rank f a).div_const _
  have hUb (z : RootedSignedSample b d) : ‖U z‖ ≤ 2/ε := by
    unfold U
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hε.le]
    exact div_le_div_of_nonneg_right
      (norm_rootedGroundedWalkGradient_le (B := B) L M K h rank f hf a z) hε.le
  have hF : MemLp F 2 μ := by
    cases a with
    | inl a =>
      let J' := J a ∘ observePositiveSigns rank
      have hJm : Measurable J' := (hJ a).comp hobs.measurable
      have hJi : MemLp J' 2 μ := by
        apply (memLp_two_iff_integrable_sq hJm.aestronglyMeasurable).mpr
        refine ⟨(hJm.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
          (Eventually.of_forall fun z => sq_nonneg (J' z))).mpr ?_⟩
        exact (hobs.lintegral_comp (((hJ a).pow_const 2).ennreal_ofReal)).trans_lt ((hcore a).trans_lt hC)
      exact (coreDeparture_memLp_two (B := B) L M K h p rank rate i a A hA (hFourth (.inl a) i)).add hJi
    | inr a =>
      let F' := activeTerminalAffineCoefficient (B := B) L M K h rank J i a
      have hFm : Measurable F' := measurable_activeTerminalAffineCoefficient L M K h rank J hJ i a
      apply (memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).mpr
      refine ⟨(hFm.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun z => sq_nonneg (F' z))).mpr ?_⟩
      refine (uniform_terminalAffineCoefficient_sq_le (B := B) L M K h p rank hr hb rate hp
        J hJ i a A C (hFourth (.inr a) i) (hterm a)).trans_lt ?_
      have hA' := ENNReal.rpow_lt_top_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) hA.ne
      have hR' := ENNReal.rpow_lt_top_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num)
        (ENNReal.ofReal_ne_top (r := (rate : ℝ)))
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hR') hA',
        ENNReal.mul_lt_top (by norm_num) hC⟩
  refine ⟨((hF.ofReal.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).bdd_mul
    hZ.aestronglyMeasurable (Eventually.of_forall hZb)).mul_bdd hUm.aestronglyMeasurable
      (Eventually.of_forall hUb),?_⟩
  let X := rootedHeadProduct (B := B) L M K h rank f J i a
  have hX : Measurable X := measurable_rootedHeadProduct L M K h rank f ref J hJ i a
  have hXi : Integrable X μ := by
    cases a with
    | inl a =>
      let Y := rootedFluxCoreHeadValue (B := B) (b := b) L M K h rank f a
      have hYm : Measurable Y := measurable_rootedFluxCoreHeadValue L M K h rank f a ref
      have hY (z : RootedSignedSample b d) : ‖Y z‖ ≤ 1 := by
        dsimp only [Y,rootedFluxCoreHeadValue]
        cases rootedInfiniteArrowEnd (B := B) L M K h z (.inl a) with
        | inl t => exact norm_chartWalkMean_le _ _ _ zero_le_one hf
        | inr _ => simp [chartGroundedWalkMean]
      have hm := (integrable_coreCurrentDisplacement (B := B) L M K h p rank rate i a A C hA hC J hJ
        (hFourth (.inl a) i) (hcore a)).ofReal.mul_bdd hYm.aestronglyMeasurable
          (Eventually.of_forall hY)
      exact hm.congr (Eventually.of_forall fun z => (rootedHeadProduct_core_eq (B := B) L M K h rank
        f J i a z).symm)
    | inr a =>
      refine ⟨hX.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
      refine (lintegral_mono_ae (ae_rootedHeadProduct_terminal_le (B := B) L M K h p rank hr hb
        rate hp f ref hf J i a)).trans_lt ?_
      let F := positiveObservedTerminalCurrentSq (B := B) L M K h J a
      let D := fun z : RootedSignedSample b d => ENNReal.ofReal
        (rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inr a) i 2 z)
      have hFm : Measurable F := measurable_positiveObservedTerminalCurrentSq L M K h J hJ a
      change (∫⁻ z, (F ∘ observePositiveSigns rank) z + D z ∂μ) < ∞
      rw [lintegral_add_left (hFm.comp hobs.measurable)]
      exact ENNReal.add_lt_top.mpr ⟨(hobs.lintegral_comp hFm).trans_lt ((hterm a).trans_lt hC),
        ((rootedTerminalDeparture_secondMoment_le (B := B) L M K h p rank rate a i).trans
          (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hFourth (.inr a) i) (by norm_num)))).trans_lt
          (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
            (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA.ne))⟩
  exact hXi.bdd_mul hZ.aestronglyMeasurable (Eventually.of_forall hZb)

end LorentzMirror.Homogenization
