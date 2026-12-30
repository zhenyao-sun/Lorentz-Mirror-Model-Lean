import LorentzMirror.Homogenization.PhysicalFluxHeadTail
import LorentzMirror.Homogenization.PhysicalFluxGrounding

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

/-- Restricting the physical product coefficient to a rare terminal
event gains its probability to the one-quarter power. The current
and displacement are not presumed independent of that event. -/
theorem lintegral_currentDisplacement_restrict_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Set Ω) (hE : MeasurableSet E)
    (J D : Ω → ℝ) (hJ : Measurable J) (hD : Measurable D) :
    (∫⁻ z in E, ENNReal.ofReal |J z| * ENNReal.ofReal |D z| ∂μ) ≤
      (∫⁻ z, ENNReal.ofReal ((J z)^2) ∂μ)^(1/2 : ℝ) *
        ((μ E)^(1/2 : ℝ) * (∫⁻ z, ENNReal.ofReal (|D z|^4) ∂μ)^(1/2 : ℝ))^(1/2 : ℝ) := by
  let f (z : Ω) := ENNReal.ofReal |J z|
  let g (z : Ω) := ENNReal.ofReal |D z|
  have hf : Measurable f := (continuous_abs.measurable.comp hJ).ennreal_ofReal
  have hg : Measurable g := (continuous_abs.measurable.comp hD).ennreal_ofReal
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict E) Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  simp only [Pi.mul_apply,ENNReal.rpow_ofNat] at hh
  have hleft :
      (∫⁻ z in E, f z^2 ∂μ) ≤ ∫⁻ z, ENNReal.ofReal ((J z)^2) ∂μ := by
    refine (lintegral_mono_set (Set.subset_univ E)).trans_eq ?_
    rw [Measure.restrict_univ]
    apply lintegral_congr
    intro z
    rw [← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  let χ (z : Ω) : ℝ≥0∞ := E.indicator (fun _ => 1) z
  have hχ : Measurable χ := measurable_const.indicator hE
  have hr := flux_current_times_displacement_sq_le μ χ g hχ.aemeasurable hg.aemeasurable
  have hχsq (z : Ω) : (χ z)^2 = χ z := by by_cases hz : z ∈ E <;> simp [χ,indicator_apply,hz]
  have hχmul (z : Ω) : χ z * (g z)^2 = E.indicator (fun w => (g w)^2) z := by
    by_cases hz : z ∈ E <;> simp [χ,indicator_apply,hz]
  have hχmass : (∫⁻ z, χ z ∂μ) = μ E := by
    unfold χ
    rw [lintegral_indicator hE,lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
  have hright :
      (∫⁻ z in E, g z^2 ∂μ) ≤ (μ E)^(1/2 : ℝ) * (∫⁻ z, ENNReal.ofReal (|D z|^4) ∂μ)^(1/2 : ℝ) := by
    simp_rw [hχmul,hχsq,lintegral_indicator hE,hχmass] at hr
    simpa only [g,← ENNReal.ofReal_pow (abs_nonneg _)] using hr
  exact hh.trans (mul_le_mul' (ENNReal.rpow_le_rpow hleft (by norm_num))
    (ENNReal.rpow_le_rpow hright (by norm_num)))

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- The head coefficient discarded at actual terminal incidences
is quantitatively negligible on the original physical law, with
the same uniform cell bound used for the grounding error. -/
theorem rootedCoreHeadProduct_grounding_le (L M K h p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (rate : I) (hpos : 0 < (rate : ℝ))
    (a : State d) (i : Fin d) (J : RootedSignedSample b d → ℝ) (hJ : Measurable J) (A : ℝ≥0∞)
    (hA : (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank
      (.inl a) i 4 z) ∂rootedSignedLaw b d p rate) ≤ A) :
    let μ := rootedSignedLaw b d p rate
    let D := rootedCoreDepartureDisplacement (B := B) (b := b) L M K h rank a i
    (∫⁻ z in {w | fluxGroundingDeparture (B := B) L M K h rank (.inl a) w},
      ENNReal.ofReal |J z| * ENNReal.ofReal |D z| ∂μ) ≤
      (∫⁻ z, ENNReal.ofReal ((J z)^2) ∂μ)^(1/2 : ℝ) *
        ((((1 + Fintype.card (WalkCellPort d B) : ℝ≥0∞) * ENNReal.ofReal (rate : ℝ)))^(1/2 : ℝ) *
          A^(1/2 : ℝ))^(1/2 : ℝ) := by
  intro μ D
  let E := {z : RootedSignedSample b d | fluxGroundingDeparture (B := B) L M K h rank (.inl a) z}
  have hE : MeasurableSet E := measurableSet_fluxGroundingDeparture L M K h rank (.inl a)
  have hh := lintegral_currentDisplacement_restrict_le μ E hE J D hJ
    (measurable_rootedCoreDepartureDisplacement L M K h rank a i)
  have he (z : RootedSignedSample b d) : |D z|^4 =
      rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inl a) i 4 z := by
    unfold D rootedCoreDepartureDisplacement rootedInfiniteFluxSlotMoment
    split
    · rfl
    · norm_num
  simp_rw [he] at hh
  exact hh.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
    (mul_le_mul' (ENNReal.rpow_le_rpow
      (fluxGroundingDeparture_mass_le (B := B) L M K h p rate hpos rank hr hb (.inl a)) (by norm_num))
      (ENNReal.rpow_le_rpow hA (by norm_num))) (by norm_num)))

end LorentzMirror.Homogenization
