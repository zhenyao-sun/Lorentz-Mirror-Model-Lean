import LorentzMirror.Homogenization.RareRoot.RootedComparisonSequence

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

variable {b d : ℕ} [NeZero b]

/-- Conditioning on the actual two-source event, before discarding
finite circuits through the distinguished root. -/
noncomputable def doubleSourceSignedPalm (p : ℝ) (rate : I) (a : State d) (rank : State d → ℕ) :
    Measure (RootedSignedSample b d) :=
  cond (rootedSignedLaw b d p rate) (rootedDoubleSourceProjection ⁻¹' doubleSourceEvent a rank)

def rootedReturning (a : State d) : Set (RootedSignedSample b d) :=
  rootedDoubleSourceProjection ⁻¹' {z | ¬ Nonreturning z.1.1 a}

theorem doubleSourceSignedPalm_returning_tendsto_zero
    (p : ℝ) (a : State d) (rank : State d → ℕ)
    (hθ : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (rates : ℕ → I) (hpos : ∀ j, 0 < (rates j:ℝ))
    (hrates : Tendsto (fun j => (rates j:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => doubleSourceSignedPalm p (rates j) a rank (rootedReturning (b := b) a))
      atTop (𝓝 0) := by
  have hθ' : 0 < (environmentLaw d p).real {ω | Nonreturning ω a} :=
    ENNReal.toReal_pos hθ (measure_ne_top _ _)
  have hT : Tendsto (fun j => (rates j:ℝ)) atTop (𝓝[>] 0) :=
    tendsto_inf.mpr ⟨hrates,tendsto_principal.mpr (Eventually.of_forall hpos)⟩
  have hmeas : MeasurableSet {z : DoubleSourceSample d | ¬ Nonreturning z.1.1 a} :=
    measurable_fst (measurable_fst (measurableSet_nonreturning a).compl)
  have he (j : ℕ) :
      doubleSourceSignedPalm p (rates j) a rank (rootedReturning (b := b) a) =
      cond (doubleSourceSampleLaw d p (rates j)) (doubleSourceEvent a rank)
        {z | ¬ Nonreturning z.1.1 a} := by
    let f := rootedDoubleSourceProjection (b := b) (d := d)
    have hf := rootedDoubleSourceProjection_preserves (b := b) (d := d) p (rates j)
    change ProbabilityTheory.cond (rootedSignedLaw b d p (rates j))
      (f ⁻¹' doubleSourceEvent a rank) (f ⁻¹' {z | ¬ Nonreturning z.1.1 a}) = _
    rw [cond_apply' (hf.measurable hmeas),cond_apply' hmeas,← preimage_inter,
      hf.measure_preimage (measurableSet_doubleSourceEvent a rank).nullMeasurableSet,
      hf.measure_preimage ((measurableSet_doubleSourceEvent a rank).inter hmeas).nullMeasurableSet]
  let ρ (rate : ℝ) := ∫ ω, 1 - (1-rate)^(circuitLength a ω - 1)
    ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})
  have hh := (physical_separated_fraction_tendsto_zero p a hθ').comp hT
  have hreal (j : ℕ) : (doubleSourceSignedPalm p (rates j) a rank (rootedReturning (b := b) a)).toReal =
      ρ (rates j:ℝ)/((environmentLaw d p).real {ω | Nonreturning ω a}+ρ (rates j:ℝ)) := by
    rw [he]
    exact doubleSourceEvent_cond_returning p a (rates j) (hpos j) rank hθ'
  have hval (j : ℕ) : doubleSourceSignedPalm p (rates j) a rank (rootedReturning (b := b) a) =
      ENNReal.ofReal (ρ (rates j:ℝ)/((environmentLaw d p).real {ω | Nonreturning ω a}+ρ (rates j:ℝ))) := by
    rw [← hreal j, ENNReal.ofReal_toReal]
    rw [he]
    exact measure_ne_top _ _
  have hconv := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
  simp_rw [hval]
  simpa only [ENNReal.ofReal_zero,Function.comp_def,ρ] using hconv

/-- Split the actual two-source law into its original escaping event
and the finite-circuit contamination, for any bounded terminal test. -/
theorem doubleSourceSignedPalm_lintegral_le
    (p : ℝ) (rate : I) (a : State d) (rank : State d → ℕ)
    (f : RootedSignedSample b d → ℝ≥0∞) (C : ℝ≥0∞) (hf : ∀ z, f z ≤ C) :
    (∫⁻ z, f z ∂doubleSourceSignedPalm p rate a rank) ≤
      (∫⁻ z, f z ∂escapingSignedPalm (b := b) p rate a rank) +
        C * doubleSourceSignedPalm p rate a rank (rootedReturning (b := b) a) := by
  let μ := rootedSignedLaw b d p rate
  let D := rootedDoubleSourceProjection (b := b) ⁻¹' doubleSourceEvent a rank
  let A := rootedDoubleSourceProjection (b := b) ⁻¹' {z | Nonreturning z.1.1 a}
  have hA : MeasurableSet A := (rootedDoubleSourceProjection_preserves p rate).measurable
    (measurable_fst (measurable_fst (measurableSet_nonreturning a)))
  have hAc : Aᶜ = rootedReturning (b := b) a := rfl
  change (∫⁻ z, f z ∂cond μ D) ≤ (∫⁻ z, f z ∂cond μ (D ∩ A)) + C * (cond μ D) Aᶜ
  rw [cond_apply' hA.compl]
  simp only [ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul]
  conv_lhs => rw [← Measure.restrict_inter_add_sdiff D hA,lintegral_add_measure,mul_add]
  refine add_le_add ?_ ?_
  · exact mul_le_mul' (ENNReal.inv_le_inv.mpr (measure_mono inter_subset_left)) le_rfl
  · calc
      _ ≤ (μ D)⁻¹ * (C * μ (D \ A)) := by
        gcongr
        calc
          _ ≤ ∫⁻ _ : RootedSignedSample b d, C ∂μ.restrict (D \ A) := lintegral_mono hf
          _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]
      _ = _ := by rw [Set.sdiff_eq]; ac_rfl

end LorentzMirror.Homogenization
