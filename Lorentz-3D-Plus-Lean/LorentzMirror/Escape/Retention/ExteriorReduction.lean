import LorentzMirror.Escape.Retention.MarkedLaw

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

/-- Sum disjoint exterior reports after applying the fixed-exterior bound
on each report with enough arms. The remaining factor is the measure of
the arm event, so no count of exterior configurations is lost. -/
theorem measure_inter_exterior_le {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure Ω) [IsFiniteMeasure μ]
    (observe : Ω → X) (hm : Measurable observe) (good : Finset X)
    (late : Set Ω) (hl : MeasurableSet late) (c : ℝ≥0∞)
    (hfixed : ∀ x ∈ good, μ[late | observe ⁻¹' {x}] ≤ c) :
    μ (late ∩ observe ⁻¹' (good : Set X)) ≤ c * μ (observe ⁻¹' (good : Set X)) := by
  classical
  induction good using Finset.induction_on with
  | empty => simp
  | @insert x F hx ih =>
    have hset : observe ⁻¹' (↑(insert x F) : Set X) =
        (observe ⁻¹' {x}) ∪ (observe ⁻¹' (F : Set X)) := by
      ext a
      simp [Finset.mem_insert]
    let A := observe ⁻¹' ({x} : Set X)
    let B := observe ⁻¹' (F : Set X)
    have hA : MeasurableSet A := hm (measurableSet_singleton _)
    have hB : MeasurableSet B := hm F.finite_toSet.measurableSet
    have hd : Disjoint A B := by
      apply Set.disjoint_left.mpr
      intro a ha hb
      have he : observe a = x := ha
      exact hx (he ▸ hb)
    have hdl : Disjoint (late ∩ A) (late ∩ B) :=
      hd.mono Set.inter_subset_right Set.inter_subset_right
    have hfirst : μ (late ∩ A) ≤ c * μ A := by
      rw [Set.inter_comm,← cond_mul_eq_inter hA late μ]
      gcongr
      exact hfixed x (Finset.mem_insert_self x F)
    have hrest : μ (late ∩ B) ≤ c * μ B :=
      ih fun z hz => hfixed z (Finset.mem_insert_of_mem hz)
    rw [hset,Set.inter_union_distrib_left,measure_union hdl (hl.inter hB),
      measure_union hd hB,mul_add]
    exact add_le_add hfirst hrest

/-- Release the retained-data conditioning before applying the bound
over fixed sufficient-arm exteriors. This is the finite-measure closing
step of the late-return estimate. -/
theorem late_return_le_of_retained_arms {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (observe : Ω → X) (hm : Measurable observe) (good : Finset X)
    (late retained : Set Ω) (hl : MeasurableSet late)
    (c δ : ℝ≥0∞)
    (hunretained : μ retainedᶜ ≤ δ)
    (hcomparison : μ (late ∩ retained) ≤ 2 * μ (late ∩ observe ⁻¹' (good : Set X)))
    (hfixed : ∀ x ∈ good, μ[late | observe ⁻¹' {x}] ≤ c) :
    μ late ≤ δ + 2*c := by
  have hcover : late ⊆ retainedᶜ ∪ (late ∩ retained) := by
    intro x hx
    by_cases hr : x ∈ retained
    · exact Or.inr ⟨hx,hr⟩
    · exact Or.inl hr
  have hgood : μ (late ∩ observe ⁻¹' (good : Set X)) ≤ c :=
    (measure_inter_exterior_le μ observe hm good late hl c hfixed).trans (by
      calc
        _ ≤ c * 1 := by
          gcongr
          calc
            _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        _ = c := mul_one _)
  calc
    _ ≤ μ (retainedᶜ ∪ (late ∩ retained)) := measure_mono hcover
    _ ≤ μ retainedᶜ + μ (late ∩ retained) := measure_union_le _ _
    _ ≤ δ + 2*c := add_le_add hunretained (hcomparison.trans (by gcongr))

end LorentzMirror.Retention
