import Mathlib.Probability.ConditionalProbability

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators

/-- If successive numbered opportunities have mark probability at most `p`,
also conditional on an earlier success, the probability of two successes is
at most `N² p²`. The hypotheses can be checked on a padded exposure schedule;
the estimate makes no independence claim after conditioning on the path. -/
theorem measure_two_successes_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (N : ℕ) (p : ℝ≥0∞)
    (hit : Fin N → Set Ω) (hM : ∀ i, MeasurableSet (hit i))
    (hfirst : ∀ i, μ (hit i) ≤ p)
    (hnext : ∀ ⦃i j : Fin N⦄, i < j → μ[hit j | hit i] ≤ p) :
    μ {ω | ∃ i j : Fin N, i < j ∧ ω ∈ hit i ∧ ω ∈ hit j} ≤ (N : ℝ≥0∞)^2 * p^2 := by
  classical
  let events (a : Fin N × Fin N) : Set Ω := {ω | a.1 < a.2 ∧ ω ∈ hit a.1 ∧ ω ∈ hit a.2}
  have hE : {ω | ∃ i j : Fin N, i < j ∧ ω ∈ hit i ∧ ω ∈ hit j} = ⋃ a, events a := by
    ext ω
    simp [events]
  rw [hE]
  calc
    μ (⋃ a, events a) ≤ ∑ a, μ (events a) := measure_iUnion_fintype_le μ events
    _ ≤ ∑ _ : Fin N × Fin N, p^2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases ha : a.1 < a.2
      · have he : events a = hit a.1 ∩ hit a.2 := by ext ω; simp [events, ha]
        rw [he, ← cond_mul_eq_inter (hM a.1) (hit a.2) μ, pow_two]
        exact mul_le_mul' (hnext ha) (hfirst a.1)
      · have he : events a = ∅ := by ext ω; simp [events, ha]
        simp [he]
    _ = _ := by simp [pow_two, mul_assoc]

end LorentzMirror.Retention
