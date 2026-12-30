import LorentzMirror.Moments.PathCompactness
import LorentzMirror.Moments.DyadicProbability
import Mathlib.MeasureTheory.Measure.Tight

open MeasureTheory Set
open scoped ENNReal Topology

namespace LorentzMirror.Moments

variable {X E : Type*} [MetricSpace X] [MetricSpace E] [ProperSpace E]

def holderOnBall (x₀ : X) (n : ℕ) (C α : ℝ) : Set C(X, E) :=
  {f | ∀ s t, dist s x₀ ≤ n → dist t x₀ ≤ n → dist (f s) (f t) ≤ C * dist s t ^ α}

variable [MeasurableSpace C(X, E)]

/-- Common local Hölder bounds outside summable exceptional events imply
tightness of the whole path laws in the compact-open topology. -/
theorem tight_of_holder_on_balls (x₀ : X) (z₀ : E) {α : ℝ} (ha : 0 < α)
    {law : Set (Measure C(X, E))}
    (hzero : ∀ μ ∈ law, ∀ᵐ f ∂μ, f x₀ = z₀)
    (hmod : ∀ ε > (0 : ℝ≥0∞), ∃ (C : ℕ → ℝ) (b : ℕ → ℝ≥0∞),
      (∑' n, b n) ≤ ε ∧ ∀ μ ∈ law, ∀ n, μ (holderOnBall x₀ n (C n) α)ᶜ ≤ b n) :
    IsTightMeasureSet law := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2
  intro ε hε
  obtain ⟨C, b, hsum, hc⟩ := hmod ε hε
  let K : Set C(X, E) := {f | HolderOnBalls x₀ z₀ C α f}
  refine ⟨K, isCompact_holderOnBalls x₀ z₀ C ha, ?_⟩
  intro μ hμ
  have hz : μ {f : C(X, E) | f x₀ ≠ z₀} = 0 := by simpa [ae_iff] using hzero μ hμ
  have hset : Kᶜ = {f : C(X, E) | f x₀ ≠ z₀} ∪ ⋃ n, (holderOnBall x₀ n (C n) α)ᶜ := by
    ext f
    simp only [K, HolderOnBalls, holderOnBall, mem_compl_iff, mem_ofPred_eq,
      mem_union, mem_iUnion, not_and_or, not_forall]
  calc
    _ ≤ μ {f : C(X, E) | f x₀ ≠ z₀} + μ (⋃ n, (holderOnBall x₀ n (C n) α)ᶜ) := by
      rw [hset]
      exact measure_union_le _ _
    _ ≤ ∑' n, b n := by
      rw [hz, zero_add]
      exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (hc μ hμ))
    _ ≤ ε := hsum

end LorentzMirror.Moments
