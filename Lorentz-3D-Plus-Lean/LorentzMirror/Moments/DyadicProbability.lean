import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace LorentzMirror.Moments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The union bound for dyadic increments, applied to their powered sizes.
The random arrays and thresholds can depend on the compact time horizon. -/
theorem measure_dyadic_exceedance (μ : Measure Ω) (H : ℕ)
    (Z : (j : ℕ) → Fin (H * 2 ^ j) → Ω → ℝ≥0∞)
    (threshold M : ℕ → ℝ≥0∞)
    (hz : ∀ j i, AEMeasurable (Z j i) μ)
    (hp : ∀ j, threshold j ≠ 0) (ht : ∀ j, threshold j ≠ ∞)
    (hb : ∀ j i, (∫⁻ ω, Z j i ω ∂μ) ≤ M j) :
    μ (⋃ j : ℕ, ⋃ i : Fin (H * 2 ^ j), {ω | threshold j ≤ Z j i ω}) ≤
      ∑' j : ℕ, ((H * 2 ^ j : ℕ) : ℝ≥0∞) * (M j / threshold j) := by
  apply (measure_iUnion_le _).trans
  refine ENNReal.tsum_le_tsum fun j => (measure_iUnion_le _).trans ?_
  calc
    _ ≤ ∑' i : Fin (H * 2 ^ j), M j / threshold j := by
      apply ENNReal.tsum_le_tsum
      intro i
      exact (meas_ge_le_lintegral_div (hz j i) (hp j) (ht j)).trans (by gcongr; exact hb j i)
    _ = _ := by simp [tsum_fintype]

/-- A geometric bound on the level-wise failure probabilities can be summed
even when the events lie on a common, dependent path. -/
theorem measure_dyadic_exceedance_geometric (μ : Measure Ω)
    (bad : ℕ → Set Ω) (C ρ : ℝ≥0∞)
    (hb : ∀ j, μ (bad j) ≤ C * ρ ^ j) :
    μ (⋃ j, bad j) ≤ C * (1 - ρ)⁻¹ := by
  apply (measure_iUnion_le _).trans
  exact (ENNReal.tsum_le_tsum hb).trans_eq (by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric])

end LorentzMirror.Moments
