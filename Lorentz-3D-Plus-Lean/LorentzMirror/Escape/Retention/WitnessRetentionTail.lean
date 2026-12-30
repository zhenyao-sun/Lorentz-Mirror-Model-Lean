import LorentzMirror.Escape.Retention.CutRetention
import Mathlib.Analysis.SpecificLimits.Basic

namespace LorentzMirror.Retention

open MeasureTheory
open scoped BigOperators ENNReal

/-- The highest bad ancestor estimate yields a height-uniform
geometric bound over the retained chain. -/
theorem measure_not_retained_le_geometric {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (good : Ω → ℕ → Prop) {bottom top : ℕ} {r : ℝ≥0∞} (hr : r ≤ 1)
    (hbound : ∀ j ∈ Finset.Icc bottom top,
      μ {ω | ¬good ω j ∧ ∀ k ∈ Finset.Icc bottom top, j < k → good ω k} ≤ r^(2^j)) :
    μ {ω | ¬∀ j ∈ Finset.Icc bottom top, good ω j} ≤ r*(1-r)⁻¹ := by
  refine (measure_not_retained_le μ good (fun j => r^(2^j)) hbound).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.Icc bottom top, r^(j+1) := by
      exact Finset.sum_le_sum fun j _ => pow_le_pow_of_le_one zero_le hr Nat.lt_two_pow_self
    _ ≤ ∑' j : ℕ, r^(j+1) := ENNReal.sum_le_tsum _
    _ = _ := ENNReal.tsum_geometric_add_one r

/-- A uniform quadratic per-witness rate suffices for the
(o(p)) retained-chain error once the physical witness estimate
has been established. -/
theorem measure_not_retained_le_two_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (good : Ω → ℕ → Prop) {bottom top : ℕ} {r : ℝ≥0∞} (hr : r ≤ 1/2)
    (hbound : ∀ j ∈ Finset.Icc bottom top,
      μ {ω | ¬good ω j ∧ ∀ k ∈ Finset.Icc bottom top, j < k → good ω k} ≤ r^(2^j)) :
    μ {ω | ¬∀ j ∈ Finset.Icc bottom top, good ω j} ≤ 2*r := by
  refine (measure_not_retained_le_geometric μ good (hr.trans (by norm_num)) hbound).trans ?_
  have hh : (1/2:ℝ≥0∞) ≤ 1-r := by
    have h := tsub_le_tsub_left hr (1:ℝ≥0∞)
    norm_num at h
    simpa [one_div] using h
  have hi : (1-r)⁻¹ ≤ 2 := by
    have he := ENNReal.inv_le_inv.mpr hh
    norm_num at he
    exact he
  rw [mul_comm (2:ℝ≥0∞)]
  gcongr

end LorentzMirror.Retention
