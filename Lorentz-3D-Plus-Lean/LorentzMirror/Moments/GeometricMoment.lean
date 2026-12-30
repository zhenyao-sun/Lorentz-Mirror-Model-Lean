import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

namespace LorentzMirror.Moments

private theorem geometric_weight_lower (n k : ℕ) (hk : k ≤ n) :
    (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (n + 2 : ℕ) : ℝ)) ^ k := by
  let x := (1 / (2 * (n + 2 : ℕ) : ℝ))
  have hn : (0 : ℝ) < 2 * (n + 2 : ℕ) := by positivity
  have hx : x ≤ 1 / 2 := by
    dsimp [x]
    apply (div_le_iff₀ hn).mpr
    push_cast
    nlinarith
  have hprod : (k : ℝ) * x ≤ 1 / 2 := by
    dsimp [x]
    rw [← mul_div_assoc, mul_one]
    apply (div_le_iff₀ hn).mpr
    push_cast
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    nlinarith
  have hbern := one_add_mul_le_pow (a := -x) (by linarith : (-2 : ℝ) ≤ -x) k
  change (1 / 2 : ℝ) ≤ (1 - x) ^ k
  rw [sub_eq_add_neg]
  exact (show (1 / 2 : ℝ) ≤ 1 + (k : ℝ) * -x by linarith).trans hbern

private theorem reflected_range_sum (M : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), M ((n + 2) - (j + 1))) =
      ∑ j ∈ Finset.range (n + 1), M (j + 1) := by
  calc
    _ = ∑ j ∈ Finset.range (n + 1), M ((n + 1 - 1 - j) + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have := Finset.mem_range.mp hj
      congr 1
      omega
    _ = _ := Finset.sum_range_reflect (fun j => M (j + 1)) (n + 1)

/-- Recover the diffusive single-time power estimate from the geometric-clock
moment estimate and stationarity's two-increment inequality. The weight
uses a cut rate of `1/(2N)`, so every summand up to `N-1` has weight at
least one half by Bernoulli's inequality. -/
theorem pointwise_moment_of_geometric {M : ℕ → ℝ} {r C T : ℝ}
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hM : ∀ n, 0 ≤ M n)
    (htriangle : ∀ N j : ℕ, 0 < j → j < N → M N ≤ T * (M j + M (N - j)))
    (n : ℕ)
    (hgeom :
      (∑ j ∈ Finset.range (n + 1),
        (1 - 1 / (2 * (n + 2 : ℕ) : ℝ)) ^ j * M (j + 1)) ≤
        C * (2 * (n + 2 : ℕ) : ℝ) ^ (1 + r / 2)) :
    M (n + 2) ≤ (8 * T * C * (2 : ℝ) ^ (1 + r / 2)) * ((n + 2 : ℕ) : ℝ) ^ (r / 2) := by
  let N : ℝ := ((n + 2 : ℕ) : ℝ)
  have hn : 0 < N := by positivity
  have h1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hx : (1 / 2 : ℝ) * (∑ j ∈ Finset.range (n + 1), M (j + 1)) ≤ C * (2 * N) ^ (1 + r / 2) := by
    refine le_trans ?_ hgeom
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (geometric_weight_lower n j (by
      have := Finset.mem_range.mp hj
      omega)) (hM _)
  have hsum :
      ((n + 1 : ℕ) : ℝ) * M (n + 2) ≤ 2 * T * (∑ j ∈ Finset.range (n + 1), M (j + 1)) := by
    calc
      _ = ∑ _ ∈ Finset.range (n + 1), M (n + 2) := by simp
      _ ≤ ∑ j ∈ Finset.range (n + 1), T * (M (j + 1) + M ((n + 2) - (j + 1))) := by
        apply Finset.sum_le_sum
        intro j hj
        exact htriangle (n + 2) (j + 1) (by omega) (by
          have := Finset.mem_range.mp hj
          omega)
      _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, reflected_range_sum]
        ring
  have hbound : ((n + 1 : ℕ) : ℝ) * M (n + 2) ≤
      (4 * T * C * (2 : ℝ) ^ (1 + r / 2)) * (N * N ^ (r / 2)) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn.le,
      Real.rpow_add hn, Real.rpow_one] at hx
    nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ 4 * T by positivity)]
  have hn2 : N ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
    dsimp [N]
    push_cast
    linarith
  have hm := mul_le_mul_of_nonneg_left hn2
    (show 0 ≤ (4 * T * C * (2 : ℝ) ^ (1 + r / 2)) * N ^ (r / 2) by positivity)
  apply le_of_mul_le_mul_left _ h1
  nlinarith only [hbound, hm]

end LorentzMirror.Moments
