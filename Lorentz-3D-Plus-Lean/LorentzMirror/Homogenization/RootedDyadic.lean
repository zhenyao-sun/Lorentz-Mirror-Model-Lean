import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset

namespace LorentzMirror.Homogenization

variable {E : Type*} [SeminormedAddCommGroup E]

private theorem norm_sub_le_sum_successive (M : ℕ → E) (N : ℕ) :
    ‖M N - M 0‖ ≤ ∑ j ∈ range N, ‖M (j + 1) - M j‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ← sub_add_sub_cancel (M (N + 1)) (M N) (M 0)]
    exact (norm_add_le _ _).trans (by linarith)

/-- Summation of the dyadic rooted comparison bounds from (25).
The second contribution uses the scale of the final cube. -/
theorem rooted_dyadic_telescope (M : ℕ → E) (N : ℕ) {C A B r : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ j < N, ‖M (j + 1) - M j‖ ≤ C * (A * r ^ j + B * (2 : ℝ) ^ j)) :
    ‖M N - M 0‖ ≤ C * (A / (1 - r) + B * (2 : ℝ) ^ N) := by
  have hgeo : ∑ j ∈ range N, r ^ j ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ (sub_pos.mpr hr')]
    rw [show 1 - r = -(r - 1) by ring, mul_neg, geom_sum_mul]
    linarith [pow_nonneg hr N]
  have htwo : ∑ j ∈ range N, (2 : ℝ) ^ j ≤ (2 : ℝ) ^ N := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    norm_num
  calc
    _ ≤ ∑ j ∈ range N, ‖M (j + 1) - M j‖ := norm_sub_le_sum_successive M N
    _ ≤ ∑ j ∈ range N, C * (A * r ^ j + B * (2 : ℝ) ^ j) :=
      sum_le_sum fun j hj => h j (mem_range.mp hj)
    _ = C * (A * (∑ j ∈ range N, r ^ j) + B * (∑ j ∈ range N, (2 : ℝ) ^ j)) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := by
      rw [show A / (1 - r) = A * (1 / (1 - r)) by ring]
      gcongr

/-- In dimension above two the zero-rate part of (25) decays geometrically
under doubling of the observation cube. -/
theorem rooted_dyadic_scale {d : ℕ} (hd : 2 < d) {R : ℝ} (hR : 0 < R) (j : ℕ) :
    (R * (2 : ℝ) ^ j) ^ (1 - (d : ℝ) / 2) =
      R ^ (1 - (d : ℝ) / 2) * ((2 : ℝ) ^ (1 - (d : ℝ) / 2)) ^ j ∧
      0 < ((2 : ℝ) ^ (1 - (d : ℝ) / 2)) ∧
      ((2 : ℝ) ^ (1 - (d : ℝ) / 2)) < 1 := by
  have ht : 1 - (d : ℝ) / 2 < 0 := by
    have hd' : (2 : ℝ) < d := by exact_mod_cast hd
    linarith
  refine ⟨?_, Real.rpow_pos_of_pos (by norm_num) _, Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) ht⟩
  rw [Real.mul_rpow hR.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    mul_comm (j : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]

end LorentzMirror.Homogenization
