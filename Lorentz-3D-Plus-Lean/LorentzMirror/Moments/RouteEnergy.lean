import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators

namespace LorentzMirror.Moments

variable {F E : Type*} [Fintype F] [Fintype E]

/-- Replacing a direct comparison by two grounded segments costs a factor of
at most two in quadratic energy. -/
theorem sq_drop_le_two_grounded (u v : ℝ) : (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
  nlinarith [sq_nonneg (u + v)]

/-- Weighted congestion bounds the energy of a routed flow. The coefficient
`a e f` is the signed use of original edge `e` by route `f`.
The cost counts repeated uses through the sum of squared coefficients. -/
theorem routed_flow_energy (a : E → F → ℝ) (w flow : F → ℝ) (C : ℝ)
    (ha : ∀ e f, a e f ≠ 0 → 1 ≤ (a e f) ^ 2)
    (hw : ∀ f, 0 < w f) (hCn : 0 ≤ C) (hC : ∀ e, ∑ f, (a e f) ^ 2 / w f ≤ C) :
    (∑ e, (∑ f, a e f * flow f) ^ 2) ≤
      C * ∑ f, w f * (flow f) ^ 2 * ∑ e, (a e f) ^ 2 := by
  classical
  have hs (e : E) :
      (∑ f, a e f * flow f) ^ 2 ≤ C * ∑ f, w f * (flow f) ^ 2 * (a e f / a e f) ^ 2 := by
    let U : F → ℝ := fun f => if a e f = 0 then 0 else √(w f) * flow f
    let W : F → ℝ := fun f => a e f / √(w f)
    have hz (f : F) : √(w f) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hw f))
    have hmul (f : F) : U f * W f = a e f * flow f := by
      dsimp [U, W]
      split
      · simp_all
      · field_simp [hz f]
    have hu (f : F) : U f ^ 2 = w f * (flow f) ^ 2 * (a e f / a e f) ^ 2 := by
      by_cases hf : a e f = 0
      · simp [U, hf]
      · simp [U, hf, mul_pow, Real.sq_sqrt (hw f).le]
    have hv (f : F) : W f ^ 2 = (a e f) ^ 2 / w f := by
      simp [W, div_pow, Real.sq_sqrt (hw f).le]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ U W
    simp_rw [hmul, hu, hv] at hcs
    exact hcs.trans (by
      nth_rw 1 [mul_comm]
      exact mul_le_mul_of_nonneg_right (hC e) (Finset.sum_nonneg fun f _ =>
        mul_nonneg (mul_nonneg (hw f).le (sq_nonneg _)) (sq_nonneg _)))
  calc
    _ ≤ ∑ e, C * ∑ f, w f * (flow f) ^ 2 * (a e f / a e f) ^ 2 :=
      Finset.sum_le_sum fun e _ => hs e
    _ = C * ∑ f, w f * (flow f) ^ 2 * ∑ e, (a e f / a e f) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hCn
      refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw f).le (sq_nonneg _))
      apply Finset.sum_le_sum
      intro e _
      by_cases hf : a e f = 0
      · simp [hf]
      · simpa only [div_self hf, one_pow] using ha e f hf

end LorentzMirror.Moments
