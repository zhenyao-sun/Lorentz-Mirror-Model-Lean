import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators ComplexConjugate

namespace LorentzMirror.Moments

/-- The two conditional-mean increments of a residual reveal are
antiparallel, with a factor in the unit interval. The second squared
increment is bounded by the negative cross increment. -/
theorem antiparallel_increment_bound (δ : ℂ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Complex.normSq (-(a : ℂ) * δ) ≤ -((-(a : ℂ) * δ) * conj δ).re := by
  have hsq : a * a ≤ a := by nlinarith
  have hn := Complex.normSq_nonneg δ
  calc
    _ = (a * a) * Complex.normSq δ := by
      rw [neg_mul, Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_ofReal]
    _ ≤ a * Complex.normSq δ := mul_le_mul_of_nonneg_right hsq hn
    _ = _ := by
      rw [mul_assoc, Complex.mul_conj]
      simp

/-- The same inequality after summing a finite weighted family of reveal
increments. This is the local covariance step of the two-source bound. -/
theorem sum_antiparallel_increment_bound {J : Type*} [Fintype J]
    (w α : J → ℝ) (δ η : J → ℂ)
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ α j ∧ α j ≤ 1)
    (he : ∀ j, η j = -(α j : ℂ) * δ j) :
    (∑ j, w j * Complex.normSq (η j)) ≤
      ∑ j, w j * (-((η j) * conj (δ j)).re) := by
  apply Finset.sum_le_sum
  intro j _
  rw [he j]
  exact mul_le_mul_of_nonneg_left (antiparallel_increment_bound (δ j) (ha j).1 (ha j).2) (hw j)

end LorentzMirror.Moments
