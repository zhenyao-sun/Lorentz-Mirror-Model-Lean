import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace LorentzMirror.Affine

variable {Ω : Type*} [Fintype Ω]

/-- An exact agreement coupling costs at most the square root of the mass of
its failure event times the joint second moment of the discrepancy.
Taking the observations to be squared energies gives the fourth-moment
comparison used in the marked-root and two-face calculations. -/
theorem sq_coupling_mean_bound (failure : Finset Ω) (w X Y : Ω → ℝ)
    (hw : ∀ o, 0 ≤ w o) (hagrees : ∀ o ∉ failure, X o = Y o) :
    (∑ o, (w o * X o - w o * Y o))^2 ≤
      (∑ o ∈ failure, w o) * ∑ o, w o * (X o - Y o)^2 := by
  classical
  have hsub (o : Ω) : w o * X o - w o * Y o = w o * (X o - Y o) := by ring
  have hsum : (∑ o, w o * (X o - Y o)) = ∑ o ∈ failure, w o * (X o - Y o) := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro o _ ho
    simp [hagrees o ho]
  let U (o : Ω) := √(w o)
  let Z (o : Ω) := √(w o) * (X o - Y o)
  have hm (o : Ω) : U o * Z o = w o * (X o - Y o) := by
    unfold U Z
    rw [← mul_assoc, ← sq, Real.sq_sqrt (hw o)]
  have hu (o : Ω) : U o ^ 2 = w o := Real.sq_sqrt (hw o)
  have hz (o : Ω) : Z o ^ 2 = w o * (X o - Y o)^2 := by
    simp [Z, mul_pow, Real.sq_sqrt (hw o)]
  have hh := Finset.sum_mul_sq_le_sq_mul_sq failure U Z
  simp only [hm, hu, hz] at hh
  simp_rw [hsub]
  rw [hsum]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun o _ _ =>
      mul_nonneg (hw o) (sq_nonneg _)) (Finset.sum_nonneg fun o _ => hw o))

/-- Squaring the face average equals averaging products of two uniform face
samples drawn with replacement. In particular the diagonal remains included. -/
theorem sq_face_average_eq_pair {F : Type*} [Fintype F]
    (z : F → ℝ) (μ : ℝ) :
    ((∑ f, (z f - μ)) / (Fintype.card F : ℝ))^2 =
      (∑ f, ∑ g, (z f - μ) * (z g - μ)) / (Fintype.card F : ℝ)^2 := by
  rw [div_pow]
  congr 1
  rw [pow_two, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _

end LorentzMirror.Affine
