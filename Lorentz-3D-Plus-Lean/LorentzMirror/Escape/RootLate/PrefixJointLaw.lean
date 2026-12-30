import LorentzMirror.Escape.RootLate.PrefixComparison
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

variable {A : Type*} [Fintype A]

/-- Put the missing row mass on the absorbing outcome. -/
noncomputable def completeRow (P : A → ℝ) : Option A → ℝ
  | none => 1 - ∑ a, P a
  | some a => P a

theorem completeRow_sum (P : A → ℝ) : ∑ a, completeRow P a = 1 := by
  rw [Fintype.sum_option]
  change (1 - ∑ a, P a) + (∑ a, P a) = _
  ring

theorem completeRow_nonneg (P : A → ℝ) (hP : ∀ a, 0 ≤ P a) (h : ∑ a, P a ≤ 1)
    (a : Option A) : 0 ≤ completeRow P a := by
  cases a with
  | none => exact sub_nonneg.mpr h
  | some a => exact hP a

private noncomputable def commonMass (P Q : A → ℝ) : ℝ := ∑ a, min (P a) (Q a)

/-- Joint row of two probability rows. Put their common mass on equal
outcomes and pair their remaining masses independently. -/
noncomputable def jointRow (P Q : A → ℝ) (a b : A) : ℝ :=
  (if a = b then min (P a) (Q a) else 0) +
    (P a - min (P a) (Q a)) * (Q b - min (P b) (Q b)) / (1-commonMass P Q)

theorem jointRow_nonneg (P Q : A → ℝ) (hP : ∀ a, 0 ≤ P a) (hQ : ∀ a, 0 ≤ Q a)
    (hPs : ∑ a, P a = 1) (a b : A) : 0 ≤ jointRow P Q a b := by
  have hcommon : commonMass P Q ≤ 1 :=
    (Finset.sum_le_sum fun c _ => min_le_left (P c) (Q c)).trans_eq hPs
  apply add_nonneg
  · split <;> first | exact le_rfl | exact le_min (hP a) (hQ a)
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _))
      (sub_nonneg.mpr (min_le_right _ _))) (sub_nonneg.mpr hcommon)

private theorem residual_sum (P Q : A → ℝ) (hPs : ∑ a, P a = 1) :
    (∑ a, (P a - min (P a) (Q a))) = 1-commonMass P Q := by
  rw [Finset.sum_sub_distrib,hPs]
  rfl

theorem jointRow_sum_right (P Q : A → ℝ) (hPs : ∑ a, P a = 1)
    (hQs : ∑ a, Q a = 1) (a : A) : ∑ b, jointRow P Q a b = P a := by
  have hres : (∑ b, (Q b - min (P b) (Q b))) = 1-commonMass P Q := by
    rw [Finset.sum_sub_distrib,hQs]
    rfl
  simp only [jointRow,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,hres]
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ a)]
  by_cases h : 1-commonMass P Q = 0
  · have ha : P a - min (P a) (Q a) ≤ 0 :=
      (Finset.single_le_sum (f := fun b => P b - min (P b) (Q b))
        (fun b _ => sub_nonneg.mpr (min_le_left _ _)) (Finset.mem_univ a)).trans
        (by rw [residual_sum P Q hPs,h])
    simp only [h, mul_zero, div_zero, add_zero]
    exact le_antisymm (min_le_left _ _) (sub_nonpos.mp ha)
  · field_simp [h]
    ring

theorem jointRow_symm (P Q : A → ℝ) (a b : A) : jointRow P Q a b = jointRow Q P b a := by
  unfold jointRow commonMass
  by_cases h : a = b
  · subst b
    simp [min_comm,mul_comm]
  · simp [h,Ne.symm h,min_comm,mul_comm]

theorem jointRow_sum_left (P Q : A → ℝ) (hPs : ∑ a, P a = 1)
    (hQs : ∑ a, Q a = 1) (b : A) : ∑ a, jointRow P Q a b = Q b := by
  simp_rw [jointRow_symm P Q]
  exact jointRow_sum_right Q P hQs hPs b

theorem jointRow_diagonal (P Q : A → ℝ) (a : A) : jointRow P Q a a = min (P a) (Q a) := by
  rcases le_total (P a) (Q a) with h | h
  · simp [jointRow,min_eq_left h]
  · simp [jointRow,min_eq_right h]

variable (P Q : List A → A → ℝ)

/-- A cylinder weight for the joint finite history. Both transition
rows evaluate their own entire observed prefix. -/
noncomputable def jointWord (h k : List A) : List (A × A) → ℝ
  | [] => 1
  | (a,b) :: tail =>
    jointRow (P h) (Q k) a b * jointWord (h ++ [a]) (k ++ [b]) tail

noncomputable def wordWeight (R : List A → A → ℝ) (h : List A) : List A → ℝ
  | [] => 1
  | a :: tail => R h a * wordWeight R (h ++ [a]) tail

/-- Sum a joint cylinder over all right-hand completions of its word. -/
noncomputable def leftWordMarginal (h k : List A) : List A → ℝ
  | [] => 1
  | a :: tail => ∑ b,
      jointRow (P h) (Q k) a b * leftWordMarginal (h ++ [a]) (k ++ [b]) tail

/-- Sum a joint cylinder over all left-hand completions of its word. -/
noncomputable def rightWordMarginal (h k : List A) : List A → ℝ
  | [] => 1
  | b :: tail => ∑ a,
      jointRow (P h) (Q k) a b * rightWordMarginal (h ++ [a]) (k ++ [b]) tail

theorem leftWordMarginal_eq (hP : ∀ h, ∑ a, P h a = 1) (hQ : ∀ h, ∑ a, Q h a = 1)
    (h k word : List A) : leftWordMarginal P Q h k word = wordWeight P h word := by
  induction word generalizing h k with
  | nil => rfl
  | cons a t ih =>
    simp only [leftWordMarginal,wordWeight,ih]
    rw [← Finset.sum_mul,jointRow_sum_right _ _ (hP h) (hQ k)]

theorem rightWordMarginal_eq (hP : ∀ h, ∑ a, P h a = 1) (hQ : ∀ h, ∑ a, Q h a = 1)
    (h k word : List A) : rightWordMarginal P Q h k word = wordWeight Q k word := by
  induction word generalizing h k with
  | nil => rfl
  | cons b t ih =>
    simp only [rightWordMarginal,wordWeight,ih]
    rw [← Finset.sum_mul,jointRow_sum_left _ _ (hP h) (hQ k)]

theorem jointWord_nonneg (hP : ∀ h a, 0 ≤ P h a) (hQ : ∀ h a, 0 ≤ Q h a)
    (hPs : ∀ h, ∑ a, P h a = 1) (h k : List A) (word : List (A × A)) :
    0 ≤ jointWord P Q h k word := by
  induction word generalizing h k with
  | nil => exact zero_le_one
  | cons a t ih =>
    exact mul_nonneg (jointRow_nonneg _ _ (hP h) (hQ k) (hPs h) a.1 a.2) (ih _ _)

end LorentzMirror.Escape.RootLate
