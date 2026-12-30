import LorentzMirror.Escape.RootLate.BoxVariance
import LorentzMirror.Escape.RootLate.KilledEnergy

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d B : ℕ}

abbrev Row (hB : 0 < B) (j : Fin d) := {x : Grid d B // x j = ⟨0,hB⟩}

def rowEquiv (hB : 0 < B) (j : Fin d) : Grid d B ≃ Row hB j × Fin B where
  toFun x := (⟨Function.update x j ⟨0,hB⟩,by simp⟩,x j)
  invFun q := Function.update q.1.val j q.2
  left_inv x := by funext i; by_cases h : i = j <;> simp [h,Function.update_of_ne]
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      by_cases h : i = j
      · subst i
        simpa using q.1.property.symm
      · simp [h,Function.update_of_ne]
    · simp

theorem sum_grid_rows (hB : 0 < B) (j : Fin d) (F : Grid d B → ℝ) :
    ∑ x, F x = ∑ r : Row hB j, ∑ k : Fin B, F (Function.update r.val j k) := by
  calc
    _ = ∑ q : Row hB j × Fin B, F ((rowEquiv hB j).symm q) :=
      Fintype.sum_equiv (rowEquiv hB j) F _ (fun x => congrArg F ((rowEquiv hB j).symm_apply_apply x).symm)
    _ = _ := Fintype.sum_prod_type _

private theorem finiteMean_min {I : Type*} [Fintype I] (hI : 0 < Fintype.card I)
    (f : I → ℝ) (c : ℝ) :
    (∑ i, (f i - (∑ j, f j) / Fintype.card I)^2) ≤ ∑ i, (f i - c)^2 := by
  let m := (∑ j, f j) / (Fintype.card I:ℝ)
  have hI' : (Fintype.card I:ℝ) ≠ 0 := by exact_mod_cast hI.ne'
  have hm : (∑ i, (f i - m)) = 0 := by
    simp only [m,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
    <;> ring
  have he (i : I) : (f i-c)^2 = (f i-m)^2 + 2*(m-c)*(f i-m)+(m-c)^2 := by ring
  change (∑ i, (f i-m)^2) ≤ _
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,hm,mul_zero,add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- A row with a port grounded at its far end has the expected
order-B² Dirichlet bound, also for B=1. -/
theorem row_ground_variance (B : ℕ) (v : ℕ → ℝ) (hzero : v B = 0) :
    (∑ k ∈ Finset.range B, v k^2) ≤ (B:ℝ)^2 * ∑ k ∈ Finset.range B, (v (k+1)-v k)^2 := by
  calc
    _ ≤ ∑ _ ∈ Finset.range B, (B:ℝ) * ∑ k ∈ Finset.range B, (v (k+1)-v k)^2 := by
      refine Finset.sum_le_sum fun k hk => ?_
      have h := LorentzMirror.Moments.line_sq_difference_le B v
        (Finset.mem_range.mp hk).le (le_rfl : B ≤ B)
      simpa [hzero] using h
    _ = _ := by simp [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_two,mul_assoc]

/-- The mean minimizes the one-row square error, allowing the use of
one signed component as a reference for the local angular mean. -/
theorem grid_row_compare (hB : 0 < B) (j : Fin d) (u v : Grid d B → ℝ) :
    (∑ x, (u x-rowMean u j x)^2) ≤
      2*((∑ x, (u x-v x)^2) + ∑ x, (v x-rowMean v j x)^2) := by
  rw [← Finset.sum_add_distrib,Finset.mul_sum,
    sum_grid_rows hB j (fun x => (u x-rowMean u j x)^2),
    sum_grid_rows hB j (fun x => 2*((u x-v x)^2+(v x-rowMean v j x)^2))]
  apply Finset.sum_le_sum
  intro r _
  let step := fun k : Fin B => Function.update r.val j k
  let c := rowMean v j r.val
  have ha : (∑ k : Fin B, (u (step k) - rowMean u j (step k))^2) ≤
      ∑ k : Fin B, (u (step k)-c)^2 := by
    simp only [step,rowMean_update]
    have h := finiteMean_min (by simpa using hB : 0 < Fintype.card (Fin B))
      (fun k => u (Function.update r.val j k)) c
    simpa [rowMean] using h
  exact ha.trans (Finset.sum_le_sum fun k _ => by
    rw [show rowMean v j (step k) = c from rowMean_update _ _ _ _]
    nlinarith only [sq_nonneg (u (step k)-2*v (step k)+c)])

/-- A weighted collection of rows grounded on one face controls the
constant spatial mode by their occupied volume fraction. -/
theorem box_mean_from_grounded_rows (f : Grid d B → ℝ) (S : Finset (Grid d B))
    (α : ℝ) (hα : 0 < α) (hS : α * Fintype.card (Grid d B) ≤ S.card) :
    (Fintype.card (Grid d B):ℝ)*(boxMean f)^2 ≤
    (2/α)*((∑ x ∈ S, f x^2) + ∑ x, (f x-boxMean f)^2) := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hα).mpr
  let m := boxMean f
  calc
    _ = (α * Fintype.card (Grid d B)) * m^2 := by dsimp [m]; ring
    _ ≤ (S.card : ℝ)*m^2 := mul_le_mul_of_nonneg_right hS (sq_nonneg _)
    _ = ∑ _ ∈ S, m^2 := by simp
    _ ≤ ∑ x ∈ S, 2*(f x^2 + (f x-m)^2) := by
      apply Finset.sum_le_sum
      intro x _
      nlinarith only [sq_nonneg (2*f x-m)]
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      have hh : (∑ x ∈ S, (f x-m)^2) ≤ ∑ x, (f x-m)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (add_le_add_right hh _) (by norm_num)

end LorentzMirror.Escape.RootLate
