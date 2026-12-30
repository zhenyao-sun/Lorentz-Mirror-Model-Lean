import LorentzMirror.Moments.LinePoincare

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

/-- A finite product box in integer row indices. -/
abbrev Grid (d B : ℕ) := Fin d → Fin B

variable {d B : ℕ}

def splice (n : ℕ) (x y : Grid d B) : Grid d B :=
  fun i => if i.val < n then y i else x i

def swapPrefix (n : ℕ) : (Grid d B × Grid d B) ≃ (Grid d B × Grid d B) where
  toFun xy := (splice n xy.1 xy.2, splice n xy.2 xy.1)
  invFun xy := (splice n xy.1 xy.2, splice n xy.2 xy.1)
  left_inv xy := by
    apply Prod.ext <;> funext i <;> by_cases h : i.val < n <;> simp [splice,h]
  right_inv xy := by
    apply Prod.ext <;> funext i <;> by_cases h : i.val < n <;> simp [splice,h]

def swapCoordinate (j : Fin d) : (Grid d B × Grid d B) ≃ (Grid d B × Grid d B) where
  toFun xy := (Function.update xy.1 j (xy.2 j), Function.update xy.2 j (xy.1 j))
  invFun xy := (Function.update xy.1 j (xy.2 j), Function.update xy.2 j (xy.1 j))
  left_inv xy := by
    apply Prod.ext <;> funext i <;> by_cases h : i = j <;> simp [h,Function.update_of_ne]
  right_inv xy := by
    apply Prod.ext <;> funext i <;> by_cases h : i = j <;> simp [h,Function.update_of_ne]

theorem splice_succ (j : Fin d) (x y : Grid d B) :
    splice (j.val+1) x y = Function.update (splice j.val x y) j (y j) := by
  funext i
  by_cases h : i = j
  · subst i
    simp [splice]
  · have hne : i.val ≠ j.val := fun he => h (Fin.ext he)
    have he : i.val < j.val+1 ↔ i.val < j.val := by omega
    simp [splice,Function.update_of_ne h,he]

noncomputable def rowMean (f : Grid d B → ℝ) (j : Fin d) (x : Grid d B) : ℝ :=
  (∑ t, f (Function.update x j t)) / B

noncomputable def boxMean (f : Grid d B → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card (Grid d B)

theorem rowMean_update (f : Grid d B → ℝ) (j : Fin d) (x : Grid d B) (t : Fin B) :
    rowMean f j (Function.update x j t) = rowMean f j x := by
  simp [rowMean,Function.update_idem]

private theorem point_boxMean_sq_le (hB : 0 < B) (f : Grid d B → ℝ) (x : Grid d B) :
    (f x - boxMean f)^2 ≤ (∑ y, (f x-f y)^2) / Fintype.card (Grid d B) := by
  let N : ℝ := Fintype.card (Grid d B)
  have hN : 0 < N := by
    have h : Nonempty (Grid d B) := ⟨fun _ => ⟨0,hB⟩⟩
    change (0:ℝ) < (Fintype.card (Grid d B) : ℝ)
    exact_mod_cast Fintype.card_pos_iff.mpr h
  have he : f x - boxMean f = (∑ y, (f x-f y)) / N := by
    unfold boxMean
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change f x - (∑ a, f a) / N = (N * f x - ∑ a, f a) / N
    field_simp
    <;> ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Grid d B))
    (fun _ => (1:ℝ)) (fun y => f x - f y)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  rw [he]
  change ((∑ y, (f x-f y))/N)^2 ≤ _
  rw [div_pow]
  refine (div_le_iff₀ (sq_pos_of_pos hN)).mpr ?_
  have he' : (∑ y, (f x-f y)^2) / N * N^2 = N * (∑ y, (f x-f y)^2) := by
    field_simp
    <;> ring
  rw [he']
  exact h

private theorem sum_splice_difference (f : Grid d B → ℝ) (j : Fin d) :
    (∑ xy : Grid d B × Grid d B,
      (f (splice (j.val+1) xy.1 xy.2)-f (splice j.val xy.1 xy.2))^2) =
      ∑ xy : Grid d B × Grid d B, (f (Function.update xy.1 j (xy.2 j))-f xy.1)^2 := by
  apply Fintype.sum_equiv (swapPrefix j.val)
  intro xy
  have he : splice j.val xy.2 xy.1 j = xy.2 j := by simp [splice]
  simp [swapPrefix,splice_succ,he]

private theorem sum_update_difference (f : Grid d B → ℝ) (j : Fin d) :
    (∑ xy : Grid d B × Grid d B, (f (Function.update xy.1 j (xy.2 j))-f xy.1)^2) ≤
      4*(Fintype.card (Grid d B):ℝ)*∑ x, (f x-rowMean f j x)^2 := by
  let R := fun x => (f x - rowMean f j x)^2
  have h (xy : Grid d B × Grid d B) :
      (f (Function.update xy.1 j (xy.2 j))-f xy.1)^2 ≤
        2*(R (Function.update xy.1 j (xy.2 j)) + R xy.1) := by
    simp only [R,rowMean_update]
    nlinarith only [sq_nonneg (f (Function.update xy.1 j (xy.2 j)) + f xy.1 - 2*rowMean f j xy.1)]
  have he : (∑ xy : Grid d B × Grid d B, R (Function.update xy.1 j (xy.2 j))) = ∑ xy : Grid d B × Grid d B, R xy.1 := by
    exact Fintype.sum_equiv (swapCoordinate j) _ _ fun _ => rfl
  calc
    _ ≤ ∑ xy : Grid d B × Grid d B, 2*(R (Function.update xy.1 j (xy.2 j)) + R xy.1) :=
      Finset.sum_le_sum fun xy _ => h xy
    _ = 2*((∑ xy : Grid d B × Grid d B, R xy.1) + ∑ xy : Grid d B × Grid d B, R xy.1) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,he]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
      dsimp [R]
      ring

/-- Summed spatial variance on a finite product box is controlled by
the sum of the within-row variances over the physical coordinate axes. -/
theorem boxVariance_le_rows (hB : 0 < B) (f : Grid d B → ℝ) :
    (∑ x, (f x-boxMean f)^2) ≤ 4*(d:ℝ)*∑ j : Fin d, ∑ x, (f x-rowMean f j x)^2 := by
  let N : ℝ := Fintype.card (Grid d B)
  have hN : 0 < N := by
    have h : Nonempty (Grid d B) := ⟨fun _ => ⟨0,hB⟩⟩
    change (0:ℝ) < (Fintype.card (Grid d B) : ℝ)
    exact_mod_cast Fintype.card_pos_iff.mpr h
  have hp (xy : Grid d B × Grid d B) : (f xy.1-f xy.2)^2 ≤
      d * ∑ j : Fin d, (f (splice (j.val+1) xy.1 xy.2) - f (splice j.val xy.1 xy.2))^2 := by
    have ht := LorentzMirror.Moments.line_sq_difference_le d (fun k => f (splice k xy.1 xy.2))
      (i := 0) (j := d) (Nat.zero_le _) le_rfl
    have h₀ : splice 0 xy.1 xy.2 = xy.1 := by funext i; simp [splice]
    have h₁ : splice d xy.1 xy.2 = xy.2 := by funext i; simp [splice,i.isLt]
    rw [h₀,h₁,← Fin.sum_univ_eq_sum_range] at ht
    exact ht
  have hsum : (∑ xy : Grid d B × Grid d B, (f xy.1-f xy.2)^2) ≤
      d * ∑ j : Fin d, 4*N*∑ x, (f x-rowMean f j x)^2 := by
    calc
      _ ≤ ∑ xy : Grid d B × Grid d B,
          d * ∑ j : Fin d, (f (splice (j.val+1) xy.1 xy.2) - f (splice j.val xy.1 xy.2))^2 :=
        Finset.sum_le_sum fun xy _ => hp xy
      _ ≤ _ := by
        rw [← Finset.mul_sum,Finset.sum_comm]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply Finset.sum_le_sum
        intro j _
        rw [sum_splice_difference]
        exact sum_update_difference f j
  calc
    _ ≤ ∑ x, (∑ y, (f x-f y)^2) / N := Finset.sum_le_sum fun x _ => point_boxMean_sq_le hB f x
    _ = (∑ xy : Grid d B × Grid d B, (f xy.1-f xy.2)^2) / N := by
      rw [Fintype.sum_prod_type, Finset.sum_div]
    _ ≤ (d * ∑ j : Fin d, 4*N*∑ x, (f x-rowMean f j x)^2) / N :=
      div_le_div_of_nonneg_right hsum hN.le
    _ = _ := by
      rw [← Finset.mul_sum]
      field_simp
      <;> ring

end LorentzMirror.Escape.RootLate
