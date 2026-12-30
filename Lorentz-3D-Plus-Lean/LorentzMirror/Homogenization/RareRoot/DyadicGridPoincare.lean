import LorentzMirror.Moments.SpectralGridVariance
import Mathlib.Analysis.Complex.Basic

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

variable {d W : ℕ}

private abbrev Grid (d W : ℕ) := Fin d → Fin W

private def mix (j : ℕ) (x y : Grid d W) : Grid d W :=
  fun k => if k.val < j then y k else x k

private theorem mix_succ (j : Fin d) (x y : Grid d W) :
    mix (j.val + 1) x y = Function.update (mix j.val x y) j (y j) := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [mix]
  · have hne : k.val ≠ j.val := fun h => hk (Fin.ext h)
    have h : k.val < j.val+1 ↔ k.val < j.val := by omega
    simp [mix,h,Function.update_of_ne hk]

private theorem sum_mix (j : ℕ) (f : Grid d W → ℝ) :
    (∑ x : Grid d W, ∑ y : Grid d W, f (mix j x y)) =
    (Fintype.card (Grid d W) : ℝ) * ∑ x, f x := by
  let swap (p : Grid d W × Grid d W) := (mix j p.1 p.2, mix j p.2 p.1)
  have hi : Function.Involutive swap := by
    intro p
    apply Prod.ext <;> funext k <;> by_cases h : k.val < j <;> simp [swap,mix,h]
  have he := Equiv.sum_comp (hi.toPerm swap) (fun p : Grid d W × Grid d W => f p.1)
  change (∑ p : Grid d W × Grid d W, f (mix j p.1 p.2)) = _ at he
  simpa [Fintype.sum_prod_type,Finset.mul_sum,mul_comm] using he

private theorem line_norm_difference_le (m : ℕ) (v : ℕ → ℂ) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    ‖v i - v j‖ ≤ ∑ k ∈ Finset.range m, ‖v (k+1) - v k‖ := by
  have h (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m) :
      ‖v j - v i‖ ≤ ∑ k ∈ Finset.range m, ‖v (k+1) - v k‖ := by
    have ht : (∑ k ∈ Finset.Ico i j, (v (k+1) - v k)) = v j - v i := by
      rw [Finset.sum_Ico_eq_sub _ hij,Finset.sum_range_sub,Finset.sum_range_sub]
      ring
    rw [← ht]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hj))
      (fun _ _ _ => norm_nonneg _))
  rcases le_total i j with hij | hji
  · rw [norm_sub_rev]
    exact h i j hij hj
  · exact h j i hji hi

private def rowValue (g : Grid d W → ℂ) (i : Fin d) (x : Grid d W) (k : ℕ) : ℂ :=
  if hk : k < W then g (Function.update x i ⟨k,hk⟩) else 0

private noncomputable def rowVariation (g : Grid d W → ℂ) (i : Fin d) (x : Grid d W) : ℝ :=
  ∑ k ∈ Finset.range (W-1), ‖rowValue g i x (k+1) - rowValue g i x k‖

private theorem rowVariation_update (g : Grid d W → ℂ) (i : Fin d) (x : Grid d W) (t : Fin W) :
    rowVariation g i (Function.update x i t) = rowVariation g i x := by
  have h (k : ℕ) : rowValue g i (Function.update x i t) k = rowValue g i x k := by
    unfold rowValue
    split <;> simp [Function.update_idem]
  simp only [rowVariation,h]

private def rowChart [NeZero W] (i : Fin d) : Grid d W ≃ ({x : Grid d W // x i = 0} × Fin W) where
  toFun x := (⟨Function.update x i 0,by simp⟩,x i)
  invFun x := Function.update x.1.val i x.2
  left_inv x := by simp [Function.update_idem]
  right_inv := by
    rintro ⟨⟨x,hx⟩,t⟩
    apply Prod.ext
    · apply Subtype.ext
      simp [Function.update_idem,← hx]
    · simp

/-- Sum each positive coordinate-row step once over the exact finite
grid. The zero coordinate of a row representative is immaterial. -/
noncomputable def gridVariation [NeZero W] (g : Grid d W → ℂ) : ℝ :=
  ∑ i : Fin d, ∑ x : {x : Grid d W // x i = 0}, rowVariation g i x.val

theorem grid_pairwise_norm_le [NeZero W] (g : Grid d W → ℂ) :
    (∑ x : Grid d W, ∑ y : Grid d W, ‖g x - g y‖) ≤
      (Fintype.card (Grid d W) : ℝ) * (W : ℝ) * gridVariation g := by
  have ht (x y : Grid d W) :
      ‖g x - g y‖ ≤ ∑ j : Fin d, ‖g (mix (j.val+1) x y) - g (mix j.val x y)‖ := by
    have hx : mix 0 x y = x := by funext k; simp [mix]
    have hy : mix d x y = y := by funext k; simp [mix,k.isLt]
    have he := line_norm_difference_le d (fun j => g (mix j x y))
      (i := 0) (j := d) (Nat.zero_le _) le_rfl
    rwa [hx,hy,← Fin.sum_univ_eq_sum_range] at he
  have hrow (x y : Grid d W) (j : Fin d) :
      ‖g (mix (j.val+1) x y) - g (mix j.val x y)‖ ≤ rowVariation g j (mix j.val x y) := by
    let z := mix j.val x y
    have he := line_norm_difference_le (W-1) (rowValue g j z)
      (i := (y j).val) (j := (z j).val)
      (Nat.le_sub_one_of_lt (y j).isLt) (Nat.le_sub_one_of_lt (z j).isLt)
    rw [mix_succ]
    simpa [rowValue, rowVariation, (y j).isLt, (z j).isLt, z] using he
  have hrows (j : Fin d) :
      (∑ x : Grid d W, rowVariation g j x) =
        (W : ℝ) * ∑ x : {x : Grid d W // x j = 0}, rowVariation g j x.val := by
    rw [← Equiv.sum_comp (rowChart (W := W) j).symm, Fintype.sum_prod_type]
    change (∑ x : {x : Grid d W // x j = 0}, ∑ t : Fin W,
      rowVariation g j (Function.update x.val j t)) = _
    simp [rowVariation_update,nsmul_eq_mul, Finset.mul_sum]
  calc
    _ ≤ ∑ x : Grid d W, ∑ y : Grid d W, ∑ j : Fin d, rowVariation g j (mix j.val x y) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => (ht x y).trans
        (Finset.sum_le_sum fun j _ => hrow x y j)
    _ = ∑ j : Fin d, ∑ x : Grid d W, ∑ y : Grid d W, rowVariation g j (mix j.val x y) := by
      calc
        _ = ∑ x : Grid d W, ∑ j : Fin d, ∑ y : Grid d W, rowVariation g j (mix j.val x y) :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ = _ := by
      simp_rw [sum_mix,hrows,gridVariation,Finset.mul_sum,mul_assoc]

/-- Comparing the average on any nonempty subgrid with the
average on the full grid costs its reciprocal cardinal times one
side length and the total positive-edge variation. In particular
this has order `W^(1-d)` for a subcube of comparable side length. -/
theorem grid_subaverage_norm_le [NeZero W] (g : Grid d W → ℂ)
    (S : Finset (Grid d W)) (hS : S.Nonempty) :
    ‖(∑ x ∈ S, g x) / (S.card : ℂ) -
      (∑ y : Grid d W, g y) / (Fintype.card (Grid d W) : ℂ)‖ ≤
        ((W : ℝ) / S.card) * gridVariation g := by
  let N := Fintype.card (Grid d W)
  have hN : 0 < N := by
    haveI : Nonempty (Grid d W) := ⟨fun _ => 0⟩
    exact Fintype.card_pos
  have hSc : S.card ≠ 0 := hS.card_pos.ne'
  have hx : (S.card : ℂ) ≠ 0 := by exact_mod_cast hSc
  have hy : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : (∑ x ∈ S, g x) / (S.card : ℂ) - (∑ y : Grid d W, g y) / (N : ℂ) =
      (∑ x ∈ S, ∑ y : Grid d W, (g x - g y)) / ((S.card : ℂ) * (N : ℂ)) := by
    have hs (x : Grid d W) :
        (∑ y : Grid d W, (g x - g y)) = (N : ℂ) * g x - ∑ y : Grid d W, g y := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simp_rw [hs]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    field_simp [hx,hy]
  rw [he,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  calc
    _ ≤ (∑ x ∈ S, ∑ y : Grid d W, ‖g x - g y‖) / ((S.card : ℝ) * (N : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
    _ ≤ ((N : ℝ) * W * gridVariation g) / ((S.card : ℝ) * (N : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (grid_pairwise_norm_le g)
    _ = _ := by
      have hSr : (S.card : ℝ) ≠ 0 := by exact_mod_cast hSc
      have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp [hSr,hNr]

private def rowEdgeChart [NeZero W] (i : Fin d) :
    ({x : Grid d W // x i = 0} × Fin (W-1)) ≃ {x : Grid d W // (x i).val+1 < W} where
  toFun p := ⟨(rowChart i).symm (p.1,⟨p.2.val,by have := p.2.isLt; omega⟩), by
    change (Function.update p.1.val i ⟨p.2.val,_⟩ i).val+1 < W
    simp only [Function.update_self]
    have := p.2.isLt
    omega⟩
  invFun p := ((rowChart i p.val).1,⟨(p.val i).val,by have := p.property; omega⟩)
  left_inv := by
    intro p
    apply Prod.ext
    · let k : Fin W := ⟨p.2.val,by have := p.2.isLt; omega⟩
      change ((rowChart i) ((rowChart i).symm (p.1,k))).1 = p.1
      rw [Equiv.apply_symm_apply]
    · exact Fin.ext (by simp [rowChart])
  right_inv := by
    intro p
    apply Subtype.ext
    exact (rowChart i).symm_apply_apply p.val

/-- The row formula equals the ordinary positive-edge variation on
the same grid, with each oriented positive link counted once. -/
theorem gridVariation_eq_positiveEdges [NeZero W] (g : Grid d W → ℂ) :
    gridVariation g = ∑ e : LorentzMirror.Moments.SpectralEdge d W, ‖g e.head - g e.2.val‖ := by
  unfold gridVariation
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (rowEdgeChart (W := W) i),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  unfold rowVariation
  rw [← Fin.sum_univ_eq_sum_range (fun j => ‖rowValue g i x.val (j+1) - rowValue g i x.val j‖)]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val+1 < W := by have := j.isLt; omega
  have hj' : j.val < W := by omega
  simp [rowValue,hj,hj',LorentzMirror.Moments.SpectralEdge.head,rowEdgeChart,rowChart,Function.update_idem]

end LorentzMirror.Homogenization
