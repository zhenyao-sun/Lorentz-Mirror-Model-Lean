import LorentzMirror.Escape.Retention.SplitCount

namespace LorentzMirror.Retention

open Matrix

private theorem inverse_fin_two_offdiag (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0) :
    A⁻¹ 0 1 = (-A 0 1) / A.det := by
  have h := det_splice_ratio A hA 0 1
  have hd : (A - Matrix.single 1 0 1).det = A.det + A 0 1 := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp [Matrix.single]
    ring
  rw [hd] at h
  field_simp at h ⊢
  linarith

/-- The two-vertex split factor times the off-diagonal Schur exit factor
is exactly the corresponding original Green entry. The retained vertices
are indexed by `V`, and the two split vertices by `Fin 2`. -/
theorem twoVertex_split_schur_green {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) V ℝ)
    (C : Matrix V (Fin 2) ℝ) (D : Matrix V V ℝ)
    (hD : D.det ≠ 0) (hL : (Matrix.fromBlocks A B C D).det ≠ 0) :
    (D.det / (Matrix.fromBlocks A B C D).det) * (-(A - B * D⁻¹ * C) 0 1) =
      (Matrix.fromBlocks A B C D)⁻¹ (Sum.inl 0) (Sum.inl 1) := by
  letI := Matrix.invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hD)
  let S := A - B * D⁻¹ * C
  have hS : S.det ≠ 0 := by
    have h := Matrix.det_fromBlocks₂₂ A B C D
    rw [Matrix.invOf_eq_nonsing_inv] at h
    intro hz
    exact hL (by rw [h, show (A - B * D⁻¹ * C).det = 0 from hz, mul_zero])
  letI : Invertible S := Matrix.invertibleOfIsUnitDet S (isUnit_iff_ne_zero.mpr hS)
  letI := Matrix.invertibleOfIsUnitDet (Matrix.fromBlocks A B C D) (isUnit_iff_ne_zero.mpr hL)
  letI : Invertible (A - B * ⅟D * C) := by
    rw [Matrix.invOf_eq_nonsing_inv]
    exact inferInstanceAs (Invertible S)
  have hEi := Matrix.invOf_fromBlocks₂₂_eq A B C D
  simp only [Matrix.invOf_eq_nonsing_inv] at hEi
  have hentry := congrArg (fun L : Matrix (Fin 2 ⊕ V) (Fin 2 ⊕ V) ℝ =>
    L (Sum.inl 0) (Sum.inl 1)) hEi
  change (Matrix.fromBlocks A B C D)⁻¹ (Sum.inl 0) (Sum.inl 1) = S⁻¹ 0 1 at hentry
  rw [hentry, inverse_fin_two_offdiag S hS, det_split_ratio A B C D hD]
  change S.det⁻¹ * (-S 0 1) = (-S 0 1) / S.det
  rw [div_eq_mul_inv, mul_comm]


/-- The block Schur identity expressed on the original vertex labels. -/
theorem twoVertex_split_green_of_equiv {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (L : Matrix V V ℝ) (e : Fin 2 ⊕ W ≃ V)
    (hL : L.det ≠ 0)
    (hD : (L.submatrix (fun j => e (Sum.inr j)) (fun j => e (Sum.inr j))).det ≠ 0) :
    let A := L.submatrix (fun i => e (Sum.inl i)) (fun i => e (Sum.inl i))
    let B := L.submatrix (fun i => e (Sum.inl i)) (fun j => e (Sum.inr j))
    let C := L.submatrix (fun j => e (Sum.inr j)) (fun i => e (Sum.inl i))
    let D := L.submatrix (fun j => e (Sum.inr j)) (fun j => e (Sum.inr j))
    D.det / L.det * (-(A - B * D⁻¹ * C) 0 1) = L⁻¹ (e (Sum.inl 0)) (e (Sum.inl 1)) := by
  let A := L.submatrix (fun i => e (Sum.inl i)) (fun i => e (Sum.inl i))
  let B := L.submatrix (fun i => e (Sum.inl i)) (fun j => e (Sum.inr j))
  let C := L.submatrix (fun j => e (Sum.inr j)) (fun i => e (Sum.inl i))
  let D := L.submatrix (fun j => e (Sum.inr j)) (fun j => e (Sum.inr j))
  have heq : Matrix.fromBlocks A B C D = L.submatrix e e := by
    ext x y
    rcases x with x | x <;> rcases y with y | y <;> rfl
  have hd : (Matrix.fromBlocks A B C D).det = L.det := by
    rw [heq, Matrix.det_submatrix_equiv_self]
  have he := twoVertex_split_schur_green A B C D hD (hd.trans_ne hL)
  rw [hd, heq, Matrix.inv_submatrix_equiv] at he
  exact he


/-- The diagonal Green entry is the deleted principal-minor determinant
over the original determinant. -/
theorem inverse_diagonal_eq_principalMinor {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℝ) (i : V) :
    let W := {v : V // v ∉ ({i} : Set V)}
    L⁻¹ i i = (L.submatrix (Subtype.val : W → V) Subtype.val).det / L.det := by
  classical
  let S : Set V := {i}
  let W := {v : V // v ∉ S}
  let f : Unit → S := fun _ => ⟨i, by simp [S]⟩
  have hF : Function.Bijective f := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun q => ⟨(),?_⟩⟩
    apply Subtype.ext
    exact (Set.mem_singleton_iff.mp q.property).symm
  let e : Unit ⊕ W ≃ V :=
    ((Equiv.ofBijective f hF).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ S))
  have h0 (j : Unit) : e (Sum.inl j) = i := rfl
  have hw (v : W) : e (Sum.inr v) = v.val := rfl
  let N := L.updateRow i (Pi.single i 1)
  let C : Matrix W Unit ℝ := L.submatrix Subtype.val (fun _ => i)
  let D : Matrix W W ℝ := L.submatrix Subtype.val Subtype.val
  have hblock : N.submatrix e e = Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 C D := by
    ext x y
    rcases x with x | x <;> rcases y with y | y
    · have hxy : x = y := Subsingleton.elim _ _
      subst y
      simp [N,h0,Matrix.one_apply]
    · have hn : y.val ≠ i := fun h => y.property (Set.mem_singleton_iff.mpr h)
      simp [N,h0,hw,Pi.single_eq_of_ne hn]
    · have hn : x.val ≠ i := fun h => x.property (Set.mem_singleton_iff.mpr h)
      simp [N,h0,hw,C,Matrix.updateRow_ne hn]
    · have hn : x.val ≠ i := fun h => x.property (Set.mem_singleton_iff.mpr h)
      simp [N,hw,D,Matrix.updateRow_ne hn]
  have hdet : N.det = D.det := by
    rw [← Matrix.det_submatrix_equiv_self e N, hblock, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul]
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  change (L.det)⁻¹ * L.adjugate i i = D.det / L.det
  rw [Matrix.adjugate_apply, hdet, div_eq_mul_inv, mul_comm]

end LorentzMirror.Retention
