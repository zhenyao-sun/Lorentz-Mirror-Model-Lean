import LorentzMirror.Escape.Retention.ClippedUnionExterior

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}

/-- At an outward boundary port, the position on the corresponding
indexed axis is forced by the direction. -/
theorem boundary_forces_index (j : I) (x : ClippedGrid (width j)) (a : Port d)
    (ha : ClippedBoundary (lower j) (positive j) (x,a)) :
    if a.2 then (x a.1).val+1 = width j a.1 else (x a.1).val = 0 := by
  obtain ⟨i,s⟩ := a
  cases s
  · change (x i).val = 0
    by_contra! h
    exact ha ⟨_,clippedSite_negative_step (lower := lower) (positive := positive) j i x
      (Nat.pos_of_ne_zero h)⟩
  · change (x i).val+1 = width j i
    by_contra! h
    have hl := (x i).isLt
    exact ha ⟨_,clippedSite_positive_step (lower j) (positive j) i x (by omega)⟩

/-- The union has at most `card I * 2*d*W^(d-1)` physical
outward half-ports. A directed exterior-link hazard can use at most
one index for each of these ports. -/
theorem union_boundary_card_le (W : ℕ) (hW : ∀ j i, width j i ≤ W) :
    Fintype.card {a : (Σ j, ClippedGrid (width j)) × Port d //
      ClippedBoundary (lower a.1.1) (positive a.1.1) (a.1.2,a.2)} ≤
      Fintype.card I * (2*d) * W^(d-1) := by
  classical
  let Boundary := {a : (Σ j, ClippedGrid (width j)) × Port d //
    ClippedBoundary (lower a.1.1) (positive a.1.1) (a.1.2,a.2)}
  let Face := Σ a : Port d, ({i : Fin d // i ≠ a.1} → Fin W)
  let encode (x : Boundary) : I × Face :=
    (x.val.1.1,⟨x.val.2,fun i => ⟨(x.val.1.2 i.val).val,(x.val.1.2 i.val).isLt.trans_le (hW _ _)⟩⟩)
  have hinj : Function.Injective encode := by
    intro a b h
    have hj := congrArg Prod.fst h
    have ha := congrArg (fun z : I × Face => z.2.1) h
    have hh := congrArg Prod.snd h
    apply Subtype.ext
    rcases a with ⟨⟨⟨j,x⟩,v⟩,hx⟩
    rcases b with ⟨⟨⟨l,y⟩,u⟩,hy⟩
    change j = l at hj
    change v = u at ha
    subst l
    subst u
    have hf := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
    have hm (i : Fin d) (hi : i ≠ v.1) : (x i).val = (y i).val :=
      congrArg (fun z : Fin W => z.val) (congrFun hf ⟨i,hi⟩)
    have hxy : x = y := by
      funext i
      apply Fin.ext
      by_cases he : i = v.1
      · subst i
        have hx' := boundary_forces_index (lower := lower) (positive := positive) j x v hx
        have hy' := boundary_forces_index (lower := lower) (positive := positive) j y v hy
        cases h : v.2 <;> simp [h] at hx' hy' <;> omega
      · exact hm i he
    exact congrArg (fun q => ((⟨j,q⟩ : Σ j, ClippedGrid (width j)),v)) hxy
  have hface : Fintype.card Face = 2*d*W^(d-1) := by
    rw [Fintype.card_sigma]
    have he (a : Port d) : Fintype.card {i : Fin d // i ≠ a.1} = d-1 := by
      rw [Fintype.card_subtype_compl]
      simp
    simp only [Fintype.card_fun,Fintype.card_fin,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      show Fintype.card (Port d) = 2*d by simp [Port,mul_comm], Nat.cast_id]
  exact (Fintype.card_le_of_injective encode hinj).trans_eq (by rw [Fintype.card_prod,hface]; ac_rfl)

end LorentzMirror.Retention.ClippedUnionExterior
