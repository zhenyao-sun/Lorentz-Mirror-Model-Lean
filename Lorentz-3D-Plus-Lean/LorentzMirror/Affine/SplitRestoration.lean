import LorentzMirror.Escape.Retention.SplitAssignment

open scoped Classical

namespace LorentzMirror.Retention.ArrowGraph.DirectedAssignment

variable {V E : Type*} [DecidableEq V] (G : ArrowGraph V E) (S : Set V)

private theorem detach_eq_self_of_kept {v : Option V} (h : detach S v ≠ none) :
    detach S v = v := by
  cases v with
  | none => exact (h rfl).elim
  | some x => by_cases hx : x ∈ S <;> simp_all [detach]

variable (R : G.DirectedAssignment) (P : (G.splitVertices S).DirectedAssignment)

private def arrivalLift (a : (G.splitVertices S).Arrival) : G.Arrival :=
  ⟨a.val, fun h => a.property (congrArg (detach S) h)⟩

private def departureLift (a : (G.splitVertices S).Departure) : G.Departure :=
  ⟨a.val, fun h => a.property (congrArg (detach S) h)⟩

private theorem tail_reference (a : G.Arrival) :
    (G.splitVertices S).tail (R.pair a).val = (G.splitVertices S).head a.val :=
  congrArg (detach S) (R.atVertex a)

private theorem head_reference (b : G.Departure) :
    (G.splitVertices S).head (R.pair.symm b).val = (G.splitVertices S).tail b.val := by
  rw [← tail_reference G S R (R.pair.symm b),Equiv.apply_symm_apply]

private theorem head_split (b : (G.splitVertices S).Departure) :
    (G.splitVertices S).head (P.pair.symm b).val = (G.splitVertices S).tail b.val := by
  rw [← P.atVertex (P.pair.symm b),Equiv.apply_symm_apply]

private noncomputable def restoreForward (a : G.Arrival) : G.Departure :=
  if h : (G.splitVertices S).head a.val ≠ none then departureLift G S (P.pair ⟨a.val,h⟩)
    else R.pair a

private noncomputable def restoreBackward (b : G.Departure) : G.Arrival :=
  if h : (G.splitVertices S).tail b.val ≠ none then arrivalLift G S (P.pair.symm ⟨b.val,h⟩)
    else R.pair.symm b

/-- Restore every deleted pairing using a fixed full assignment. No
acyclicity is imposed on the restored assignment, so circuits closed by
restoration are kept for the signed split calculation. -/
noncomputable def restore : G.DirectedAssignment where
  pair :=
    { toFun := restoreForward G S R P
      invFun := restoreBackward G S R P
      left_inv := by
        intro a
        by_cases ha : (G.splitVertices S).head a.val ≠ none
        · unfold restoreForward restoreBackward
          rw [dite_eq_left ha]
          have hb := (P.pair ⟨a.val,ha⟩).property
          split
          · change arrivalLift G S (P.pair.symm (P.pair ⟨a.val,ha⟩)) = _
            rw [Equiv.symm_apply_apply]
            rfl
          · contradiction
        · unfold restoreForward restoreBackward
          rw [dite_eq_right ha]
          have hb : ¬ (G.splitVertices S).tail (R.pair a).val ≠ none := by
            rwa [tail_reference G S R a]
          rw [dite_eq_right hb,Equiv.symm_apply_apply]
      right_inv := by
        intro b
        by_cases hb : (G.splitVertices S).tail b.val ≠ none
        · unfold restoreForward restoreBackward
          rw [dite_eq_left hb]
          have ha := (P.pair.symm ⟨b.val,hb⟩).property
          split
          · change departureLift G S (P.pair (P.pair.symm ⟨b.val,hb⟩)) = _
            rw [Equiv.apply_symm_apply]
            rfl
          · contradiction
        · unfold restoreForward restoreBackward
          rw [dite_eq_right hb]
          have ha : ¬ (G.splitVertices S).head (R.pair.symm b).val ≠ none := by
            rwa [head_reference G S R b]
          rw [dite_eq_right ha,Equiv.apply_symm_apply] }
  atVertex := by
    intro a
    change G.tail (restoreForward G S R P a).val = G.head a.val
    by_cases ha : (G.splitVertices S).head a.val ≠ none
    · rw [restoreForward,dite_eq_left ha]
      have q := P.atVertex (⟨a.val,ha⟩ : (G.splitVertices S).Arrival)
      change detach S (G.tail (P.pair ⟨a.val,ha⟩).val) = detach S (G.head a.val) at q
      rw [detach_eq_self_of_kept S (P.pair ⟨a.val,ha⟩).property,detach_eq_self_of_kept S ha] at q
      exact q
    · rw [restoreForward,dite_eq_right ha]
      exact R.atVertex a

theorem split_restore : (restore G S R P).split G S = P := by
  apply DirectedAssignment.ext_pair
  apply Equiv.ext
  intro a
  apply Subtype.ext
  change (restoreForward G S R P (arrivalLift G S a)).val = (P.pair a).val
  unfold restoreForward
  split
  · rfl
  · rename_i h
    exact (h a.property).elim

/-- At degree-one split vertices all deleted pairings were forced. Hence
the restriction is a bijection before the no-circuit test is imposed. -/
noncomputable def splitRestoreEquiv
    (uniqueExit : ∀ v ∈ S, ∀ a b, G.tail a = some v → G.tail b = some v → a = b) :
    G.DirectedAssignment ≃ (G.splitVertices S).DirectedAssignment where
  toFun P := P.split G S
  invFun P := restore G S R P
  left_inv P := split_injective G S uniqueExit (split_restore G S R (P.split G S))
  right_inv P := split_restore G S R P

/-- A path observed after splitting is a segment of the original
assignment when the forced transitions are restored. -/
theorem follows_of_split_endsAt (P₀ : G.DirectedAssignment) {a b : E}
    (h : EndsAt ((P₀.split G S).next (G.splitVertices S)) a b) :
    P₀.Follows G a b := by
  induction h with
  | terminal _ => exact .refl
  | @step x y z hstep _ ih =>
    have hx : (G.splitVertices S).head x ≠ none := by
      intro hnone
      rw [split_next_eq_none G P₀ S x hnone] at hstep
      contradiction
    rw [split_next_eq G P₀ S x hx] at hstep
    exact ih.head hstep

/-- The diagonal split count is the full acyclic count plus the count
of restored assignments that contain a circuit. Every term keeps the
original labelled assignment via the same restoration equivalence. -/
theorem split_card_eq_acyclic_add_restored_cyclic [Finite E]
    (uniqueExit : ∀ v ∈ S, ∀ a b, G.tail a = some v → G.tail b = some v → a = b) :
    Nat.card {Q : (G.splitVertices S).DirectedAssignment // Q.Acyclic (G.splitVertices S)} =
      Nat.card {P₀ : G.DirectedAssignment // P₀.Acyclic G} +
      Nat.card {Q : (G.splitVertices S).DirectedAssignment //
        Q.Acyclic (G.splitVertices S) ∧ ¬(restore G S R Q).Acyclic G} := by
  let F := splitRestoreEquiv G S R uniqueExit
  let Qs := {Q : (G.splitVertices S).DirectedAssignment // Q.Acyclic (G.splitVertices S)}
  let _ : Finite (G.splitVertices S).DirectedAssignment :=
    Finite.of_injective (fun Q => Q.pair) (fun _ _ h => DirectedAssignment.ext_pair _ h)
  let p (Q : Qs) := (restore G S R Q.val).Acyclic G
  let good : {P₀ : G.DirectedAssignment // P₀.Acyclic G} ≃ {Q : Qs // p Q} :=
    { toFun := fun P₀ => ⟨⟨F P₀.val,P₀.val.split_acyclic G S P₀.property⟩,by
        change (F.symm (F P₀.val)).Acyclic G
        rw [Equiv.symm_apply_apply]
        exact P₀.property⟩
      invFun := fun Q => ⟨F.symm Q.val.val,Q.property⟩
      left_inv := fun P₀ => Subtype.ext (F.symm_apply_apply P₀.val)
      right_inv := fun Q => Subtype.ext (Subtype.ext (F.apply_symm_apply Q.val.val)) }
  let bad : {Q : (G.splitVertices S).DirectedAssignment //
        Q.Acyclic (G.splitVertices S) ∧ ¬(restore G S R Q).Acyclic G} ≃ {Q : Qs // ¬p Q} :=
    ⟨fun Q => ⟨⟨Q.val,Q.property.1⟩,Q.property.2⟩,
      fun Q => ⟨Q.val.val,Q.val.property,Q.property⟩,fun _ => rfl, fun _ => rfl⟩
  calc
    _ = Nat.card ({Q : Qs // p Q} ⊕ {Q : Qs // ¬p Q}) :=
      Nat.card_congr (Equiv.sumCompl p).symm
    _ = _ := by rw [Nat.card_sum,← Nat.card_congr good,← Nat.card_congr bad]

/-- The corresponding ordered off-diagonal count separates acyclic
restorations from those with a circuit. The acyclic part keeps exactly
the original precedence relation on labels. -/
theorem split_path_card_eq_follows_add_restored_cyclic [Finite E]
    {i j : V} {a b : E} (ha : G.tail a = some i) (hb : G.head b = some j)
    (hi : ∀ e, G.tail e = some i → e = a) (hj : ∀ e, G.head e = some j → e = b)
    (hjo : ∀ u v, G.tail u = some j → G.tail v = some j → u = v) :
    let T : Set V := {i,j}
    let H := G.splitVertices T
    Nat.card {Q : H.DirectedAssignment // Q.Acyclic H ∧ EndsAt (Q.next H) a b} =
      Nat.card {P₀ : G.DirectedAssignment // P₀.Acyclic G ∧ P₀.Follows G a b} +
      Nat.card {Q : H.DirectedAssignment //
        (Q.Acyclic H ∧ EndsAt (Q.next H) a b) ∧ ¬(restore G T R Q).Acyclic G} := by
  let T : Set V := {i,j}
  let H := G.splitVertices T
  let Qs := {Q : H.DirectedAssignment // Q.Acyclic H ∧ EndsAt (Q.next H) a b}
  let _ : Finite H.DirectedAssignment :=
    Finite.of_injective (fun Q => Q.pair) (fun _ _ h => DirectedAssignment.ext_pair _ h)
  have huniq (v : V) (hv : v ∈ T) (u v' : E) (hu : G.tail u = some v)
      (hv' : G.tail v' = some v) : u = v' := by
    rcases (show v = i ∨ v = j by simpa [T] using hv) with rfl | rfl
    · exact (hi u hu).trans (hi v' hv').symm
    · exact hjo u v' hu hv'
  let F := splitRestoreEquiv G T R huniq
  let p (Q : Qs) := (restore G T R Q.val).Acyclic G
  let good : {P₀ : G.DirectedAssignment // P₀.Acyclic G ∧ P₀.Follows G a b} ≃
      {Q : Qs // p Q} :=
    { toFun := fun P₀ => ⟨⟨F P₀.val,P₀.val.split_acyclic G T P₀.property.1,
          P₀.val.split_path_of_follows G P₀.property.1 ha hb hi hj P₀.property.2⟩,by
        change (F.symm (F P₀.val)).Acyclic G
        rw [Equiv.symm_apply_apply]
        exact P₀.property.1⟩
      invFun := fun Q => ⟨F.symm Q.val.val,Q.property,by
        have hpath := Q.val.property.2
        change EndsAt (Q.val.val.next H) a b at hpath
        rw [← F.apply_symm_apply Q.val.val] at hpath
        exact follows_of_split_endsAt G T _ hpath⟩
      left_inv := fun P₀ => Subtype.ext (F.symm_apply_apply P₀.val)
      right_inv := fun Q => Subtype.ext (Subtype.ext (F.apply_symm_apply Q.val.val)) }
  let bad : {Q : H.DirectedAssignment //
        (Q.Acyclic H ∧ EndsAt (Q.next H) a b) ∧ ¬(restore G T R Q).Acyclic G} ≃
      {Q : Qs // ¬p Q} :=
    ⟨fun Q => ⟨⟨Q.val,Q.property.1⟩,Q.property.2⟩,
      fun Q => ⟨Q.val.val,Q.val.property,Q.property⟩,fun _ => rfl, fun _ => rfl⟩
  change Nat.card Qs = _
  calc
    _ = Nat.card ({Q : Qs // p Q} ⊕ {Q : Qs // ¬p Q}) :=
      Nat.card_congr (Equiv.sumCompl p).symm
    _ = _ := by rw [Nat.card_sum,← Nat.card_congr good,← Nat.card_congr bad]

end LorentzMirror.Retention.ArrowGraph.DirectedAssignment
