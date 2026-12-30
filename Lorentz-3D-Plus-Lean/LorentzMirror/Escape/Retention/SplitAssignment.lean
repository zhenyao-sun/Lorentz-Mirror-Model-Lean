import LorentzMirror.Escape.Retention.AssignmentPaths

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical

variable {V E : Type*} [DecidableEq V] (G : ArrowGraph V E)

noncomputable def detach (S : Set V) (x : Option V) : Option V :=
  x.filter fun v => v ∉ S

private theorem detach_ne_none {S : Set V} {x : Option V} (h : detach S x ≠ none) :
    x ≠ none := by
  rintro rfl
  exact h rfl

private theorem detach_of_ne_none {S : Set V} {x : Option V} (h : detach S x ≠ none) :
    detach S x = x := by
  cases x with
  | none => exact (h rfl).elim
  | some v => by_cases hv : v ∈ S <;> simp_all [detach]

/-- Split vertices by replacing their arrival and departure incidences with
distinct terminal incidences on the same labelled arrows. -/
noncomputable def splitVertices (S : Set V) : ArrowGraph V E :=
  ⟨fun a => detach S (G.tail a), fun a => detach S (G.head a)⟩

namespace DirectedAssignment

variable (P : G.DirectedAssignment) (S : Set V)

private def liftArrival (a : (G.splitVertices S).Arrival) : G.Arrival :=
  ⟨a.val, detach_ne_none a.property⟩

private def liftDeparture (a : (G.splitVertices S).Departure) : G.Departure :=
  ⟨a.val, detach_ne_none a.property⟩

private theorem lift_pair_eq (a : (G.splitVertices S).Arrival) :
    (G.splitVertices S).tail (P.pair (liftArrival G S a)).val = (G.splitVertices S).head a.val :=
  congrArg (detach S) (P.atVertex (liftArrival G S a))

private theorem lift_symm_eq (b : (G.splitVertices S).Departure) :
    (G.splitVertices S).head (P.pair.symm (liftDeparture G S b)).val = (G.splitVertices S).tail b.val := by
  have h := (P.atVertex (P.pair.symm (liftDeparture G S b))).symm
  rw [Equiv.apply_symm_apply] at h
  exact congrArg (detach S) h

/-- Restrict the matching to vertices which have not been split. -/
noncomputable def split : (G.splitVertices S).DirectedAssignment where
  pair :=
    { toFun := fun a => ⟨(P.pair (liftArrival G S a)).val, lift_pair_eq G P S a ▸ a.property⟩
      invFun := fun b => ⟨(P.pair.symm (liftDeparture G S b)).val, lift_symm_eq G P S b ▸ b.property⟩
      left_inv := fun a => by
        apply Subtype.ext
        change (P.pair.symm (P.pair (liftArrival G S a))).val = a.val
        rw [Equiv.symm_apply_apply]
        rfl
      right_inv := fun b => by
        apply Subtype.ext
        change (P.pair (P.pair.symm (liftDeparture G S b))).val = b.val
        rw [Equiv.apply_symm_apply]
        rfl }
  atVertex := lift_pair_eq G P S

theorem split_next_eq (a : E) (h : (G.splitVertices S).head a ≠ none) :
    (P.split G S).next (G.splitVertices S) a = P.next G a := by
  rw [next, next, dite_eq_right h, dite_eq_right (detach_ne_none h)]
  rfl

theorem split_next_eq_none (a : E) (h : (G.splitVertices S).head a = none) :
    (P.split G S).next (G.splitVertices S) a = none := by
  simp [next, h]

theorem split_acyclic (hP : P.Acyclic G) : (P.split G S).Acyclic (G.splitVertices S) := by
  intro a
  obtain ⟨b, hb⟩ := EndsAt.exists_of_reachesSink (hP a)
  induction hb with
  | @terminal a ha =>
    by_cases hs : (G.splitVertices S).head a = none
    · exact reachesSink_of_exit (P.split_next_eq_none G S a hs)
    · exact reachesSink_of_exit ((P.split_next_eq G S a hs).trans ha)
  | @step a b _ ha _ ih =>
    by_cases hs : (G.splitVertices S).head a = none
    · exact reachesSink_of_exit (P.split_next_eq_none G S a hs)
    · exact (reachesSink_iff_next ((P.split_next_eq G S a hs).trans ha)).mpr ih

/-- When every split vertex has only one departure, the removed assignments
are forced. Restriction therefore gives an injection of full assignments. -/
theorem split_injective (hunique : ∀ v ∈ S, ∀ a b, G.tail a = some v →
    G.tail b = some v → a = b) : Function.Injective (fun P : G.DirectedAssignment => P.split G S) := by
  intro P Q heq
  change P.split G S = Q.split G S at heq
  apply DirectedAssignment.ext_pair
  apply Equiv.ext
  intro a
  apply Subtype.ext
  cases hv : G.head a.val with
  | none => exact (a.property hv).elim
  | some v =>
    by_cases hs : v ∈ S
    · exact hunique v hs _ _ ((P.atVertex a).trans hv) ((Q.atVertex a).trans hv)
    · have hc : (G.splitVertices S).head a.val ≠ none := by simp [splitVertices, detach, hv, hs]
      have hp := split_next_eq G P S a.val hc
      have hq := split_next_eq G Q S a.val hc
      rw [heq, hq] at hp
      have h := Option.some.inj (by simpa [next, a.property] using hp :
        some (Q.pair a).val = some (P.pair a).val)
      exact h.symm

/-- Following zero or more interior assignments connects these two labels. -/
def Follows (a b : E) : Prop :=
  Relation.ReflTransGen (fun e f => P.next G e = some f) a b

private theorem follows_height_le (hP : P.Acyclic G) {a b : E} (h : P.Follows G a b) :
    Nat.find (hP b) ≤ Nat.find (hP a) := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (sinkHeight_lt hP hstep).le.trans ih

/-- For a path from the unique departure of `i` to the unique arrival of
`j`, splitting the two vertices yields a path connecting exactly those
new terminals. Interior steps of this segment cannot have met either split
incidence earlier. -/
theorem split_path_of_follows {i j : V} {a b : E} (hP : P.Acyclic G)
    (ha : G.tail a = some i) (hb : G.head b = some j)
    (hi : ∀ e, G.tail e = some i → e = a)
    (hj : ∀ e, G.head e = some j → e = b) (hpath : P.Follows G a b) :
    EndsAt ((P.split G ({i, j} : Set V)).next (G.splitVertices {i, j})) a b := by
  let S : Set V := {i, j}
  suffices ∀ c, P.Follows G c b → P.Follows G a c →
      EndsAt ((P.split G S).next (G.splitVertices S)) c b from this a hpath .refl
  intro c hc
  unfold Follows at hc
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _
    apply EndsAt.terminal
    apply split_next_eq_none
    simp [splitVertices, detach, hb, S]
  | @head c d hstep hd ih =>
    intro hprefix
    have hcb : c ≠ b := by
      intro he
      subst c
      exact (sinkHeight_lt hP hstep).not_ge (follows_height_le G P hP hd)
    have hhead : G.head c ≠ none := by
      intro he
      simp [next, he] at hstep
    have hkeep : (G.splitVertices S).head c ≠ none := by
      cases he : G.head c with
      | none => exact (hhead he).elim
      | some v =>
        have hv : v ∉ S := by
          intro hs
          rcases (show v = i ∨ v = j by simpa [S] using hs) with hv | hv
          · subst v
            let c' : G.Arrival := ⟨c, hhead⟩
            have ht : G.tail (P.pair c').val = some i := (P.atVertex c').trans he
            have hca : P.next G c = some a := by simp [next, hhead, c', hi _ ht]
            exact (sinkHeight_lt hP hca).not_ge (follows_height_le G P hP hprefix)
          · subst v
            exact hcb (hj _ he)
        simp [splitVertices, detach, he, hv]
    exact .step ((P.split_next_eq G S c hkeep).trans hstep) (ih (hprefix.tail hstep))

/-- The two-vertex split is an actual injection from full assignments whose
path connects the designated incidences to split assignments connecting the
new terminals. -/
noncomputable def splitPathEmbedding {i j : V} {a b : E}
    (ha : G.tail a = some i) (hb : G.head b = some j)
    (hi : ∀ e, G.tail e = some i → e = a)
    (hj : ∀ e, G.head e = some j → e = b)
    (hjo : ∀ u v, G.tail u = some j → G.tail v = some j → u = v) :
    {P : G.DirectedAssignment // P.Acyclic G ∧ P.Follows G a b} ↪
      {Q : (G.splitVertices {i, j}).DirectedAssignment //
        Q.Acyclic (G.splitVertices {i, j}) ∧ EndsAt (Q.next (G.splitVertices {i, j})) a b} where
  toFun P := ⟨P.val.split G {i, j}, P.val.split_acyclic G {i, j} P.property.1,
    P.val.split_path_of_follows G P.property.1 ha hb hi hj P.property.2⟩
  inj' := by
    intro P Q he
    apply Subtype.ext
    apply split_injective G ({i, j} : Set V) _ (congrArg Subtype.val he)
    intro v hv e f he hf
    rcases (show v = i ∨ v = j by simpa using hv) with hv | hv
    · subst v
      exact (hi e he).trans (hi f hf).symm
    · subst v
      exact hjo e f he hf

end DirectedAssignment
end LorentzMirror.Retention.ArrowGraph
