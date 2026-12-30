import LorentzMirror.Escape.Retention.PathMass
import LorentzMirror.Escape.Retention.CompressReports

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical BigOperators

variable {V E : Type*} (G : ArrowGraph V E)

/-- Split every arrow into its two labelled halves. Each added vertex has
exactly one incoming and one outgoing half, also for loops and direct
terminal arrows. -/
def subdivided : ArrowGraph (V ⊕ E) (E ⊕ E) where
  tail := Sum.elim (fun e => (G.tail e).map Sum.inl) (fun e => some (.inr e))
  head := Sum.elim (fun e => some (.inr e)) (fun e => (G.head e).map Sum.inl)

@[simp] theorem subdivided_tail_left (e : E) :
    G.subdivided.tail (.inl e) = (G.tail e).map Sum.inl := rfl

@[simp] theorem subdivided_tail_right (e : E) :
    G.subdivided.tail (.inr e) = some (.inr e) := rfl

@[simp] theorem subdivided_head_left (e : E) :
    G.subdivided.head (.inl e) = some (.inr e) := rfl

@[simp] theorem subdivided_head_right (e : E) :
    G.subdivided.head (.inr e) = (G.head e).map Sum.inl := rfl

def splitArrival : E ⊕ G.Arrival ≃ G.subdivided.Arrival where
  toFun
    | .inl e => ⟨.inl e, by simp⟩
    | .inr a => ⟨.inr a.val, by simpa using a.property⟩
  invFun := fun ⟨e,he⟩ => match e with
    | .inl a => .inl a
    | .inr a => .inr ⟨a, by simpa using he⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨a,ha⟩; cases a <;> rfl

def splitDeparture : E ⊕ G.Departure ≃ G.subdivided.Departure where
  toFun
    | .inl e => ⟨.inr e, by simp⟩
    | .inr a => ⟨.inl a.val, by simpa using a.property⟩
  invFun := fun ⟨e,he⟩ => match e with
    | .inl a => .inr ⟨a, by simpa using he⟩
    | .inr a => .inl a
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨a,ha⟩; cases a <;> rfl

/-- Insert the forced transition at every midpoint, and retain the
original pairing at every original vertex. -/
def subdivideAssignment (P : G.DirectedAssignment) : G.subdivided.DirectedAssignment where
  pair := G.splitArrival.symm.trans ((Equiv.sumCongr (Equiv.refl E) P.pair).trans G.splitDeparture)
  atVertex a := by
    obtain ⟨x,rfl⟩ := G.splitArrival.surjective a
    cases x with
    | inl e => rfl
    | inr x => exact congrArg (Option.map Sum.inl) (P.atVertex x)

private def decodedPair (Q : G.subdivided.DirectedAssignment) :
    E ⊕ G.Arrival ≃ E ⊕ G.Departure :=
  G.splitArrival.trans (Q.pair.trans G.splitDeparture.symm)

private theorem decodedPair_midpoint (Q : G.subdivided.DirectedAssignment) (e : E) :
    G.decodedPair Q (.inl e) = .inl e := by
  have h := Q.atVertex (G.splitArrival (.inl e))
  have hp := G.splitDeparture.apply_symm_apply (Q.pair (G.splitArrival (.inl e)))
  change G.splitDeparture (G.decodedPair Q (.inl e)) = _ at hp
  rw [← hp] at h
  cases hc : G.decodedPair Q (.inl e) with
  | inl f =>
    rw [hc] at h
    change some (Sum.inr f) = some (Sum.inr e) at h
    exact congrArg Sum.inl (Sum.inr.inj (Option.some.inj h))
  | inr a =>
    rw [hc] at h
    change (G.tail a.val).map Sum.inl = some (Sum.inr e) at h
    cases ht : G.tail a.val <;> simp [ht] at h

private theorem decodedPair_old (Q : G.subdivided.DirectedAssignment) (a : G.Arrival) :
    ∃ b : G.Departure, G.decodedPair Q (.inr a) = .inr b := by
  cases h : G.decodedPair Q (.inr a) with
  | inl e =>
    have hh : Sum.inr a = Sum.inl e := (G.decodedPair Q).injective (h.trans (G.decodedPair_midpoint Q e).symm)
    contradiction
  | inr b => exact ⟨b,rfl⟩

/-- Suppressing the vertices inserted by subdivision is a bijection on
full labelled assignments before imposing acyclicity. -/
noncomputable def suppressAssignment (Q : G.subdivided.DirectedAssignment) : G.DirectedAssignment := by
  let f (a : G.Arrival) := (G.decodedPair_old Q a).choose
  have hf (a : G.Arrival) : G.decodedPair Q (.inr a) = .inr (f a) :=
    (G.decodedPair_old Q a).choose_spec
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩, ?_⟩
  · intro a b h
    exact Sum.inr.inj ((G.decodedPair Q).injective ((hf a).trans (h ▸ (hf b).symm)))
  · intro b
    obtain ⟨x,hx⟩ := (G.decodedPair Q).surjective (.inr b)
    cases x with
    | inl x => rw [G.decodedPair_midpoint] at hx; contradiction
    | inr a => exact ⟨a,Sum.inr.inj ((hf a).symm.trans hx)⟩
  · intro a
    have h := Q.atVertex (G.splitArrival (.inr a))
    have hp := G.splitDeparture.apply_symm_apply (Q.pair (G.splitArrival (.inr a)))
    change G.splitDeparture (G.decodedPair Q (.inr a)) = _ at hp
    rw [hf] at hp
    rw [← hp] at h
    change (G.tail (f a).val).map (Sum.inl : V → V ⊕ E) = (G.head a.val).map Sum.inl at h
    exact Option.map_injective Sum.inl_injective h

private theorem decodedPair_suppress (Q : G.subdivided.DirectedAssignment) (a : G.Arrival) :
    G.decodedPair Q (.inr a) = .inr ((G.suppressAssignment Q).pair a) :=
  (G.decodedPair_old Q a).choose_spec

private theorem subdivide_suppress (Q : G.subdivided.DirectedAssignment) :
    G.subdivideAssignment (G.suppressAssignment Q) = Q := by
  apply DirectedAssignment.ext_pair
  apply Equiv.ext
  intro a
  obtain ⟨x,rfl⟩ := G.splitArrival.surjective a
  have hq := G.splitDeparture.apply_symm_apply (Q.pair (G.splitArrival x))
  change G.splitDeparture (G.decodedPair Q x) = _ at hq
  rw [← hq]
  simp only [subdivideAssignment, Equiv.trans_apply, Equiv.symm_apply_apply]
  apply congrArg G.splitDeparture
  cases x with
  | inl a => exact (G.decodedPair_midpoint Q a).symm
  | inr a => exact (G.decodedPair_suppress Q a).symm

private theorem subdivideAssignment_injective : Function.Injective G.subdivideAssignment := by
  intro P Q h
  apply DirectedAssignment.ext_pair
  apply Equiv.ext
  intro a
  have he := congrArg (fun X : G.subdivided.DirectedAssignment => X.pair (G.splitArrival (.inr a))) h
  simp only [subdivideAssignment, Equiv.trans_apply, Equiv.symm_apply_apply] at he
  change G.splitDeparture (.inr (P.pair a)) = G.splitDeparture (.inr (Q.pair a)) at he
  exact Sum.inr.inj (G.splitDeparture.injective he)

noncomputable def subdivideAssignmentEquiv : G.DirectedAssignment ≃ G.subdivided.DirectedAssignment where
  toFun := G.subdivideAssignment
  invFun := G.suppressAssignment
  left_inv P := G.subdivideAssignment_injective (G.subdivide_suppress (G.subdivideAssignment P))
  right_inv := G.subdivide_suppress

section Paths

variable [DecidableEq V] [DecidableEq E] (P : G.DirectedAssignment)

@[simp] theorem subdivideAssignment_next_left (e : E) :
    (G.subdivideAssignment P).next G.subdivided (.inl e) = some (.inr e) := by
  simp only [DirectedAssignment.next, subdivided_head_left, Option.some_ne_none, dite_eq_right]
  rfl

@[simp] theorem subdivideAssignment_next_right (e : E) :
    (G.subdivideAssignment P).next G.subdivided (.inr e) = (P.next G e).map Sum.inl := by
  by_cases h : G.head e = none
  · simp [DirectedAssignment.next, h]
  · have hs : G.subdivided.head (.inr e) ≠ none := by simpa using h
    rw [DirectedAssignment.next, dite_eq_right hs, DirectedAssignment.next, dite_eq_right h]
    rfl

/-- A path from either half of an original arrow ends at the second half
of the same terminal arrow as the original path. -/
theorem subdivide_endsAt {e z : E} (h : EndsAt (P.next G) e z) :
    EndsAt ((G.subdivideAssignment P).next G.subdivided) (.inr e) (.inr z) := by
  induction h with
  | terminal h => exact .terminal (by simp [h])
  | step h _ ih =>
    exact .step (by simp [h]) (.step (G.subdivideAssignment_next_left P _) ih)

private def forgetHalf : E ⊕ E → E := Sum.elim id id

private theorem suppress_endsAt {e z : E ⊕ E}
    (h : EndsAt ((G.subdivideAssignment P).next G.subdivided) e z) :
    EndsAt (P.next G) (forgetHalf e) (forgetHalf z) := by
  induction h with
  | @terminal a h =>
    cases a with
    | inl a => simp at h
    | inr a =>
      have ha := G.subdivideAssignment_next_right P a
      rw [h, eq_comm, Option.map_eq_none_iff] at ha
      exact .terminal ha
  | @step a b z h _ ih =>
    cases a with
    | inl a =>
      have hb : .inr a = b := Option.some.inj ((G.subdivideAssignment_next_left P a).symm.trans h)
      subst b
      exact ih
    | inr a =>
      rw [G.subdivideAssignment_next_right] at h
      cases ha : P.next G a with
      | none => simp [ha] at h
      | some t =>
        have hb : .inl t = b := Option.some.inj (by simpa [ha] using h)
        subst b
        exact .step ha ih

theorem subdivideAssignment_acyclic_iff :
    (G.subdivideAssignment P).Acyclic G.subdivided ↔ P.Acyclic G := by
  constructor
  · intro h a
    obtain ⟨z,hz⟩ := EndsAt.exists_of_reachesSink (h (.inr a))
    exact (G.suppress_endsAt P hz).reachesSink
  · intro h a
    cases a with
    | inl a =>
      obtain ⟨z,hz⟩ := EndsAt.exists_of_reachesSink (h a)
      exact (EndsAt.step (G.subdivideAssignment_next_left P a) (G.subdivide_endsAt P hz)).reachesSink
    | inr a =>
      obtain ⟨z,hz⟩ := EndsAt.exists_of_reachesSink (h a)
      exact (G.subdivide_endsAt P hz).reachesSink

end Paths

variable [DecidableEq V] [DecidableEq E]

/-- Every acyclic labelled completion of the subdivided graph comes
from a unique acyclic completion of the original graph. -/
noncomputable def subdividedAcyclicEquiv :
    G.AcyclicAssignments ≃ G.subdivided.AcyclicAssignments :=
  G.subdivideAssignmentEquiv.subtypeEquiv fun P => (G.subdivideAssignment_acyclic_iff P).symm

@[simp] theorem subdivided_terminalOf (Q : G.AcyclicAssignments) (e : E) :
    G.subdivided.terminalOf (G.subdividedAcyclicEquiv Q).val (G.subdividedAcyclicEquiv Q).property (.inr e) =
      .inr (G.terminalOf Q.val Q.property e) := by
  apply EndsAt.unique (G.subdivided.terminalOf_spec _ _ _)
  exact G.subdivide_endsAt Q.val (G.terminalOf_spec Q.val Q.property e)

variable [Fintype E]

/-- Endpoint weights on original labels and weights on their subdivided
midpoint probes give exactly the same squared mass on directed paths. -/
theorem subdivided_pathMass_sq {I : Type*} [Fintype I]
    (Q : G.AcyclicAssignments) (label : I → E) (w : I → ℝ) :
    let Q' := G.subdividedAcyclicEquiv Q
    (∑ z, (G.subdivided.terminalPathMass Q'.val Q'.property (fun i => .inr (label i)) w z)^2) =
      ∑ z, (G.terminalPathMass Q.val Q.property label w z)^2 := by
  dsimp only
  rw [G.subdivided.sum_terminalPathMass_sq, G.sum_terminalPathMass_sq]
  simp only [G.subdivided_terminalOf, Sum.inr.injEq]

end LorentzMirror.Retention.ArrowGraph
