import LorentzMirror.Escape.Retention.ArrowWalk

namespace LorentzMirror.Retention.ArrowGraph

variable {V E : Type*} (G : ArrowGraph V E)

abbrev Arrival := {a : E // G.head a ≠ none}
abbrev Departure := {a : E // G.tail a ≠ none}

/-- A full assignment matches each interior arrival bijectively to an
interior departure at the same vertex. Terminal arrows need no partner. -/
structure DirectedAssignment where
  pair : G.Arrival ≃ G.Departure
  atVertex : ∀ a : G.Arrival, G.tail (pair a).val = G.head a.val

theorem DirectedAssignment.ext_pair {P Q : G.DirectedAssignment} (h : P.pair = Q.pair) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

variable [DecidableEq V]

/-- Successor on arrow labels along a full assignment. -/
def DirectedAssignment.next (A : G.DirectedAssignment) (a : E) : Option E :=
  if h : G.head a = none then none else some (A.pair ⟨a, h⟩).val

def DirectedAssignment.Acyclic (A : G.DirectedAssignment) : Prop :=
  ∀ a, ReachesSink (A.next G) a

variable [DecidableEq E]

/-- A complete closed traversal, with all terminal arrows attached to the
boundary vertex and each labelled arrow used exactly once. -/
structure CompleteWalk where
  arrows : List E
  walk : G.Walk none none arrows
  nodup : arrows.Nodup
  complete : ∀ a, a ∈ arrows

namespace CompleteWalk

variable {G} (T : G.CompleteWalk)

def time (a : E) : ℕ := T.arrows.idxOf a

theorem time_lt_length (a : E) : T.time a < T.arrows.length :=
  List.idxOf_lt_length_of_mem (T.complete a)

theorem at_time (a : E) : T.arrows[T.time a]'(T.time_lt_length a) = a :=
  List.getElem_idxOf (T.time_lt_length a)

theorem time_at (i : ℕ) (hi : i < T.arrows.length) : T.time (T.arrows[i]'hi) = i :=
  List.get_idxOf T.nodup ⟨i, hi⟩

theorem after_arrival_lt (a : G.Arrival) : T.time a.val + 1 < T.arrows.length := by
  have hi := T.time_lt_length a.val
  by_contra! hn
  have hlast : T.time a.val + 1 = T.arrows.length := by omega
  have h := T.walk.end_eq G (T.time a.val) hi hlast
  rw [T.at_time] at h
  exact a.property h

theorem departure_time_pos (b : G.Departure) : 0 < T.time b.val := by
  have hi := T.time_lt_length b.val
  by_contra! hn
  have hz : T.time b.val = 0 := by omega
  have h := T.walk.start_eq G (by omega)
  have he : T.arrows[0]'(by omega) = b.val := by
    have he' := T.at_time b.val
    simpa only [hz] using he'
  exact b.property (he ▸ h)

def following (a : G.Arrival) : G.Departure :=
  let b := T.arrows[T.time a.val + 1]'(T.after_arrival_lt a)
  ⟨b, by
    have h := T.walk.adjacent G (T.time a.val) (T.after_arrival_lt a)
    rw [T.at_time] at h
    exact h ▸ a.property⟩

theorem time_following (a : G.Arrival) : T.time (T.following a).val = T.time a.val + 1 :=
  T.time_at _ _

def preceding (b : G.Departure) : G.Arrival :=
  let i := T.time b.val - 1
  have hi : i + 1 < T.arrows.length := by have := T.time_lt_length b.val; have := T.departure_time_pos b; dsimp [i]; omega
  ⟨T.arrows[i]'(by omega), by
    have e : i + 1 = T.time b.val := by have := T.departure_time_pos b; dsimp [i]; omega
    have h := T.walk.adjacent G i hi
    simp only [e, T.at_time] at h
    exact h.symm ▸ b.property⟩

theorem time_preceding (b : G.Departure) : T.time (T.preceding b).val = T.time b.val - 1 :=
  T.time_at _ _

theorem time_injective : Function.Injective T.time := by
  intro a b h
  have ha := T.at_time a
  have hb := T.at_time b
  simpa only [h, hb] using ha.symm

/-- Cut the chronological walk at each boundary passage. Its interior
successors are the required full arrival-to-departure assignment. -/
def assignment : G.DirectedAssignment where
  pair :=
    { toFun := T.following
      invFun := T.preceding
      left_inv := fun a => Subtype.ext (T.time_injective (by rw [T.time_preceding, T.time_following]; omega))
      right_inv := fun b => Subtype.ext (T.time_injective (by
        rw [T.time_following, T.time_preceding]
        exact Nat.sub_add_cancel (T.departure_time_pos b))) }
  atVertex a := by
    have h := T.walk.adjacent G (T.time a.val) (T.after_arrival_lt a)
    rw [T.at_time] at h
    exact h.symm

theorem assignment_acyclic [Fintype E] : (T.assignment).Acyclic G := by
  apply reachesSink_of_increasing_clock _ T.time
  intro a b hab
  unfold DirectedAssignment.next at hab
  split at hab
  · contradiction
  · have he := Option.some.inj hab
    rw [← he]
    change T.time (T.following _).val > T.time a
    rw [T.time_following]
    exact Nat.lt_succ_self _

end CompleteWalk

/-- Every balanced forest and local ordering admit a full acyclic assignment,
obtained by taking successive arrows of the greedy traversal. -/
theorem exists_acyclic_assignment_of_lastExit [Fintype E] {rank : E → ℕ} {last : V → E}
    (hb : ∀ v, (G.outgoing Finset.univ v).card = (G.incoming Finset.univ v).card)
    (hrank : ∀ a b, G.tail a = G.tail b → rank a = rank b → a = b)
    (hlastTail : ∀ v, G.tail (last v) = some v)
    (hlastRank : ∀ v a, G.tail a = some v → rank a ≤ rank (last v))
    (hforest : ∀ v, ReachesSink (fun x => G.head (last x)) v) :
    ∃ A : G.DirectedAssignment, A.Acyclic G := by
  obtain ⟨xs, hw, hn, hc⟩ := G.exists_ordered_eulerWalk hb hrank hlastTail hlastRank hforest
  let T : G.CompleteWalk := ⟨xs, hw, hn, hc⟩
  exact ⟨T.assignment, T.assignment_acyclic⟩

end LorentzMirror.Retention.ArrowGraph
