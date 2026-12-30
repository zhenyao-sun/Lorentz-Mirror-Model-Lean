import LorentzMirror.Escape.Retention.DirectedAssignment
import LorentzMirror.Escape.Retention.ContractArrow

namespace LorentzMirror.Retention.ArrowGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : ArrowGraph V E)

/-- Splicing a boundary source into a boundary sink deletes the source label
and redirects the sink arrow to the old source's head. -/
def spliceGraph (s t : E) : ArrowGraph V {a : E // a ≠ s} where
  tail a := G.tail a.val
  head a := if a.val = t then G.head s else G.head a.val

variable {s t : E} (hs : G.tail s = none) (ht : G.head t = none)
  (hsh : G.head s ≠ none)

include ht hsh in
private theorem sink_ne_source : t ≠ s := fun he => hsh (he ▸ ht)

private def spliceArrivalTo (a : G.Arrival) : (G.spliceGraph s t).Arrival :=
  if ha : a.val = s then
    ⟨⟨t, sink_ne_source G ht hsh⟩, by simp [spliceGraph, hsh]⟩
  else
    ⟨⟨a.val, ha⟩, by
      have hne : a.val ≠ t := fun he => a.property (he ▸ ht)
      simpa [spliceGraph, hne] using a.property⟩

private def spliceArrivalFrom (a : (G.spliceGraph s t).Arrival) : G.Arrival :=
  if ha : a.val.val = t then ⟨s, hsh⟩
  else ⟨a.val.val, by simpa [spliceGraph, ha] using a.property⟩

private def spliceArrival : G.Arrival ≃ (G.spliceGraph s t).Arrival where
  toFun := spliceArrivalTo G ht hsh
  invFun := spliceArrivalFrom G hsh
  left_inv a := by
    apply Subtype.ext
    by_cases ha : a.val = s
    · simp [spliceArrivalTo, spliceArrivalFrom, ha]
    · have hne : a.val ≠ t := fun he => a.property (he ▸ ht)
      simp [spliceArrivalTo, spliceArrivalFrom, ha, hne]
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    by_cases ha : a.val.val = t
    · simp [spliceArrivalTo, spliceArrivalFrom, ha]
    · simp [spliceArrivalTo, spliceArrivalFrom, ha, a.val.property]

private def spliceDeparture : G.Departure ≃ (G.spliceGraph s t).Departure where
  toFun a := ⟨⟨a.val, fun he => a.property (he ▸ hs)⟩, a.property⟩
  invFun a := ⟨a.val.val, a.property⟩
  left_inv a := rfl
  right_inv a := rfl

private theorem spliceArrival_head (a : G.Arrival) :
    (G.spliceGraph s t).head (spliceArrival G ht hsh a).val = G.head a.val := by
  change (G.spliceGraph s t).head (spliceArrivalTo G ht hsh a).val = G.head a.val
  by_cases ha : a.val = s
  · simp [spliceArrivalTo, spliceGraph, ha]
  · have hne : a.val ≠ t := fun he => a.property (he ▸ ht)
    simp [spliceArrivalTo, spliceGraph, ha, hne]

/-- A source–sink splice transports the full local pairing assignment
bijectively, before any restriction on circuits. -/
def spliceAssignmentEquiv : G.DirectedAssignment ≃ (G.spliceGraph s t).DirectedAssignment where
  toFun P :=
    { pair := (spliceArrival G ht hsh).symm.trans (P.pair.trans (spliceDeparture G hs))
      atVertex a := by
        let b := (spliceArrival G ht hsh).symm a
        have he := spliceArrival_head G ht hsh b
        rw [Equiv.apply_symm_apply] at he
        exact (P.atVertex b).trans he.symm }
  invFun Q :=
    { pair := (spliceArrival G ht hsh).trans (Q.pair.trans (spliceDeparture G hs).symm)
      atVertex a := (Q.atVertex _).trans (spliceArrival_head G ht hsh a) }
  left_inv P := by
    apply DirectedAssignment.ext_pair
    ext a
    simp
  right_inv Q := by
    apply DirectedAssignment.ext_pair
    ext a
    simp

include hs in
private theorem oldNext_ne_source (P : G.DirectedAssignment) (a : E) :
    P.next G a ≠ some s := by
  unfold DirectedAssignment.next
  split
  · simp
  · intro h
    exact (P.pair _).property (by rw [Option.some.inj h, hs])

include ht in
private theorem oldNext_sink (P : G.DirectedAssignment) : P.next G t = none := by
  simp [DirectedAssignment.next, ht]

private theorem transported_next (P : G.DirectedAssignment) (a : {a : E // a ≠ s}) :
    (G.spliceAssignmentEquiv hs ht hsh P).next (G.spliceGraph s t) a =
      contractArrow (splice (P.next G) t s) s a := by
  have hnone (x) : P.next G x = none ↔ G.head x = none := by
    by_cases hx : G.head x = none <;> simp [DirectedAssignment.next, hx]
  by_cases ha : a.val = t
  · have hA : (G.spliceGraph s t).head a ≠ none := by simpa [spliceGraph, ha] using hsh
    have hx : (spliceArrival G ht hsh).symm ⟨a, hA⟩ = ⟨s, hsh⟩ := by
      apply Subtype.ext
      change (spliceArrivalFrom G hsh ⟨a,hA⟩).val = s
      simp [spliceArrivalFrom, ha]
    have hst : s ≠ t := (sink_ne_source G ht hsh).symm
    rw [contractArrow, show splice (P.next G) t s a.val = some s by simp [splice, ha],
      if_pos rfl, show splice (P.next G) t s s = P.next G s by simp [splice, hst]]
    rw [DirectedAssignment.next, dite_eq_right hA, DirectedAssignment.next, dite_eq_right hsh]
    change some ((spliceDeparture G hs) (P.pair ((spliceArrival G ht hsh).symm ⟨a, hA⟩))).val = _
    have hne : (P.pair ⟨s,hsh⟩).val ≠ s := fun he => (P.pair ⟨s,hsh⟩).property (by rw [he, hs])
    rw [hx, keepArrow_some hne]
    rfl
  · have hsame : (G.spliceGraph s t).head a = G.head a.val := by simp [spliceGraph, ha]
    rw [contractArrow, show splice (P.next G) t s a.val = P.next G a.val by simp [splice, ha],
      if_neg (G.oldNext_ne_source hs P a.val)]
    by_cases hv : G.head a.val = none
    · rw [DirectedAssignment.next, dite_eq_left (hsame.trans hv), (hnone _).mpr hv]
      rfl
    · have hv' : (G.spliceGraph s t).head a ≠ none := fun h => hv (hsame.symm.trans h)
      have he : (spliceArrival G ht hsh).symm ⟨a, hv'⟩ = ⟨a.val, hv⟩ := by
        apply Subtype.ext
        change (spliceArrivalFrom G hsh ⟨a,hv'⟩).val = a.val
        simp [spliceArrivalFrom, ha]
      rw [DirectedAssignment.next, dite_eq_right hv', DirectedAssignment.next, dite_eq_right hv]
      change some ((spliceDeparture G hs) (P.pair ((spliceArrival G ht hsh).symm ⟨a, hv'⟩))).val = _
      have hne : (P.pair ⟨a.val,hv⟩).val ≠ s := fun he => (P.pair ⟨a.val,hv⟩).property (by rw [he, hs])
      rw [he, keepArrow_some hne]
      rfl

/-- The spliced network is acyclic exactly for old acyclic assignments in
which the designated source does not run into the designated sink. -/
theorem spliceAssignment_acyclic_iff (P : G.DirectedAssignment) :
    (G.spliceAssignmentEquiv hs ht hsh P).Acyclic (G.spliceGraph s t) ↔
      P.Acyclic G ∧ ¬ EndsAt (P.next G) s t := by
  have hn (a) : splice (P.next G) t s a = some s → a = t := by
    intro h
    by_contra ha
    rw [splice, Function.update_of_ne ha] at h
    exact G.oldNext_ne_source hs P a h
  have he := contractArrow_acyclic_iff (sink_ne_source G ht hsh)
    (show splice (P.next G) t s t = some s by simp [splice]) hn
  have hnext : (G.spliceAssignmentEquiv hs ht hsh P).next (G.spliceGraph s t) =
      contractArrow (splice (P.next G) t s) s := funext (G.transported_next hs ht hsh P)
  unfold DirectedAssignment.Acyclic
  rw [hnext, he]
  constructor
  · intro h
    have hP : ∀ a, ReachesSink (P.next G) a := by
      refine reachesSink_of_decreasing_rank _ (fun a => Nat.find (h a)) ?_
      intro a b hab
      have ha : a ≠ t := fun hh => by subst a; rw [G.oldNext_sink ht P] at hab; contradiction
      exact sinkHeight_lt h (by rwa [splice, Function.update_of_ne ha])
    exact ⟨hP, (splice_acyclic_iff (G.oldNext_sink ht P) hP).mp h⟩
  · rintro ⟨hP, hp⟩
    exact (splice_acyclic_iff (G.oldNext_sink ht P) hP).mpr hp

/-- Splicing preserves the outgoing degree at every interior vertex. -/
def spliceExitEquiv (v : V) :
    {a : E // G.tail a = some v} ≃ {a : {a : E // a ≠ s} // (G.spliceGraph s t).tail a = some v} where
  toFun a := ⟨⟨a.val, fun he => by
    have h := a.property
    rw [he, hs] at h
    contradiction⟩, a.property⟩
  invFun a := ⟨a.val.val, a.property⟩
  left_inv a := rfl
  right_inv a := rfl

/-- Splicing preserves the incoming degree at every interior vertex. -/
def spliceEntranceEquiv (v : V) :
    {a : E // G.head a = some v} ≃ {a : {a : E // a ≠ s} // (G.spliceGraph s t).head a = some v} where
  toFun a :=
    let b : G.Arrival := ⟨a.val, by rw [a.property]; exact Option.some_ne_none v⟩
    ⟨(spliceArrival G ht hsh b).val, (spliceArrival_head G ht hsh b).trans a.property⟩
  invFun a :=
    let b : (G.spliceGraph s t).Arrival := ⟨a.val, by rw [a.property]; exact Option.some_ne_none v⟩
    ⟨((spliceArrival G ht hsh).symm b).val, by
      have h := spliceArrival_head G ht hsh ((spliceArrival G ht hsh).symm b)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm.trans a.property⟩
  left_inv a := by
    apply Subtype.ext
    exact congrArg (fun z : G.Arrival => z.val)
      ((spliceArrival G ht hsh).symm_apply_apply ⟨a.val, by rw [a.property]; exact Option.some_ne_none v⟩)
  right_inv a := by
    apply Subtype.ext
    exact congrArg (fun z : (G.spliceGraph s t).Arrival => z.val)
      ((spliceArrival G ht hsh).apply_symm_apply ⟨a.val, by rw [a.property]; exact Option.some_ne_none v⟩)

/-- The exact combinatorial splice correspondence on acyclic assignments. -/
def spliceAcyclicEquiv :
    {P : G.DirectedAssignment // P.Acyclic G ∧ ¬ EndsAt (P.next G) s t} ≃
      {Q : (G.spliceGraph s t).DirectedAssignment // Q.Acyclic (G.spliceGraph s t)} :=
  (G.spliceAssignmentEquiv hs ht hsh).subtypeEquiv
    fun P => (G.spliceAssignment_acyclic_iff hs ht hsh P).symm

end LorentzMirror.Retention.ArrowGraph
