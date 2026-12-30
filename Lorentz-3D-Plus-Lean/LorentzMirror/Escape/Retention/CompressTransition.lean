import LorentzMirror.Escape.Retention.ResidualPrefix

namespace LorentzMirror.Retention.ArrowGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : ArrowGraph V E)
  (s : G.Arrival) (e : G.Departure)

/-- Contract a revealed local transition by concatenating its two arrow
routes. The retained first label has the second arrow's head. -/
def compressGraph : ArrowGraph V {a : E // a ≠ e.val} where
  head a := if a.val = s.val then G.head e.val else G.head a.val
  tail a := G.tail a.val

variable (hne : s.val ≠ e.val)

private def compressArrivalTo (a : {a : G.Arrival // a ≠ s}) :
    (G.compressGraph s e).Arrival :=
  if h : a.val.val = e.val then
    ⟨⟨s.val,hne⟩,by
      change (if s.val = s.val then G.head e.val else G.head s.val) ≠ none
      rw [if_pos rfl, ← h]
      exact a.val.property⟩
  else
    ⟨⟨a.val.val,h⟩,by
      have ha : a.val.val ≠ s.val := fun hs => a.property (Subtype.ext hs)
      simpa [compressGraph, ha] using a.val.property⟩

private def compressArrivalFrom (a : (G.compressGraph s e).Arrival) :
    {a : G.Arrival // a ≠ s} :=
  if h : a.val.val = s.val then
    ⟨⟨e.val,by simpa [compressGraph, h] using a.property⟩,
      fun he => hne (congrArg Subtype.val he).symm⟩
  else
    ⟨⟨a.val.val,by simpa [compressGraph, h] using a.property⟩,
      fun he => h (congrArg Subtype.val he)⟩

def compressArrival : {a : G.Arrival // a ≠ s} ≃ (G.compressGraph s e).Arrival where
  toFun := G.compressArrivalTo s e hne
  invFun := G.compressArrivalFrom s e hne
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    by_cases h : a.val.val = e.val
    · simp [compressArrivalTo, compressArrivalFrom, h]
    · have ha : a.val.val ≠ s.val := fun hs => a.property (Subtype.ext hs)
      simp [compressArrivalTo, compressArrivalFrom, h, ha]
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    by_cases h : a.val.val = s.val
    · simp [compressArrivalTo, compressArrivalFrom, h]
    · simp [compressArrivalTo, compressArrivalFrom, h, a.val.property]

def compressDeparture :
    {a : G.Departure // a ≠ e} ≃ (G.compressGraph s e).Departure where
  toFun a := ⟨⟨a.val.val,fun h => a.property (Subtype.ext h)⟩,a.val.property⟩
  invFun a := ⟨⟨a.val.val,a.property⟩,fun h => a.val.property (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem compressArrival_head (a : {a : G.Arrival // a ≠ s}) :
    (G.compressGraph s e).head (G.compressArrival s e hne a).val = G.head a.val.val := by
  change (G.compressGraph s e).head (G.compressArrivalTo s e hne a).val = _
  by_cases h : a.val.val = e.val
  · simp [compressArrivalTo, compressGraph, h]
  · have ha : a.val.val ≠ s.val := fun hs => a.property (Subtype.ext hs)
    simp [compressArrivalTo, compressGraph, h, ha]

private theorem compressDeparture_tail (a : {a : G.Departure // a ≠ e}) :
    (G.compressGraph s e).tail (G.compressDeparture s e a).val = G.tail a.val.val := rfl

variable (he : G.tail e.val = G.head s.val)

/-- A local bond concatenation identifies every pairing that has the
revealed transition with a unique pairing on the compressed labels. -/
noncomputable def compressAssignmentEquiv :
    {P : G.DirectedAssignment // P.pair s = e} ≃ (G.compressGraph s e).DirectedAssignment :=
  G.relabelPinnedEquiv s e _ (G.compressArrival s e hne) (G.compressDeparture s e)
    (G.compressArrival_head s e hne) (G.compressDeparture_tail s e) he

/-- Surviving arrival-to-departure transitions retain their pairing under
the two relabellings of incidences. -/
theorem compressAssignment_pair (P : {P : G.DirectedAssignment // P.pair s = e})
    (a : {a : G.Arrival // a ≠ s}) :
    ((G.compressAssignmentEquiv s e hne he) P).pair (G.compressArrival s e hne a) =
      G.compressDeparture s e ⟨P.val.pair a.val,
        fun h => a.property (P.val.pair.injective (h.trans P.property.symm))⟩ :=
  G.relabelPinned_pair s e _ _ _ _ _ he P a

private theorem pinned_next_at (P : {P : G.DirectedAssignment // P.pair s = e}) :
    P.val.next G s.val = some e.val := by
  simp [DirectedAssignment.next, s.property, P.property]

private theorem pinned_predecessor (P : {P : G.DirectedAssignment // P.pair s = e}) (a : E)
    (h : P.val.next G a = some e.val) : a = s.val := by
  unfold DirectedAssignment.next at h
  split at h
  · contradiction
  · have hp : P.val.pair _ = e := Subtype.ext (Option.some.inj h)
    exact congrArg Subtype.val (P.val.pair.injective (hp.trans P.property.symm))

/-- The compressed traversal skips exactly the pinned second arrow. -/
theorem compressAssignment_next (P : {P : G.DirectedAssignment // P.pair s = e})
    (a : {a : E // a ≠ e.val}) :
    ((G.compressAssignmentEquiv s e hne he) P).next (G.compressGraph s e) a =
      contractArrow (P.val.next G) e.val a := by
  classical
  let H := G.compressGraph s e
  let Q := (G.compressAssignmentEquiv s e hne he) P
  have follow (b : {b : G.Arrival // b ≠ s}) :
      Q.next H (G.compressArrival s e hne b).val = keepArrow e.val (P.val.next G b.val.val) := by
    let c := G.compressArrival s e hne b
    have hc : H.head c.val ≠ none := c.property
    have hb : G.head b.val.val ≠ none := b.val.property
    have hn : (P.val.pair b.val).val ≠ e.val :=
      fun h => b.property (P.val.pair.injective ((Subtype.ext h : P.val.pair b.val = e).trans
        P.property.symm))
    change Q.next H c.val = _
    unfold DirectedAssignment.next
    rw [dite_eq_right hc, dite_eq_right hb]
    change (some ((G.compressAssignmentEquiv s e hne he P).pair
      (G.compressArrival s e hne b)).val) = keepArrow e.val (some (P.val.pair b.val).val)
    rw [keepArrow_some hn]
    unfold compressAssignmentEquiv
    rw [relabelPinned_pair]
    rfl
  by_cases hs : a.val = s.val
  · have hnext : P.val.next G a.val = some e.val := hs ▸ G.pinned_next_at s e P
    rw [contractArrow, if_pos hnext]
    have hhead : H.head a = G.head e.val := by simp [H, compressGraph, hs]
    by_cases hh : G.head e.val = none
    · simp only [DirectedAssignment.next, show (G.compressGraph s e).head a = none from hhead.trans hh,
        hh, dite_true, keepArrow]
    · let b : {b : G.Arrival // b ≠ s} :=
        ⟨⟨e.val,hh⟩,fun h => hne (congrArg Subtype.val h).symm⟩
      have hb : (G.compressArrival s e hne b).val = a := by
        apply Subtype.ext
        change (G.compressArrivalTo s e hne b).val.val = a.val
        simp [compressArrivalTo, b, hs]
      change Q.next H a = _
      rw [← hb]
      exact follow b
  · have hnext : P.val.next G a.val ≠ some e.val :=
      fun h => hs (G.pinned_predecessor s e P a.val h)
    rw [contractArrow, if_neg hnext]
    have hhead : H.head a = G.head a.val := by simp [H, compressGraph, hs]
    by_cases hh : G.head a.val = none
    · simp only [DirectedAssignment.next, show (G.compressGraph s e).head a = none from hhead.trans hh,
        hh, dite_true, keepArrow]
    · let b : {b : G.Arrival // b ≠ s} :=
        ⟨⟨a.val,hh⟩,fun h => hs (congrArg Subtype.val h)⟩
      have hb : (G.compressArrival s e hne b).val = a := by
        apply Subtype.ext
        change (G.compressArrivalTo s e hne b).val.val = a.val
        simp [compressArrivalTo, b, a.property]
      change Q.next H a = keepArrow e.val (P.val.next G b.val.val)
      rw [← hb]
      exact follow b

/-- Local route compression preserves acyclicity and therefore preserves
the uniform finite law under the specified transition. -/
noncomputable def compressAcyclicEquiv :
    {P : G.DirectedAssignment // P.pair s = e ∧ P.Acyclic G} ≃
      {Q : (G.compressGraph s e).DirectedAssignment // Q.Acyclic (G.compressGraph s e)} :=
  (show {P : G.DirectedAssignment // P.pair s = e ∧ P.Acyclic G} ≃
      {P : {P : G.DirectedAssignment // P.pair s = e} // P.val.Acyclic G} from
    ⟨fun P => ⟨⟨P.val,P.property.1⟩,P.property.2⟩,
      fun P => ⟨P.val.val,P.val.property,P.property⟩,fun _ => rfl,fun _ => rfl⟩).trans
    ((G.compressAssignmentEquiv s e hne he).subtypeEquiv fun P => by
      unfold DirectedAssignment.Acyclic
      have hh := funext (G.compressAssignment_next s e hne he P)
      rw [hh]
      exact (contractArrow_acyclic_iff hne (G.pinned_next_at s e P)
        (fun a h => G.pinned_predecessor s e P a h)).symm)


/-- The arrival label at the glued head is represented by the first
arrow of the pinned pair. All other arrival labels are unchanged. -/
theorem compressArrival_raw (a : {a : G.Arrival // a ≠ s}) :
    (G.compressArrival s e hne a).val.val =
      if a.val.val = e.val then s.val else a.val.val := by
  change (G.compressArrivalTo s e hne a).val.val = _
  by_cases h : a.val.val = e.val <;> simp [compressArrivalTo, h]

end LorentzMirror.Retention.ArrowGraph
