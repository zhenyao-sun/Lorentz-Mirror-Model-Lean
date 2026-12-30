import LorentzMirror.Escape.Retention.DirectedAssignment
import LorentzMirror.Escape.Retention.ContractArrow
import Mathlib.Logic.Equiv.Option

namespace LorentzMirror.Retention.ArrowGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : ArrowGraph V E)

/-- Delete the used source arrow and make the revealed departure a source.
Other labelled arrows keep both incidences. -/
def advanceGraph (s e : E) : ArrowGraph V {a : E // a ≠ s} where
  head a := G.head a.val
  tail a := if a.val = e then none else G.tail a.val

variable (s : G.Arrival) (e : G.Departure) (hs : G.tail s.val = none)

private def advanceArrival :
    {a : G.Arrival // a ≠ s} ≃ (G.advanceGraph s.val e.val).Arrival where
  toFun a := ⟨⟨a.val.val, fun he => a.property (Subtype.ext he)⟩, a.val.property⟩
  invFun a := ⟨⟨a.val.val, a.property⟩, fun he => a.val.property (congrArg Subtype.val he)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def advanceDeparture :
    {a : G.Departure // a ≠ e} ≃ (G.advanceGraph s.val e.val).Departure where
  toFun a := ⟨⟨a.val.val, fun h => a.val.property (by rw [h, hs])⟩, by
    have hn : a.val.val ≠ e.val := fun he => a.property (Subtype.ext he)
    simpa [advanceGraph, hn] using a.val.property⟩
  invFun a := ⟨⟨a.val.val, by
    have hn : a.val.val ≠ e.val := fun h => a.property (by simp [advanceGraph, h])
    simpa [advanceGraph, hn] using a.property⟩,
    fun he => a.property (by
      have h : a.val.val = e.val := congrArg Subtype.val he
      simp [advanceGraph, h])⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem advanceDeparture_tail (a : {a : G.Departure // a ≠ e}) :
    (G.advanceGraph s.val e.val).tail (advanceDeparture G s e hs a).val = G.tail a.val.val := by
  have hn : a.val.val ≠ e.val := fun h => a.property (Subtype.ext h)
  change (if a.val.val = e.val then none else G.tail a.val.val) = G.tail a.val.val
  rw [if_neg hn]

variable {G s e hs}

private def restrictPair (P : G.DirectedAssignment) (h : P.pair s = e) :
    {a : G.Arrival // a ≠ s} ≃ {b : G.Departure // b ≠ e} :=
  P.pair.subtypeEquiv fun a => by rw [← h, P.pair.injective.ne_iff]

private def extendPair (q : {a : G.Arrival // a ≠ s} ≃ {b : G.Departure // b ≠ e}) :
    G.Arrival ≃ G.Departure :=
  (Equiv.optionSubtypeNe s).symm.trans ((Equiv.optionCongr q).trans (Equiv.optionSubtypeNe e))

@[simp] private theorem extendPair_at
    (q : {a : G.Arrival // a ≠ s} ≃ {b : G.Departure // b ≠ e}) :
    extendPair q s = e := by
  simp [extendPair]

private theorem extendPair_away
    (q : {a : G.Arrival // a ≠ s} ≃ {b : G.Departure // b ≠ e}) {a : G.Arrival} (ha : a ≠ s) :
    extendPair q a = (q ⟨a, ha⟩).val := by
  simp [extendPair, Equiv.optionSubtypeNe_symm_of_ne ha]

variable (G s e hs)

section RelabelPinned

variable {F : Type*} (H : ArrowGraph V F)
  (A : {a : G.Arrival // a ≠ s} ≃ H.Arrival)
  (D : {a : G.Departure // a ≠ e} ≃ H.Departure)
  (hA : ∀ a, H.head (A a).val = G.head a.val.val)
  (hD : ∀ a, H.tail (D a).val = G.tail a.val.val)

/-- Relabel a locally pinned assignment after removing the pinned arrival
and departure. This is the common bijection for prefix deletion and
compression of fully revealed transitions. -/
noncomputable def relabelPinnedEquiv (he : G.tail e.val = G.head s.val) :
    {P : G.DirectedAssignment // P.pair s = e} ≃ H.DirectedAssignment where
  toFun P :=
    { pair := A.symm.trans ((restrictPair P.val P.property).trans D)
      atVertex a := by
        let b := A.symm a
        have hd := hD (restrictPair P.val P.property b)
        have ha := hA b
        rw [Equiv.apply_symm_apply] at ha
        exact hd.trans ((P.val.atVertex b.val).trans ha.symm) }
  invFun Q :=
    let q := A.trans (Q.pair.trans D.symm)
    ⟨{ pair := extendPair q
       atVertex a := by
         by_cases ha : a = s
         · subst a
           rw [extendPair_at]
           exact he
         · rw [extendPair_away q ha]
           let a' := A ⟨a,ha⟩
           have ht := hD (q ⟨a,ha⟩)
           change H.tail (D (D.symm (Q.pair a'))).val =
             G.tail (q ⟨a,ha⟩).val.val at ht
           rw [Equiv.apply_symm_apply] at ht
           exact ht.symm.trans ((Q.atVertex a').trans (hA ⟨a,ha⟩)) }, extendPair_at q⟩
  left_inv P := by
    apply Subtype.ext
    apply DirectedAssignment.ext_pair
    apply Equiv.ext
    intro a
    by_cases ha : a = s
    · subst a
      exact (extendPair_at _).trans P.property.symm
    · rw [show _ = extendPair _ a from rfl, extendPair_away _ ha]
      simp [restrictPair]
  right_inv Q := by
    apply DirectedAssignment.ext_pair
    apply Equiv.ext
    intro a
    let x := A.symm a
    have hx : x.val ≠ s := x.property
    change D ⟨extendPair _ x.val, _⟩ = Q.pair a
    apply D.symm.injective
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    change extendPair (A.trans (Q.pair.trans D.symm)) x.val = (D.symm (Q.pair a)).val
    rw [extendPair_away _ hx]
    change (D.symm (Q.pair (A x))).val = _
    rw [show A x = a from Equiv.apply_symm_apply _ _]

@[simp] theorem relabelPinned_pair (he : G.tail e.val = G.head s.val)
    (P : {P : G.DirectedAssignment // P.pair s = e}) (a : {a : G.Arrival // a ≠ s}) :
    (G.relabelPinnedEquiv s e H A D hA hD he P).pair (A a) =
      D ⟨P.val.pair a.val, fun hc => a.property (P.val.pair.injective (hc.trans P.property.symm))⟩ := by
  change D (restrictPair P.val P.property (A.symm (A a))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end RelabelPinned

/-- Local deletion of the specified incidence is invertible: restoring it
in the smaller graph recovers the original pairing. -/
noncomputable def advanceAssignmentEquiv (he : G.tail e.val = G.head s.val) :
    {P : G.DirectedAssignment // P.pair s = e} ≃ (G.advanceGraph s.val e.val).DirectedAssignment :=
  G.relabelPinnedEquiv s e _ (advanceArrival G s e) (advanceDeparture G s e hs)
    (fun _ => rfl) (advanceDeparture_tail G s e hs) he

@[simp] theorem advanceAssignment_next (he : G.tail e.val = G.head s.val)
    (P : {P : G.DirectedAssignment // P.pair s = e}) (a : {a : E // a ≠ s.val}) :
    ((G.advanceAssignmentEquiv s e hs he) P).next (G.advanceGraph s.val e.val) a =
      keepArrow s.val (P.val.next G a.val) := by
  by_cases h : G.head a.val = none
  · simp [DirectedAssignment.next, advanceGraph, h, keepArrow]
  · let x : G.Arrival := ⟨a.val, h⟩
    have hn : (P.val.pair x).val ≠ s.val := fun he => (P.val.pair x).property (by rw [he, hs])
    have h' : (G.advanceGraph s.val e.val).head a ≠ none := h
    simp only [DirectedAssignment.next, dite_eq_right h, dite_eq_right h']
    change _ = keepArrow s.val (some (P.val.pair x).val)
    rw [keepArrow_some hn]
    rfl

/-- The single revealed step preserves acyclicity in both directions. -/
theorem advanceAssignment_acyclic_iff (he : G.tail e.val = G.head s.val)
    (P : {P : G.DirectedAssignment // P.pair s = e}) :
    ((G.advanceAssignmentEquiv s e hs he) P).Acyclic (G.advanceGraph s.val e.val) ↔
      P.val.Acyclic G := by
  let Q := (G.advanceAssignmentEquiv s e hs he) P
  have hstep : ∀ x, Q.next (G.advanceGraph s.val e.val) x =
      keepArrow s.val (P.val.next G x.val) := G.advanceAssignment_next s e hs he P
  have noenter (a : E) : P.val.next G a ≠ some s.val := by
    unfold DirectedAssignment.next
    split
    · simp
    · intro h
      exact (P.val.pair _).property (by rw [Option.some.inj h, hs])
  constructor
  · intro hQ
    let time (a : {a : E // a ≠ s.val}) := Nat.find (hQ a)
    let rank (a : E) := if h : a = s.val then time ⟨e.val, fun h => e.property (by rw [h, hs])⟩+1
      else time ⟨a,h⟩
    refine reachesSink_of_decreasing_rank _ rank ?_
    intro a b hab
    have hb : b ≠ s.val := fun h => noenter a (by rwa [h] at hab)
    by_cases ha : a = s.val
    · subst a
      have heq : b = e.val := by
        have hs' : P.val.next G s.val = some e.val := by simp [DirectedAssignment.next, s.property, P.property]
        exact (Option.some.inj (hab.symm.trans hs'))
      subst b
      simp [rank, hb]
    · have hgood : Q.next (G.advanceGraph s.val e.val) ⟨a,ha⟩ = some ⟨b,hb⟩ := by
        rw [hstep, hab, keepArrow_some hb]
      simp only [rank, dite_eq_right ha, dite_eq_right hb]
      exact sinkHeight_lt hQ hgood
  · intro hP
    refine reachesSink_of_decreasing_rank _ (fun a => Nat.find (hP a.val)) ?_
    intro a b hab
    rw [hstep] at hab
    exact sinkHeight_lt hP (eq_of_keepArrow_eq_some hab)

/-- Pointwise prefix deletion gives a bijection between actual completions
of the specified departure and acyclic assignments in the residual graph.
Iterating this equivalence implements conditioning on several departures. -/
noncomputable def advanceAcyclicEquiv (he : G.tail e.val = G.head s.val) :
    {P : G.DirectedAssignment // P.pair s = e ∧ P.Acyclic G} ≃
      {Q : (G.advanceGraph s.val e.val).DirectedAssignment // Q.Acyclic (G.advanceGraph s.val e.val)} :=
  (show {P : G.DirectedAssignment // P.pair s = e ∧ P.Acyclic G} ≃
      {P : {P : G.DirectedAssignment // P.pair s = e} // P.val.Acyclic G} from
    ⟨fun P => ⟨⟨P.val,P.property.1⟩,P.property.2⟩,
      fun P => ⟨P.val.val,P.val.property,P.property⟩, fun _ => rfl, fun _ => rfl⟩).trans
    ((G.advanceAssignmentEquiv s e hs he).subtypeEquiv
      fun P => (G.advanceAssignment_acyclic_iff s e hs he P).symm)


include hs in
/-- The number of completions of the revealed step is exactly the number of
acyclic assignments of the residual network. -/
theorem natCard_advanceAcyclic (he : G.tail e.val = G.head s.val) :
    Nat.card {P : G.DirectedAssignment // P.pair s = e ∧ P.Acyclic G} =
      Nat.card {Q : (G.advanceGraph s.val e.val).DirectedAssignment //
        Q.Acyclic (G.advanceGraph s.val e.val)} :=
  Nat.card_congr (G.advanceAcyclicEquiv s e hs he)

/-- For any further event, restriction to the revealed prefix preserves its
number of completions when the event is expressed in residual labels. -/
theorem natCard_advanceAcyclic_event (he : G.tail e.val = G.head s.val)
    (event : {Q : (G.advanceGraph s.val e.val).DirectedAssignment //
      Q.Acyclic (G.advanceGraph s.val e.val)} → Prop) :
    Nat.card {P // event (G.advanceAcyclicEquiv s e hs he P)} = Nat.card {Q // event Q} :=
  Nat.card_congr ((G.advanceAcyclicEquiv s e hs he).subtypeEquiv fun _ => Iff.rfl)



end LorentzMirror.Retention.ArrowGraph
