module

public import Lorentz.Transport.ContactIncidences

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Network Network.ExposedWire
open scoped Classical

variable {inside active : Finset Vertex}

/-- A physical ordinary wire is in the common exterior if neither
orientation hits the temporarily cut contact. -/
abbrev ContactCommonWire (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hopen : ContactOpenSpokes (active := active) ω x hx) :=
  {e : Wires inside active ω //
    ∀ d, endEquiv ω (e,false) ≠ contactOuterPort ω x hx hopen d}

noncomputable instance (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hopen : ContactOpenSpokes (active := active) ω x hx) :
    Fintype (ContactCommonWire ω x hx hopen) := Fintype.ofFinite _

theorem endEquiv_false (ω : Config) (e : Wires inside active ω) :
    endEquiv ω (e,false) = (endIndex inside active).symm e.val := rfl

theorem endEquiv_true (ω : Config) (e : Wires inside active ω) :
    endEquiv ω (e,true) = (endEquiv ω (e,false)).other ω := by
  exact endEquiv_reverse ω (e,false)

/-- Unaffected ordinary wire names retain their original endpoint indices
when the contact is re-paired. The actual opposite end stays unchanged. -/
noncomputable def contactCommonWireOutput (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx) (p : Pairing) :
    ContactCommonWire ω x hx hopen ↪ Wires inside active (switch ω x p) where
  toFun e := ⟨e.val.val,by
    have hz := contact_other_eq_of_not_outerPort ω x hx hnot hopen p _ e.property
    rw [endEquiv_false] at hz
    change e.val.val < endIndex inside active (((endIndex inside active).symm e.val.val).other (switch ω x p))
    rw [hz]
    exact e.val.property⟩
  inj' := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun e : Wires inside active (switch ω x p) ↦ e.val) hab

theorem contactCommonWireOutput_end (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx)
    (p : Pairing) (e : ContactCommonWire ω x hx hopen) (side : Bool) :
    endEquiv (switch ω x p) (contactCommonWireOutput ω x hx hnot hopen p e,side) =
      endEquiv ω (e.val,side) := by
  cases side
  · rfl
  · rw [endEquiv_true,endEquiv_true]
    exact contact_other_eq_of_not_outerPort ω x hx hnot hopen p _ e.property

/-- Conversely any output wire whose initial end is not a contact port is
in the common exterior, with the same orientation and same name. -/
theorem contactCommonWireOutput_surj_away (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx)
    (p : Pairing) (e : Wires inside active (switch ω x p))
    (he : ∀ d, endEquiv (switch ω x p) (e,false) ≠ contactOuterPort ω x hx hopen d) :
    ∃ a, contactCommonWireOutput ω x hx hnot hopen p a = e := by
  have hz := contact_other_eq_of_not_outerPort ω x hx hnot hopen p _ he
  rw [endEquiv_false] at hz
  let a : Wires inside active ω := ⟨e.val,by
    change e.val < endIndex inside active (((endIndex inside active).symm e.val).other ω)
    rw [← hz]
    exact e.property⟩
  refine ⟨⟨a,?_⟩,Subtype.ext rfl⟩
  exact he

/-- The orientation with its departing end at the given named outer port.
The edge name alone identifies the undirected physical wire. -/
noncomputable def contactOutputPort (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (p : Pairing) (d : Direction) :
    Incidence (Wires inside active (switch ω x p)) :=
  (endEquiv (switch ω x p)).symm (contactOuterPort ω x hx hopen d)

@[simp] theorem contactOutputPort_end (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (p : Pairing) (d : Direction) :
      endEquiv (switch ω x p) (contactOutputPort ω x hx hopen p d) = contactOuterPort ω x hx hopen d :=
  Equiv.apply_symm_apply _ _

theorem contactOutputPort_reverse (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx) (p : Pairing) (d : Direction) :
    Exterior.reverseDart (contactOutputPort ω x hx hopen p d) =
      contactOutputPort ω x hx hopen p (p.mate d) := by
  apply (endEquiv (switch ω x p)).injective
  rw [endEquiv_reverse, contactOutputPort_end, contactOutputPort_end,
    contact_outerPort_other_switch ω x hx hnot hopen]

theorem contactOutputPort_sameWire_iff (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx)
    (p : Pairing) (d e : Direction) :
    (contactOutputPort ω x hx hopen p d).1 = (contactOutputPort ω x hx hopen p e).1 ↔
      d = e ∨ d = p.mate e := by
  rw [same_wireId_iff, contactOutputPort_end, contactOutputPort_end, WireEnd.wireId_eq_iff,
    contact_outerPort_other_switch ω x hx hnot hopen]
  exact or_congr (contactOuterPort ω x hx hopen).injective.eq_iff
    (contactOuterPort ω x hx hopen).injective.eq_iff

/-- The two oriented port representatives name the complete affected
wire list. Coincident outer vertices do not collapse the list. -/
noncomputable def contactAffectedWires (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (p : Pairing) :
    Finset (Wires inside active (switch ω x p)) :=
  Finset.univ.image fun d ↦ (contactOutputPort ω x hx hopen p d).1

theorem contactAffectedWires_eq_pair (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx)
    (p : Pairing) (d e : Direction) (hne : d ≠ e) (hsep : p.mate d ≠ e) :
    contactAffectedWires ω x hx hopen p =
      {(contactOutputPort ω x hx hopen p d).1, (contactOutputPort ω x hx hopen p e).1} := by
  ext a
  constructor
  · intro ha
    unfold contactAffectedWires at ha
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ha
    rcases contact_consumes_ports p d e hne hsep k with rfl | rfl | rfl | rfl
    · simp
    · simp
    · rw [(contactOutputPort_sameWire_iff ω x hx hnot hopen p (p.mate d) d).mpr (Or.inr rfl)]
      simp
    · rw [(contactOutputPort_sameWire_iff ω x hx hnot hopen p (p.mate e) e).mpr (Or.inr rfl)]
      simp
  · intro ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩
    · rw [Finset.mem_singleton] at ha
      subst a
      exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩

theorem contactAffectedWires_card (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx)
    (p : Pairing) (d e : Direction) (hne : d ≠ e) (hsep : p.mate d ≠ e) :
    (contactAffectedWires ω x hx hopen p).card = 2 := by
  rw [contactAffectedWires_eq_pair ω x hx hnot hopen p d e hne hsep]
  apply Finset.card_pair
  intro he
  rcases (contactOutputPort_sameWire_iff ω x hx hnot hopen p d e).mp he with h | h
  · exact hne h
  · exact hsep (by simpa using congrArg p.mate h)

/-- Membership in the affected wire list is equivalent to the canonical
starting incidence being one of the four outer ports. -/
theorem mem_contactAffectedWires_iff (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx)
    (p : Pairing) (e : Wires inside active (switch ω x p)) :
    e ∈ contactAffectedWires ω x hx hopen p ↔
      ∃ d, endEquiv (switch ω x p) (e,false) = contactOuterPort ω x hx hopen d := by
  constructor
  · intro he
    unfold contactAffectedWires at he
    obtain ⟨d,_,hd⟩ := Finset.mem_image.mp he
    have hw := (same_wireId_iff (switch ω x p) (e,false) (contactOutputPort ω x hx hopen p d)).mp hd.symm
    rw [contactOutputPort_end, WireEnd.wireId_eq_iff, contact_outerPort_other_switch ω x hx hnot hopen] at hw
    exact hw.elim (fun h ↦ ⟨d,h⟩) (fun h ↦ ⟨p.mate d,h⟩)
  · rintro ⟨d,hd⟩
    have hw := (same_wireId_iff (switch ω x p) (e,false) (contactOutputPort ω x hx hopen p d)).mpr
      (by rw [contactOutputPort_end,hd])
    exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _,hw.symm⟩

/-- This partitions the actual physical ordinary graph, once, into the
unchanged edge names and the two edges named by the active arc's ports. -/
theorem contactCommonWireOutput_range (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx) (p : Pairing) :
    Finset.univ.map (contactCommonWireOutput ω x hx hnot hopen p) =
      Finset.univ \ contactAffectedWires ω x hx hopen p := by
  ext e
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_sdiff,
    mem_contactAffectedWires_iff ω x hx hnot hopen]
  constructor
  · rintro ⟨a,rfl⟩ ⟨d,hd⟩
    exact a.property d ((contactCommonWireOutput_end ω x hx hnot hopen p a false).symm.trans hd)
  · intro he
    exact contactCommonWireOutput_surj_away ω x hx hnot hopen p e
      (fun d hd ↦ he ⟨d,hd⟩)

end Lorentz.Transport
