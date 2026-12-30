module

public import Lorentz.Transport.ContactTraceArc

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Network Network.ExposedWire Network.PhysicalEnergy
open scoped Classical

variable {inside active : Finset Vertex}

/-- The exact collection of active vertices of a physical insertion. -/
noncomputable def contactArcHeads (inside active : Finset Vertex) (L : List Dart) :
    Finset (Active inside active) :=
  Finset.univ.filter fun w ↦ ∃ f ∈ L, f.head = w.val

theorem contactArcHeads_mem_iff (L : List Dart) (w : Active inside active) :
    w ∈ contactArcHeads inside active L ↔ ∃ f ∈ L, f.head = w.val := by
  simp [contactArcHeads]

private theorem contactTrace_follows_switch (ω : Config) (x : Vertex) (p : Pairing) (L : List Dart)
    (hf : TraceSegment.follows ω L)
    (hx : ∀ i : Fin L.length, i.val < L.length - 1 → (L.get i).head ≠ x) :
    TraceSegment.follows (switch ω x p) L := by
  apply follows_switch_of_avoids ω x p L hf
  intro f hf
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hf
  have hcut : i < L.length - 1 := by simpa using hi
  have hL : i < L.length := by omega
  rw [List.getElem_dropLast] at he
  exact he ▸ hx ⟨i,hL⟩ hcut

/-- The response walk used by the fold bound has a fixed starting
incidence. Closure of a contact is tested at the arriving active head. -/
def ContactArcFoldWitness (geo : Geometry) (axis : Bool) (ω : Config) (hweak : 0 < geo.weak)
    (arc : PhysicalResponseArc (inside := inside) (active := active) ω (completionColors ω))
    (Y : ℝ) : Prop :=
  ∀ incoming ∈ ({arc.left,arc.right} :
      Finset (Incidence (Wires inside active ω))),
    ∃ j ≤ arc.length, Y ≤ 32 * (1 + responseResistance geo axis ω hweak
      ((exterior ω).arrive incoming) (responseArrival ω incoming (completionColors ω) j))

/-- A completed output registers the two named starts and counts the
active heads of the inserted physical list. -/
structure RegisteredContactTraceArc (geo : Geometry) (axis : Bool) (ω : Config) (hweak : 0 < geo.weak)
    (arc : PhysicalResponseArc (inside := inside) (active := active) ω (completionColors ω))
    (left right : Incidence (Wires inside active ω)) (L : List Dart) (Y : ℝ) : Prop where
  left_eq : arc.left = left
  right_eq : arc.right = right
  length_eq : arc.length + 1 =
    (Finset.univ.filter fun i : Fin L.length ↦ (L.get i).head ∈ active).card
  fold_witness : ContactArcFoldWitness geo axis ω hweak arc Y

/-- For an actual contained simple active passage, the two physical
insertions supply both deterministic charges and the required stopped
fold witnesses. The input is the followed physical list from the
contact back to itself and its first and last active visits. -/
theorem contactArc_charge_on_followed_circuit (geo : Geometry) (axis : Bool) (ω : Config)
    (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active) (hweak : 0 < geo.weak)
    (hopen : ContactOpenSpokes (active := active) ω x hx)
    (a c : Direction) (hne : a ≠ c) (hsep : (ω x).mate a ≠ c) (L : List Dart)
    (hfirst : L.head? = some ⟨x,a⟩)
    (hlast : L.getLast? = some (Dart.mk x ((ω x).mate a)).reverse)
    (hfollow : TraceSegment.follows ω L) (hinside : ∀ f ∈ L, f.head ∈ inside)
    (hcontact : ∀ i : Fin L.length, i.val < L.length - 1 → (L.get i).head ≠ x)
    (hunique : (circuitActiveHeads active L).Nodup)
    (lo hi : Fin L.length) (hlo : (L.get lo).head ∈ active) (hhi : (L.get hi).head ∈ active)
    (hbefore : ∀ i : Fin L.length, i < lo → (L.get i).head ∉ active)
    (hafter : ∀ i : Fin L.length, hi < i → (L.get i).head ∉ active) :
    let η (q : Fin 3) := switch ω x (contactPairingAt (ω x) a c q)
    let P := contactArcHeads inside active L
    let Y := contactFoldLoad geo axis ω x hx hnot hweak hopen a c hne hsep P
    let l : Active inside active :=
      ⟨(L.get lo).head,Finset.mem_inter.mpr ⟨hinside _ (List.get_mem _ _),hlo⟩⟩
    let r : Active inside active :=
      ⟨(L.get hi).head,Finset.mem_inter.mpr ⟨hinside _ (List.get_mem _ _),hhi⟩⟩
    ∃ (arc₁ : PhysicalResponseArc (η 1) (completionColors (η 1)))
      (arc₂ : PhysicalResponseArc (η 2) (completionColors (η 2))),
      RegisteredContactTraceArc geo axis (η 1) hweak arc₁ (contactIncoming ω x hx hopen a c 1 a)
        (contactIncoming ω x hx hopen a c 1 ((ω x).mate a)) L Y ∧
      RegisteredContactTraceArc geo axis (η 2) hweak arc₂ (contactIncoming ω x hx hopen a c 2 a)
        (contactIncoming ω x hx hopen a c 2 ((ω x).mate a)) L Y ∧
      0 ≤ Y ∧ (∑ k ∈ P, activeStar ω (minimizer geo axis ω) k) ≤ 2656152 *
        (contactArcStarGap geo axis (η 1) P l r + contactArcStarGap geo axis (η 2) P l r +
          physicalArcResponse geo axis (η 1) hweak arc₁ Y +
          physicalArcResponse geo axis (η 2) hweak arc₂ Y) := by
  intro η P Y l r
  have hl : l ∈ P := (contactArcHeads_mem_iff L l).mpr ⟨_,List.get_mem _ _,rfl⟩
  have hr : r ∈ P := (contactArcHeads_mem_iff L r).mpr ⟨_,List.get_mem _ _,rfl⟩
  have harc (q : Fin 3) := physicalResponseArc_exists_of_contact_trace ω x hx hnot hopen
    a c a ((ω x).mate a) q L hfirst hlast
    (contactTrace_follows_switch ω x (contactPairingAt (ω x) a c q) L hfollow hcontact)
    hinside hcontact hunique lo hi hlo hhi hbefore hafter
  have hregister (q : Fin 3) :
      ∃ arc : PhysicalResponseArc (η q) (completionColors (η q)),
        arc.left = contactIncoming ω x hx hopen a c q a ∧
        arc.right = contactIncoming ω x hx hopen a c q ((ω x).mate a) ∧
        arc.length + 1 = (Finset.univ.filter fun i : Fin L.length ↦ (L.get i).head ∈ active).card ∧
        ContactArcFoldWitness geo axis (η q) hweak arc Y ∧
        endVertex (contactOuterPort ω x hx hopen a) = .inl l ∧
        endVertex (contactOuterPort ω x hx hopen ((ω x).mate a)) = .inl r := by
    obtain ⟨arc,hL,hR,hLen,ha,hb,hcover⟩ := harc q
    have ha' := ha l rfl
    have hb' := hb r rfl
    refine ⟨arc,hL,hR,hLen,?_,ha',hb'⟩
    intro incoming hinc
    rcases Finset.mem_insert.mp hinc with rfl | he
    · have harrive : (exterior (η q)).arrive arc.left = .inl l := by
        rw [hL]
        exact (contactIncoming_locations ω x hx hnot hopen a c q a).1.trans ha'
      exact contactFoldLoad_physical_witness geo axis ω x hx hnot hweak hopen a c hne hsep
        q P l hl (Or.inl ha'.symm) arc.left (completionColors (η q)) arc.length harrive (fun w hw ↦ by
          rw [hL]
          exact (hcover w ((contactArcHeads_mem_iff L w).mp hw)).1)
    · obtain rfl := Finset.mem_singleton.mp he
      have harrive : (exterior (η q)).arrive arc.right = .inl r := by
        rw [hR]
        exact (contactIncoming_locations ω x hx hnot hopen a c q ((ω x).mate a)).1.trans hb'
      exact contactFoldLoad_physical_witness geo axis ω x hx hnot hweak hopen a c hne hsep
        q P r hr (Or.inr hb'.symm) arc.right (completionColors (η q)) arc.length harrive (fun w hw ↦ by
          rw [hR]
          exact (hcover w ((contactArcHeads_mem_iff L w).mp hw)).2)
  obtain ⟨arc₁,hL₁,hR₁,hn₁,hfold₁,ha,hb⟩ := hregister 1
  obtain ⟨arc₂,hL₂,hR₂,hn₂,hfold₂,_,_⟩ := hregister 2
  refine ⟨arc₁,arc₂,⟨hL₁,hR₁,hn₁,hfold₁⟩,⟨hL₂,hR₂,hn₂,hfold₂⟩,?_,
    contactArc_two_physical_outputs geo axis ω x hx hnot hweak hopen a c
    hne hsep P l r hl hr ha hb _ _ arc₁ arc₂ hL₁ hR₁ hL₂ hR₂⟩
  exact incidenceEnergy_nonneg _ _ _

end Lorentz.Transport
