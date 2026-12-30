module

public import Lorentz.SupportingCycle

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery

/-- At an interior meeting the two followed lists use the four incident
bonds, with the incoming darts identifying the selected passages. -/
structure InteriorContact (ω : Config) (arc returnPath : List Dart) where
  arcIn : Dart
  returnIn : Dart
  arcMem : arcIn ∈ arc
  arcNext : successor ω arcIn ∈ arc
  returnMem : returnIn ∈ returnPath
  returnNext : successor ω returnIn ∈ returnPath
  meeting : arcIn.head = returnIn.head

def InteriorContact.site {ω : Config} {arc returnPath : List Dart}
    (c : InteriorContact ω arc returnPath) : Vertex := c.arcIn.head

/-- Two returns that are each disjoint in bonds from the fixed arc and
from each other must give distinct supporting switch sites. -/
theorem InteriorContact.site_ne {ω : Config} {arc left right : List Dart}
    (l : InteriorContact ω arc left) (r : InteriorContact ω arc right)
    (hal : Disjoint (TraceSegment.support arc) (TraceSegment.support left))
    (har : Disjoint (TraceSegment.support arc) (TraceSegment.support right))
    (hlr : Disjoint (TraceSegment.support left) (TraceSegment.support right)) :
    l.site ≠ r.site := by
  intro he
  have hhead : r.returnIn.head = l.arcIn.head := r.meeting.symm.trans he.symm
  obtain ⟨hne, hsep⟩ := contact_port_hypotheses_of_disjoint ω arc left l.arcIn l.returnIn
    l.arcMem l.arcNext l.returnMem l.meeting hal
  have hbond {trace : List Dart} {d : Dart} (hd : d ∈ trace) :
      d.bond ∈ TraceSegment.support trace := List.mem_toFinset.mpr (List.mem_map_of_mem hd)
  have hr := hbond r.returnMem
  rcases contact_consumes_bonds ω l.arcIn l.returnIn r.returnIn l.meeting hhead hne hsep
    with h | h | h | h
  · exact Finset.disjoint_left.mp har (by rw [h]; exact hbond l.arcMem) hr
  · exact Finset.disjoint_left.mp hlr (by rw [h]; exact hbond l.returnMem) hr
  · exact Finset.disjoint_left.mp har (by rw [h]; exact hbond l.arcNext) hr
  · exact Finset.disjoint_left.mp hlr (by rw [h]; exact hbond l.returnNext) hr

/-- A finite bond-disjoint return family provides at least its cardinality
in distinct sites outside the avoid set. -/
theorem card_le_available_support_switches {I : Type*} (indices : Finset I)
    (ω : Config) (arc : List Dart) (returnPath : I → List Dart)
    (contacts : ∀ i, InteriorContact ω arc (returnPath i))
    (available avoid : Finset Vertex)
    (havoid : ∀ i ∈ indices, Disjoint (TraceSegment.support arc)
      (TraceSegment.support (returnPath i)))
    (hpair : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j →
      Disjoint (TraceSegment.support (returnPath i)) (TraceSegment.support (returnPath j)))
    (havailable : ∀ i ∈ indices, (contacts i).site ∈ available ∧ (contacts i).site ∉ avoid) :
    indices.card ≤ (SDiff.sdiff available avoid).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun i ↦ (contacts i).site)
  · intro i hi
    exact Finset.mem_sdiff.mpr (havailable i hi)
  · intro i hi j hj he
    by_contra hne
    exact ((contacts i).site_ne (contacts j) (havoid i hi) (havoid j hj) (hpair i hi j hj hne)) he

end Lorentz.Geometry
