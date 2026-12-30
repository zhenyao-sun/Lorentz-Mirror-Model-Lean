module

public import Lorentz.RectangleElongation.Contacts
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Function Classical Lorentz.Geometry Lorentz.LocalCounts Lorentz.Surgery

/-- View a local inlet in the full rectangle when the two cuts share its
exterior side. Its local outward dart is kept as a stopping dart. -/
def liftInlet {inside whole : Finset Vertex} (hsub : inside ⊆ whole)
    (a : CutStub inside) (outside : a.dart.tail ∉ whole) : CutStub whole :=
  ⟨a.dart,hsub a.head_inside,outside⟩

theorem liftInlet_trace_prefix {inside whole : Finset Vertex} (hsub : inside ⊆ whole)
    (a : CutStub inside) (outside : a.dart.tail ∉ whole) (ω : Config) :
    (a.trace ω).IsPrefix ((liftInlet hsub a outside).trace ω) := by
  apply isPrefix_cutTrace (liftInlet hsub a outside) ω (a.trace ω) (terminal_head?_eq a ω) (a.trace_follows ω)
  intro i hi
  apply hsub
  rw [a.trace_getElem]
  exact a.head_before_exitIndex ω (by simpa using hi)

theorem prefix_terminalSites {inside whole : Finset Vertex} (a : CutStub inside)
    (b : CutStub whole) (ω : Config) (hp : (a.trace ω).IsPrefix (b.trace ω)) :
    terminalSites a ω ⊆ terminalSites b ω := by
  obtain ⟨suffix,hsuffix⟩ := hp
  unfold terminalSites
  cases suffix with
  | nil =>
    rw [List.append_nil] at hsuffix
    rw [hsuffix]
  | cons d tail =>
    rw [← hsuffix, List.dropLast_append_cons]
    intro v hv
    obtain ⟨e,he,he'⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨e,List.mem_append_left _ (List.mem_of_mem_dropLast he),he'⟩)

/-- The checked short-cut witness also gives the interior contact list
as an initial segment of the full one. -/
theorem liftInlet_dropLast_prefix {inside whole : Finset Vertex} (hsub : inside ⊆ whole)
    (a : CutStub inside) (outside : a.dart.tail ∉ whole) (ω : Config) :
    (a.trace ω).dropLast <+: ((liftInlet hsub a outside).trace ω).dropLast := by
  obtain ⟨suffix,hs⟩ := liftInlet_trace_prefix hsub a outside ω
  cases suffix with
  | nil =>
    rw [List.append_nil] at hs
    rw [hs]
  | cons d tail =>
    rw [← hs, List.dropLast_append_cons]
    exact (List.dropLast_prefix _).trans (List.prefix_append _ _)

theorem otherEnd_tail {whole : Finset Vertex} (a : CutStub whole) (ω : Config) :
    (otherEnd a ω).dart.tail = AxialSeed.terminalExit ω a := rfl

theorem otherEnd_exit {whole : Finset Vertex} (a : CutStub whole) (ω : Config) :
    AxialSeed.terminalExit ω (otherEnd a ω) = a.dart.tail := by
  rw [← otherEnd_tail, otherEnd_otherEnd]

/-- A full passage connecting the original outer inlets, in the fixed
left-to-right orientation. -/
def FullCrossing {whole : Finset Vertex} (left right : Set Vertex)
    (a : CutStub whole) (ω : Config) : Prop :=
  a.dart.tail ∈ left ∧ AxialSeed.terminalExit ω a ∈ right

/-- Two side choices that belong to the same physical path give an
already present crossing of the full rectangle. -/
theorem shared_or_disjoint {whole : Finset Vertex} (left right : Set Vertex)
    (ω : Config) (a b : CutStub whole) (ha : a.dart.tail ∈ left) (hb : b.dart.tail ∈ right)
    (hPorts : Disjoint left right) :
    FullCrossing left right a ω ∨
      Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω)) := by
  by_cases hr : a = reverseStub b ω
  · have h : a = otherEnd b ω := hr
    refine Or.inl ⟨ha,?_⟩
    simpa only [h, otherEnd_exit] using hb
  · refine Or.inr (terminalSupports_disjoint ω a b ?_ hr)
    intro he
    exact Set.disjoint_left.mp hPorts ha (he.symm ▸ hb)

theorem side_transverse_disjoint {whole : Finset Vertex} (sidePorts transversePorts : Set Vertex)
    (ω : Config) (side transverse : CutStub whole) (ha : side.dart.tail ∈ sidePorts)
    (hStart : transverse.dart.tail ∈ transversePorts)
    (hEnd : AxialSeed.terminalExit ω transverse ∈ transversePorts)
    (hPorts : Disjoint sidePorts transversePorts) :
    Disjoint (TraceSegment.support (side.trace ω)) (TraceSegment.support (transverse.trace ω)) := by
  apply terminalSupports_disjoint ω side transverse
  · intro h
    exact Set.disjoint_left.mp hPorts ha (h.symm ▸ hStart)
  · intro h
    have h' : side = otherEnd transverse ω := h
    exact Set.disjoint_left.mp hPorts ha (by simpa only [h',otherEnd_tail] using hEnd)

private theorem three_passages_impossible (p : Pairing) (a b c : Direction)
    (hab : a ≠ b) (hab' : p.mate a ≠ b) (hac : a ≠ c) (hac' : p.mate a ≠ c)
    (hbc : b ≠ c) (hbc' : p.mate b ≠ c) : False := by
  cases p <;> cases a <;> cases b <;> cases c <;> simp_all [Pairing.mate, Direction.opposite]

/-- At an interior arrival of the transverse path, at most one of the
two stopped side paths can use that site. This follows from the four
physical ports and pairwise disjoint bond supports. -/
theorem exclusive_contacts {whole : Finset Vertex} (ω : Config) (v a b : CutStub whole)
    (hVA : Disjoint (TraceSegment.support (v.trace ω)) (TraceSegment.support (a.trace ω)))
    (hVB : Disjoint (TraceSegment.support (v.trace ω)) (TraceSegment.support (b.trace ω)))
    (hAB : Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω)))
    (d : Dart) (hd : d ∈ (v.trace ω).dropLast)
    (ha : d.head ∈ terminalSites a ω) (hb : d.head ∈ terminalSites b ω) : False := by
  obtain ⟨x,hx,hxd⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  obtain ⟨y,hy,hyd⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  obtain ⟨p,q,hv⟩ := terminal_trace_split_at v ω d hd
  obtain ⟨r,s,hl⟩ := terminal_trace_split_at a ω x hx
  have hd' : d ∈ v.trace ω := List.mem_of_mem_dropLast hd
  have hdnext : successor ω d ∈ v.trace ω := by rw [hv]; simp
  have hx' : x ∈ a.trace ω := List.mem_of_mem_dropLast hx
  have hxnext : successor ω x ∈ a.trace ω := by rw [hl]; simp
  have hy' : y ∈ b.trace ω := List.mem_of_mem_dropLast hy
  obtain ⟨h₁,h₂⟩ := contact_port_hypotheses_of_disjoint ω _ _ d x hd' hdnext
    hx' hxd.symm hVA
  obtain ⟨h₃,h₄⟩ := contact_port_hypotheses_of_disjoint ω _ _ d y hd' hdnext
    hy' hyd.symm hVB
  obtain ⟨h₅,h₆⟩ := contact_port_hypotheses_of_disjoint ω _ _ x y hx' hxnext
    hy' (hxd.trans hyd.symm) hAB
  exact three_passages_impossible (ω d.head) _ _ _ h₁ h₂ h₃ h₄ h₅ (hxd ▸ h₆)

/-- Two actual clipped arms yield ordered, distinct surviving contact
occurrences whenever the full crossing is absent. -/
theorem clipped_ordered_contacts {whole left right : Finset Vertex} (ω : Config)
    (v va vb : CutStub whole) (a : CutStub left) (b : CutStub right)
    (hAP : (a.trace ω).IsPrefix (va.trace ω))
    (hBP : (b.trace ω).IsPrefix (vb.trace ω))
    (hVA : Disjoint (TraceSegment.support (v.trace ω)) (TraceSegment.support (va.trace ω)))
    (hVB : Disjoint (TraceSegment.support (v.trace ω)) (TraceSegment.support (vb.trace ω)))
    (hAB : Disjoint (TraceSegment.support (va.trace ω)) (TraceSegment.support (vb.trace ω)))
    (ha : ∃ x, contactWith (terminalSites a ω) (indexedArrivals (v.trace ω).dropLast) = some x)
    (hb : ∃ x, contactWith (terminalSites b ω) (indexedArrivals (v.trace ω).dropLast) = some x) :
    ∃ x y, contactWith (terminalSites a ω ∪ terminalSites b ω)
      (indexedArrivals (v.trace ω).dropLast) = some x ∧ x.time < y.time ∧
      ((x.site ∈ terminalSites a ω ∧ contactWith (terminalSites b ω)
        (indexedArrivals (v.trace ω).dropLast) = some y) ∨
        (x.site ∈ terminalSites b ω ∧ contactWith (terminalSites a ω)
          (indexedArrivals (v.trace ω).dropLast) = some y)) := by
  apply ordered_contacts _ _ _ ha hb
  intro c hc hl hr
  exact exclusive_contacts ω v va vb hVA hVB hAB c.dart (arrivals_mem_dart hc)
    (prefix_terminalSites a va ω hAP hl) (prefix_terminalSites b vb ω hBP hr)

end Lorentz.RectangleElongation
