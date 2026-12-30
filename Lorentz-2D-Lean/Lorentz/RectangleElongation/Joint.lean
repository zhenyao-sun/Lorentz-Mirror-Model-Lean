module

public import Lorentz.RectangleElongation.Decoder

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical Function Lorentz.Geometry Lorentz.LocalCounts Lorentz.Surgery unitInterval

/-- Continuous projected bracketing for the actual transverse path and
one stopped side arm. The strict inequalities keep both contacts away
from the clipped endpoints. -/
structure OverlapContact {whole side : Finset Vertex} (ω : Config)
    (v : CutStub whole) (a : CutStub side) where
  frame : C(Point, ℂ)
  injective : Injective frame
  within_height : ∀ d ∈ a.trace ω, ∀ t : I,
    (frame v.dart.tail.toPoint).re < (frame (d.point t)).re ∧
      (frame (AxialSeed.terminalExit ω v).toPoint).re > (frame (d.point t)).re
  within_width : ∀ d ∈ v.trace ω, ∀ t : I,
    (frame a.dart.tail.toPoint).im < (frame (d.point t)).im ∧
      (frame (AxialSeed.terminalExit ω a).toPoint).im > (frame (d.point t)).im

theorem OverlapContact.firstContact {whole side : Finset Vertex} {ω : Config}
    {v : CutStub whole} {a : CutStub side} (h : OverlapContact ω v a) :
    ∃ c, contactWith (terminalSites a ω) (indexedArrivals (v.trace ω).dropLast) = some c :=
  clipped_transverse_firstContact v a ω h.frame h.injective h.within_height h.within_width

/-- A pair of actual switches and the output data charged in the
finite-energy count. Both leftovers are full paths, and the decoder reads
their stopped restrictions in the two side rectangles. -/
structure RectangleJoin {whole left right : Finset Vertex}
    (hL : left ⊆ whole) (hR : right ⊆ whole)
    (ω : Config) (v a b : CutStub whole) (span : ℝ) where
  x : Vertex
  y : Vertex
  x_inside : x ∈ whole
  y_inside : y ∈ whole
  p : Pairing
  q : Pairing
  joined : otherEnd a (switch (switch ω x p) y q) = b
  top_long : spanTest Set.univ span (v.trace (switch (switch ω x p) y q))
  bottom_long : spanTest Set.univ span ((otherEnd v ω).trace (switch (switch ω x p) y q))
  inverse : ω ∈ rectangleDecoder hL hR v (otherEnd v ω) a (switch (switch ω x p) y q)

def RectangleJoin.output {whole left right : Finset Vertex} {hL : left ⊆ whole}
    {hR : right ⊆ whole} {ω : Config} {v a b : CutStub whole} {span : ℝ}
    (c : RectangleJoin hL hR ω v a b span) : Config :=
  switch (switch ω c.x c.p) c.y c.q

theorem OrderedSplice.sites_inside {whole : Finset Vertex} {ω : Config}
    {v a b : CutStub whole} (c : OrderedSplice ω v a b) :
    c.vFirst.head ∈ whole ∧ c.vSecond.head ∈ whole := by
  have hTail : c.vMiddle ++ c.vSecond :: c.vAfter ≠ [] := by simp
  have hx : c.vFirst ∈ (v.trace ω).dropLast := c.vTrace.symm ▸ mem_dropLast_marked hTail
  have hVpart : v.trace ω =
      (c.vBefore ++ c.vFirst :: c.vMiddle) ++ c.vSecond :: c.vAfter := by
    rw [c.vTrace]
    simp [List.append_assoc]
  have hy : c.vSecond ∈ (v.trace ω).dropLast := hVpart.symm ▸ mem_dropLast_marked c.vAfter_ne
  exact ⟨terminal_dropLast_head_inside v ω hx,terminal_dropLast_head_inside v ω hy⟩

theorem RectangleJoin.cap {whole left right : Finset Vertex}
    {hL : left ⊆ whole} {hR : right ⊆ whole} {ω : Config} {v a b : CutStub whole}
    {span : ℝ} (c : RectangleJoin hL hR ω v a b span) (U : ℕ)
    (hU : longCount whole Set.univ span ω ≤ U) :
    longCount whole Set.univ span c.output ≤ U+4 :=
  (Exposure.longCount_twoUpdates_le_add_four _ _ _ _ _ _ _ _).trans (Nat.add_le_add_right hU 4)

/-- The actual extension at one overlap. Shared side paths already yield
a full crossing. Otherwise the earliest surviving transverse contact
chooses the order of the two switches, and the original stopped side
gates give both long leftovers. -/
theorem overlapping_rectangle_extension {whole left right : Finset Vertex}
    (hL : left ⊆ whole) (hR : right ⊆ whole) (ω : Config)
    (v a b : CutStub whole) (localA : CutStub left) (localB : CutStub right)
    (sidePortsA sidePortsB transversePorts : Set Vertex)
    (ha : a.dart.tail ∈ sidePortsA) (hb : b.dart.tail ∈ sidePortsB)
    (hvTop : v.dart.tail ∈ transversePorts)
    (hvBottom : AxialSeed.terminalExit ω v ∈ transversePorts)
    (hPorts : Disjoint sidePortsA sidePortsB)
    (hPortA : Disjoint sidePortsA transversePorts)
    (hPortB : Disjoint sidePortsB transversePorts)
    (hAP : (localA.trace ω).IsPrefix (a.trace ω))
    (hBP : (localB.trace ω).IsPrefix (b.trace ω))
    (hV : terminalSites v ω ⊆ left ∩ right)
    (contactA : OverlapContact ω v localA) (contactB : OverlapContact ω v localB)
    (axis : SeedData) (hUnit : axis.1.1^2 + axis.1.2^2 = 1) (span : ℝ)
    (hTA : span ≤ |seedLong axis v.dart.tail.toPoint -
      seedLong axis (AxialSeed.terminalExit ω localA).toPoint|)
    (hTB : span ≤ |seedLong axis v.dart.tail.toPoint -
      seedLong axis (AxialSeed.terminalExit ω localB).toPoint|)
    (hBA : span ≤ |seedLong axis (otherEnd v ω).dart.tail.toPoint -
      seedLong axis (AxialSeed.terminalExit ω localA).toPoint|)
    (hBB : span ≤ |seedLong axis (otherEnd v ω).dart.tail.toPoint -
      seedLong axis (AxialSeed.terminalExit ω localB).toPoint|) :
    FullCrossing sidePortsA sidePortsB a ω ∨ Nonempty (RectangleJoin hL hR ω v a b span) := by
  rcases shared_or_disjoint sidePortsA sidePortsB ω a b ha hb hPorts with h | hAB
  · exact Or.inl h
  have hVA := (side_transverse_disjoint sidePortsA transversePorts
    ω a v ha hvTop hvBottom hPortA).symm
  have hVB := (side_transverse_disjoint sidePortsB transversePorts
    ω b v hb hvTop hvBottom hPortB).symm
  obtain ⟨x,y,hx,hxy,hOrder⟩ := clipped_ordered_contacts ω v a b localA localB
    hAP hBP hVA hVB hAB contactA.firstContact contactB.firstContact
  apply Or.inr
  rcases hOrder with ⟨hxA,hy⟩ | ⟨hxB,hy⟩
  · obtain ⟨p⟩ := clippedSplice_of_ordered_contacts ω v a b localA localB
      hAP hBP hVA hVB hAB hx hy hxA hxy
    obtain ⟨o⟩ := p.make_outputs hL hR hV
    obtain ⟨hTop,hBottom⟩ := o.long_leftovers axis hUnit hTA hBB
    obtain ⟨hx,hy⟩ := p.splice.sites_inside
    exact ⟨⟨p.splice.vFirst.head,p.splice.vSecond.head,hx,hy,p.splice.firstPairing,
      p.splice.secondPairing,o.exit_stub,hTop,hBottom,
      Finset.mem_union_left _ (o.mem_sideDecoder hL hR)⟩⟩
  · have hx' : contactWith (terminalSites localB ω ∪ terminalSites localA ω)
        (indexedArrivals (v.trace ω).dropLast) = some x := by simpa only [Finset.union_comm] using hx
    obtain ⟨p⟩ := clippedSplice_of_ordered_contacts ω v b a localB localA
      hBP hAP hVB hVA hAB.symm hx' hy hxB hxy
    obtain ⟨o⟩ := p.make_outputs hR hL (by simpa only [Finset.inter_comm] using hV)
    obtain ⟨hTop,hBottom⟩ := o.long_leftovers axis hUnit hTB hBA
    obtain ⟨hx,hy⟩ := p.splice.sites_inside
    have hRev : otherEnd a p.splice.output = b := by
      exact (congrArg (fun s ↦ otherEnd s p.splice.output) o.exit_stub).symm.trans
        (otherEnd_otherEnd b p.splice.output)
    have hInv : ω ∈ rectangleDecoder hL hR v (otherEnd v ω) a p.splice.output := by
      unfold rectangleDecoder
      rw [hRev]
      exact Finset.mem_union_right _ (o.mem_sideDecoder hR hL)
    exact ⟨⟨p.splice.vFirst.head,p.splice.vSecond.head,hx,hy,p.splice.firstPairing,
      p.splice.secondPairing,hRev,hTop,hBottom,hInv⟩⟩

end Lorentz.RectangleElongation
