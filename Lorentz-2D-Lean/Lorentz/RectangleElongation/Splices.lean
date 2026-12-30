module

public import Lorentz.RectangleElongation.PortSplice
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical Function Lorentz.Geometry Lorentz.LocalCounts Lorentz.Surgery

/-- Two actual sites along the transverse terminal. The second side is
oriented towards its exterior inlet so both side inlets are joined. -/
structure OrderedSplice {inside : Finset Vertex} (ω : Config)
    (vertical firstSide secondSideRev : CutStub inside) where
  vBefore : List Dart
  vFirst : Dart
  vMiddle : List Dart
  vSecond : Dart
  vAfter : List Dart
  aBefore : List Dart
  aAt : Dart
  aAfter : List Dart
  bBefore : List Dart
  bAt : Dart
  bAfter : List Dart
  vTrace : vertical.trace ω = vBefore ++ vFirst :: (vMiddle ++ vSecond :: vAfter)
  aTrace : firstSide.trace ω = aBefore ++ aAt :: aAfter
  bTrace : secondSideRev.trace ω = bBefore ++ bAt :: bAfter
  vAfter_ne : vAfter ≠ []
  aAfter_ne : aAfter ≠ []
  bAfter_ne : bAfter ≠ []
  firstSites : vFirst.head = aAt.head
  secondSites : vSecond.head = bAt.head
  sites_ne : vFirst.head ≠ vSecond.head
  vertical_first : Disjoint (TraceSegment.support (vertical.trace ω))
    (TraceSegment.support (firstSide.trace ω))
  vertical_second : Disjoint (TraceSegment.support (vertical.trace ω))
    (TraceSegment.support (secondSideRev.trace ω))
  first_second : Disjoint (TraceSegment.support (firstSide.trace ω))
    (TraceSegment.support (secondSideRev.trace ω))

def OrderedSplice.firstPairing {inside : Finset Vertex} {ω : Config}
    {v a b : CutStub inside} (c : OrderedSplice ω v a b) : Pairing :=
  crossPairing (ω c.vFirst.head) c.vFirst.direction.opposite c.aAt.direction.opposite

def OrderedSplice.secondPairing {inside : Finset Vertex} {ω : Config}
    {v a b : CutStub inside} (c : OrderedSplice ω v a b) : Pairing :=
  crossPairing (ω c.vSecond.head) c.vSecond.direction.opposite c.bAt.direction.opposite

def OrderedSplice.output {inside : Finset Vertex} {ω : Config}
    {v a b : CutStub inside} (c : OrderedSplice ω v a b) : Config :=
  switch (switch ω c.vFirst.head c.firstPairing) c.vSecond.head c.secondPairing

/-- The output paths and the once-restored transverse path have prescribed
original darts. The two changes are at distinct actual sites. -/
theorem OrderedSplice.traces {inside : Finset Vertex} {ω : Config}
    {v a b : CutStub inside} (c : OrderedSplice ω v a b) :
    c.firstPairing ≠ ω c.vFirst.head ∧ c.secondPairing ≠ ω c.vSecond.head ∧
    v.trace c.output = c.vBefore ++ c.vFirst :: c.aAfter ∧
    a.trace c.output = c.aBefore ++ c.aAt :: (c.vMiddle ++ c.vSecond :: c.bAfter) ∧
    b.trace c.output = c.bBefore ++ c.bAt :: c.vAfter ∧
    v.trace (switch c.output c.vFirst.head (ω c.vFirst.head)) =
      c.vBefore ++ c.vFirst :: (c.vMiddle ++ c.vSecond :: c.bAfter) ∧
    b.trace (switch c.output c.vFirst.head (ω c.vFirst.head)) = b.trace c.output := by
  let x := c.vFirst.head
  let y := c.vSecond.head
  let p := c.firstPairing
  let q := c.secondPairing
  let mid := switch ω x p
  let out := switch mid y q
  have hVcut : c.vMiddle ++ c.vSecond :: c.vAfter ≠ [] := by simp
  obtain ⟨hp,hVm,hAm⟩ := marked_swap ω v a c.vBefore _ c.aBefore c.aAfter _ _
    c.vTrace c.aTrace hVcut c.aAfter_ne c.firstSites c.vertical_first
  change p ≠ ω x at hp
  change v.trace mid = c.vBefore ++ c.vFirst :: c.aAfter at hVm
  change a.trace mid = c.aBefore ++ c.aAt :: (c.vMiddle ++ c.vSecond :: c.vAfter) at hAm
  have hApart : a.trace mid =
      (c.aBefore ++ c.aAt :: c.vMiddle) ++ c.vSecond :: c.vAfter := by
    rw [hAm]
    simp [List.append_assoc]
  have hVpart : v.trace ω =
      (c.vBefore ++ c.vFirst :: c.vMiddle) ++ c.vSecond :: c.vAfter := by
    rw [c.vTrace]
    simp [List.append_assoc]
  have hVmem : c.vFirst ∈ (v.trace ω).dropLast := c.vTrace.symm ▸ mem_dropLast_marked hVcut
  have hAmem : c.aAt ∈ (a.trace ω).dropLast := c.aTrace.symm ▸ mem_dropLast_marked c.aAfter_ne
  have hBm : b.trace mid = b.trace ω :=
    marked_swap_preserves ω v a b _ _ hVmem hAmem c.firstSites c.vertical_first
      c.vertical_second.symm c.first_second.symm p
  have hVsub : TraceSegment.support (v.trace mid) ⊆
      TraceSegment.support (v.trace ω) ∪ TraceSegment.support (a.trace ω) := by
    apply trace_support_union
    intro d hd
    rw [hVm] at hd
    rw [c.vTrace,c.aTrace]
    simp only [List.mem_append,List.mem_cons] at hd ⊢
    tauto
  have hAsub : TraceSegment.support (a.trace mid) ⊆
      TraceSegment.support (v.trace ω) ∪ TraceSegment.support (a.trace ω) := by
    apply trace_support_union
    intro d hd
    rw [hAm] at hd
    rw [c.vTrace,c.aTrace]
    simp only [List.mem_append,List.mem_cons] at hd ⊢
    tauto
  have hABm : Disjoint (TraceSegment.support (a.trace mid)) (TraceSegment.support (b.trace mid)) := by
    rw [hBm]
    exact (Finset.disjoint_union_left.mpr ⟨c.vertical_second,c.first_second⟩).mono_left hAsub
  have hVBm : Disjoint (TraceSegment.support (v.trace mid)) (TraceSegment.support (b.trace mid)) := by
    rw [hBm]
    exact (Finset.disjoint_union_left.mpr ⟨c.vertical_second,c.first_second⟩).mono_left hVsub
  have hVAm : Disjoint (TraceSegment.support (v.trace mid)) (TraceSegment.support (a.trace mid)) := by
    apply terminalSupports_disjoint mid v a
    · intro he
      have h : v.dart.bond ∈ TraceSegment.support (v.trace ω) :=
        List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_of_head? (terminal_head?_eq v ω)))
      exact Finset.disjoint_left.mp c.vertical_first h (he ▸ h)
    · intro he
      have hExit : (a.trace mid).getLast? = (v.trace ω).getLast? :=
        terminalParts_last a v c.vAfter_ne hApart hVpart
      have hrev : reverseStub a mid = otherEnd v ω := by
        apply stub_eq_of_dart_eq
        have hd := Option.some.inj ((AxialSeed.terminal_last a mid).symm.trans
          (hExit.trans (AxialSeed.terminal_last v ω)))
        exact congrArg Dart.reverse hd
      exact otherEnd_ne v ω (he.trans hrev).symm
  have hBApart : b.trace mid = c.bBefore ++ c.bAt :: c.bAfter := hBm.trans c.bTrace
  have hyold : mid y = ω y := switch_eq_of_ne _ _ _ _ c.sites_ne.symm
  have hQ : crossPairing (mid c.vSecond.head) c.vSecond.direction.opposite c.bAt.direction.opposite =
      q := by
    change crossPairing (mid y) _ _ = _
    rw [hyold]
    rfl
  obtain ⟨hq,hAo,hBo⟩ := marked_swap mid a b _ _ _ _ _ _ hApart hBApart
    c.vAfter_ne c.bAfter_ne c.secondSites hABm
  rw [hQ] at hq hAo hBo
  have hAread : c.vSecond ∈ (a.trace mid).dropLast :=
    hApart.symm ▸ mem_dropLast_marked c.vAfter_ne
  have hBread : c.bAt ∈ (b.trace mid).dropLast :=
    hBApart.symm ▸ mem_dropLast_marked c.bAfter_ne
  have hVo : v.trace out = v.trace mid := marked_swap_preserves mid a b v _ _
    hAread hBread c.secondSites hABm hVAm hVBm q
  obtain ⟨_,hVrestored,hBrestored⟩ := marked_swap ω v b _ _ _ _ _ _ hVpart c.bTrace
    c.vAfter_ne c.bAfter_ne c.secondSites c.vertical_second
  have hUndo : switch out x (ω x) = switch ω y q := by
    change switch (switch (switch ω x p) y q) x (ω x) = _
    rw [switch_comm (switch ω x p) c.sites_ne.symm q (ω x),switch_restore]
  have hq' : q ≠ ω y := by
    change q ≠ mid y at hq
    rwa [hyold] at hq
  change a.trace out = (c.aBefore ++ c.aAt :: c.vMiddle) ++ c.vSecond :: c.bAfter at hAo
  change v.trace (switch ω y q) =
    (c.vBefore ++ c.vFirst :: c.vMiddle) ++ c.vSecond :: c.bAfter at hVrestored
  change b.trace (switch ω y q) = c.bBefore ++ c.bAt :: c.vAfter at hBrestored
  refine ⟨hp,hq',hVo.trans hVm,?_,hBo,?_,?_⟩
  · change a.trace out = _
    rw [hAo]
    simp [List.append_assoc]
  · change v.trace (switch out x (ω x)) = _
    rw [hUndo,hVrestored]
    simp [List.append_assoc]
  · change b.trace (switch out x (ω x)) = b.trace out
    rw [hUndo,hBrestored]
    exact hBo.symm

end Lorentz.RectangleElongation
