module

public import Lorentz.RootedAnnularSelection

@[expose] public section

namespace Lorentz.Surgery

open Geometry Function
open scoped Classical

/-- The same contact in the reversed trace has the reversed outgoing
dart as its incoming dart. -/
noncomputable def TerminalContactCut.reverse {inside : Finset Vertex} {ω : Config}
    {stub : CutStub inside} {a : Dart} (K : TerminalContactCut ω stub a) :
    TerminalContactCut ω (reverseStub stub ω) (successor ω a).reverse where
  before := K.after.tail.reverse.map Dart.reverse
  after := (K.before ++ [a]).reverse.map Dart.reverse
  trace_eq := by
    obtain ⟨r,hr⟩ := List.head?_eq_some_iff.mp K.ends
    rw [reverseStub_trace,K.trace_eq,hr]
    simp [List.reverse_append,List.reverse_cons,List.map_append,List.append_assoc]
  after_ne := by simp

theorem TerminalContactCut.reverse_prefix {inside : Finset Vertex} {ω : Config}
    {stub : CutStub inside} {a : Dart} (K : TerminalContactCut ω stub a) :
    K.reverse.before ++ [(successor ω a).reverse] = K.after.reverse.map Dart.reverse := by
  obtain ⟨r,hr⟩ := List.head?_eq_some_iff.mp K.ends
  simp [TerminalContactCut.reverse,hr,List.reverse_cons,List.map_append]

private theorem pairingFor_annular_reverse (old : Pairing) (a b : Direction)
    (hne : a ≠ b) (hsep : old.mate a ≠ b) :
    pairingFor (old.mate a) (old.mate b) = pairingFor a b := by
  cases old <;> cases a <;> cases b <;>
    simp_all [pairingFor,Pairing.mate,Direction.opposite]

theorem RootedClosingPieces.second_rightTrace {inside : Finset Vertex} {ω : Config}
    {route tagged : CutStub inside} {hit : Dart} (D : RootedClosingPieces ω route tagged hit) :
    let q := pairingFor D.routeSecond.direction.opposite D.taggedSecond.direction.opposite
    let mid := switch ω D.routeSecond.head q
    (reverseStub route ω).trace mid =
      D.routeAfter.reverse.map Dart.reverse ++ D.taggedAfter := by
  let a := D.routeSecond
  let b := D.taggedSecond
  let K : TerminalContactCut ω route a :=
    ⟨(D.routeBefore ++ [D.routeFirst]) ++ D.routeBetween,D.routeAfter,
      by simpa only [List.append_assoc] using D.routeTrace,D.routeAfter_ne⟩
  let L : TerminalContactCut ω tagged b :=
    ⟨(D.taggedBefore ++ [D.taggedFirst]) ++ D.taggedBetween,D.taggedAfter,
      by simpa only [List.append_assoc] using D.taggedTrace,D.taggedAfter_ne⟩
  have ha := K.arrivals
  have hb := L.arrivals
  obtain ⟨hne,hsep⟩ := contact_port_hypotheses_of_disjoint ω _ _ a b
    (List.mem_of_mem_dropLast ha.1) ha.2 (List.mem_of_mem_dropLast hb.1) D.secondHeads D.disjoint
  have hdis : Disjoint (TraceSegment.support ((reverseStub route ω).trace ω))
      (TraceSegment.support ((reverseStub tagged ω).trace ω)) := by
    rw [reverseStub_support,reverseStub_support]
    exact D.disjoint
  have hs : (successor ω a).reverse.head = (successor ω b).reverse.head := by
    rw [Dart.head_reverse,Dart.head_reverse,successor_tail,successor_tail,D.secondHeads]
  have h := terminal_trace_after_closeContact (reverseStub route ω) (reverseStub tagged ω)
    (successor ω a).reverse (successor ω b).reverse K.reverse L.reverse hs hdis
  have he : pairingFor (successor ω a).reverse.direction.opposite
      (successor ω b).reverse.direction.opposite = pairingFor a.direction.opposite b.direction.opposite := by
    change pairingFor ((ω a.head).mate a.direction.opposite).opposite.opposite
      ((ω b.head).mate b.direction.opposite).opposite.opposite = _
    rw [Direction.opposite_opposite,Direction.opposite_opposite,← D.secondHeads]
    exact pairingFor_annular_reverse _ _ _ hne hsep
  dsimp only at h
  rw [he,Dart.head_reverse,successor_tail,K.reverse_prefix,L.reverse_prefix] at h
  simpa only [List.map_reverse,List.reverse_reverse,List.map_map,Function.comp_def,Dart.reverse_reverse,
    List.map_id_fun',id_eq,K,L,a,b] using h.1

private theorem readSite_of_terminal_head {inside : Finset Vertex} {ω : Config}
    (stub : CutStub inside) {x : Vertex} (hx : x ∈ stub.readSites ω) :
    ∃ d ∈ (stub.trace ω).dropLast, d.head = x := by
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hx
  have h : i < (stub.trace ω).dropLast.length := by simpa using Finset.mem_range.mp hi
  refine ⟨(stub.trace ω).dropLast[i],List.getElem_mem h,?_⟩
  rw [List.getElem_dropLast,stub.trace_getElem]
  exact he

theorem outgoing_eq_of_unique_arrival {inside : Finset Vertex} {ω : Config}
    (stub : CutStub inside) {a d : Dart} (hd : d ∈ stub.trace ω)
    (hin : a.head ∈ inside) (hh : d.tail = a.head)
    (hu : ∀ e ∈ stub.trace ω, e.head = a.head → e = a) :
    d = successor ω a := by
  obtain ⟨j,hj,hjd⟩ := List.getElem_of_mem hd
  cases j with
  | zero =>
    rw [stub.trace_getElem,iterate_zero_apply] at hjd
    exact (stub.tail_outside (hjd.symm ▸ hh.symm ▸ hin)).elim
  | succ j =>
    have hj' : j < (stub.trace ω).length := by omega
    let e := (stub.trace ω)[j]
    have h : successor ω e = d := by
      dsimp [e]
      rw [stub.trace_getElem,← iterate_succ_apply' (f := successor ω),← stub.trace_getElem]
      exact hjd
    have hh' : e.head = a.head := by rw [← successor_tail ω e,h,hh]
    rw [← h,hu e (List.getElem_mem hj') hh']

/-- The right leftover from the second switch misses the first contact.
Its two pieces come from strictly after the second encounter in the
original route and tagged path, respectively. -/
theorem RootedClosingPieces.rightTrace_after_both {inside : Finset Vertex} {ω : Config}
    {route tagged : CutStub inside} {hit : Dart} (D : RootedClosingPieces ω route tagged hit)
    (p : Pairing) :
    let q := pairingFor D.routeSecond.direction.opposite D.taggedSecond.direction.opposite
    let out := switch (switch ω D.routeSecond.head q) D.routeFirst.head p
    (reverseStub route ω).trace out = D.routeAfter.reverse.map Dart.reverse ++ D.taggedAfter := by
  let a := D.routeFirst
  let b := D.taggedFirst
  let q := pairingFor D.routeSecond.direction.opposite D.taggedSecond.direction.opposite
  let mid := switch ω D.routeSecond.head q
  let out := switch mid a.head p
  let K : TerminalContactCut ω route a :=
    ⟨D.routeBefore,(D.routeBetween ++ [D.routeSecond]) ++ D.routeAfter,
      by simpa only [List.append_assoc] using D.routeTrace,by simp⟩
  let L : TerminalContactCut ω tagged b :=
    ⟨D.taggedBefore,(D.taggedBetween ++ [D.taggedSecond]) ++ D.taggedAfter,
      by simpa only [List.append_assoc] using D.taggedTrace,by simp⟩
  have ha := K.arrivals
  have hb := L.arrivals
  have ha' := List.mem_of_mem_dropLast ha.1
  have hb' := List.mem_of_mem_dropLast hb.1
  have hu (d : Dart) (hd : d ∈ route.trace ω) (hh : d.head = a.head) : d = a :=
    contact_unique_left_arrival ω _ _ a b d ha' ha.2 hb' hb.2 hd D.firstHeads hh
      (route.trace_bond_nodup ω) D.disjoint
  have hv (d : Dart) (hd : d ∈ tagged.trace ω) (hh : d.head = b.head) : d = b :=
    contact_unique_left_arrival ω _ _ b a d hb' hb.2 ha' ha.2 hd D.firstHeads.symm hh
      (tagged.trace_bond_nodup ω) D.disjoint.symm
  have hright : (reverseStub route ω).trace mid = D.routeAfter.reverse.map Dart.reverse ++ D.taggedAfter :=
    D.second_rightTrace
  change (reverseStub route ω).trace out = _
  rw [← hright]
  symm
  apply CutStub.trace_eq_of_agree_on_reads
  intro x hx
  change mid x = switch mid a.head p x
  rw [switch_eq_of_ne]
  intro he
  obtain ⟨d,hd,hdx⟩ := readSite_of_terminal_head _ hx
  have hd' := List.mem_of_mem_dropLast hd
  rw [hright,List.mem_append] at hd'
  rcases hd' with hd' | hd'
  · obtain ⟨e,heR,rfl⟩ := List.mem_map.mp hd'
    have heR' := List.mem_reverse.mp heR
    have heTail : e.tail = a.head := by simpa only [Dart.head_reverse] using hdx.trans he
    have heFull : e ∈ route.trace ω := by rw [D.routeTrace]; exact List.mem_append_right _ heR'
    have heEq := outgoing_eq_of_unique_arrival route heFull
      (terminal_dropLast_head_inside route ω ha.1) heTail hu
    have hs' : successor ω a ∈ D.routeBetween ++ [D.routeSecond] := by
      have h := K.ends
      change ((D.routeBetween ++ [D.routeSecond]) ++ D.routeAfter).head? = _ at h
      have h' : (D.routeBetween ++ [D.routeSecond]).head? = some (successor ω a) := by
        cases hM : D.routeBetween <;> simpa [hM] using h
      exact List.mem_of_getElem? (i := 0) (by rwa [← List.head?_eq_getElem?])
    have hn := route.trace_bond_nodup ω
    rw [D.routeTrace,List.map_append,List.nodup_append] at hn
    exact hn.2.2 _ (List.mem_map_of_mem (List.mem_append_right _ hs')) _
      (List.mem_map_of_mem heR') (congrArg Dart.bond heEq.symm)
  · have hdF : d ∈ tagged.trace ω := by rw [D.taggedTrace]; exact List.mem_append_right _ hd'
    have he' := hv d hdF ((hdx.trans he).trans D.firstHeads)
    have hn := tagged.trace_bond_nodup ω
    rw [D.taggedTrace,List.map_append,List.nodup_append] at hn
    have hm : b ∈ (D.taggedBefore ++ [D.taggedFirst]) ++ (D.taggedBetween ++ [D.taggedSecond]) :=
      List.mem_append_left _ (by simp [b])
    exact hn.2.2 _ (List.mem_map_of_mem hm) _ (List.mem_map_of_mem hd')
      (congrArg Dart.bond he'.symm)

end Lorentz.Surgery
