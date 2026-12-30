module

public import Lorentz.RootedAnnularSplice

@[expose] public section

namespace Lorentz.Surgery

open Geometry Function
open scoped Classical

/-- The six ordered pieces of a route and a tagged terminal path.
Both contacts are supplied as occurrences in the original terminal
traces, with the protected bond between the two arm contacts. -/
structure RootedClosingPieces {inside : Finset Vertex} (ω : Config)
    (route tagged : CutStub inside) (hit : Dart) where
  routeBefore : List Dart
  routeBetween : List Dart
  routeAfter : List Dart
  taggedBefore : List Dart
  taggedBetween : List Dart
  taggedAfter : List Dart
  routeFirst : Dart
  routeSecond : Dart
  taggedFirst : Dart
  taggedSecond : Dart
  routeTrace : route.trace ω =
    (routeBefore ++ [routeFirst]) ++ (routeBetween ++ [routeSecond]) ++ routeAfter
  taggedTrace : tagged.trace ω =
    (taggedBefore ++ [taggedFirst]) ++ (taggedBetween ++ [taggedSecond]) ++ taggedAfter
  routeAfter_ne : routeAfter ≠ []
  taggedAfter_ne : taggedAfter ≠ []
  firstHeads : routeFirst.head = taggedFirst.head
  secondHeads : routeSecond.head = taggedSecond.head
  hit_mem : hit ∈ taggedBetween
  disjoint : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (tagged.trace ω))

/-- Every dart in a middle piece of a terminal trace has both endpoints
in the cut. The two omitted end lists contain the boundary bonds. -/
theorem terminal_middle_endpoints {inside : Finset Vertex} (ω : Config)
    (stub : CutStub inside) (pre middle post : List Dart)
    (h : stub.trace ω = pre ++ middle ++ post) (hp : pre ≠ []) (hs : post ≠ []) :
    ∀ d ∈ middle, d.head ∈ inside ∧ d.tail ∈ inside := by
  intro d hd
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem hd
  let i := pre.length + j
  have hi : i < (stub.trace ω).length := by simp [h,i]; omega
  have hget : (stub.trace ω)[i] = d := by
    have h' := congrArg (fun L : List Dart => L[i]?) h
    change (stub.trace ω)[i]? = (pre ++ middle ++ post)[i]? at h'
    rw [List.getElem?_eq_getElem hi, List.getElem?_append_left (by simp [i]; omega),
      List.getElem?_append_right (by dsimp [i]; omega), show i-pre.length = j by dsimp [i]; omega,
      List.getElem?_eq_getElem hj,he] at h'
    exact Option.some.inj h'
  have hlen : post.length > 0 := by cases post <;> simp_all
  have hlen' : pre.length > 0 := by cases pre <;> simp_all
  rw [stub.trace_getElem] at hget
  rw [← hget]
  have hidx : i < stub.exitIndex ω := by
    have hh := stub.trace_length ω
    rw [h,List.length_append,List.length_append] at hh
    dsimp [i]
    omega
  exact ⟨stub.head_before_exitIndex ω hidx,
    CutStub.iterate_tail_inside stub ω i (by dsimp [i]; omega) hidx.le⟩

/-- The second switch, before doing the first one, makes the left route
continue backwards along the second arm. The trace passes the tag and
revisits the first contact in the other passage. -/
theorem RootedClosingPieces.second_trace {inside : Finset Vertex} {ω : Config}
    {route tagged : CutStub inside} {hit : Dart} (D : RootedClosingPieces ω route tagged hit) :
    let q := pairingFor D.routeSecond.direction.opposite D.taggedSecond.direction.opposite
    let mid := switch ω D.routeSecond.head q
    route.trace mid = (D.routeBefore ++ [D.routeFirst]) ++
      (D.routeBetween ++ [D.routeSecond]) ++
      (((D.taggedBefore ++ [D.taggedFirst]) ++
        (D.taggedBetween ++ [D.taggedSecond])).reverse.map Dart.reverse) ∧
      q ≠ ω D.routeSecond.head := by
  let K : TerminalContactCut ω route D.routeSecond :=
    ⟨(D.routeBefore ++ [D.routeFirst]) ++ D.routeBetween,D.routeAfter,
      by simpa only [List.append_assoc] using D.routeTrace,D.routeAfter_ne⟩
  let L : TerminalContactCut ω tagged D.taggedSecond :=
    ⟨(D.taggedBefore ++ [D.taggedFirst]) ++ D.taggedBetween,D.taggedAfter,
      by simpa only [List.append_assoc] using D.taggedTrace,D.taggedAfter_ne⟩
  simpa only [K,L,List.append_assoc] using
    terminal_trace_after_closeContact route tagged D.routeSecond D.taggedSecond K L D.secondHeads D.disjoint

/-- The actual first switch closes the middle of the once-switched
terminal trace, including the tagged bond. The two changes are at the
two original contacts, so a tag open in the middle square stays open
there when the two contacts are outside. -/
theorem RootedClosingPieces.annular_output_with_traces {i : ℕ} (hi : 1 ≤ i) {ω : Config}
    {route tagged : CutStub (square 0 (2^(i+1)-1))} {hit : Dart}
    (D : RootedClosingPieces ω route tagged hit)
    (htag : hit.bond = (⟨0,.east⟩ : Dart).bond)
    (hx : D.routeFirst.head ∉ square 0 (2^i-1))
    (hy : D.routeSecond.head ∉ square 0 (2^i-1))
    (hxy : D.routeFirst.head ≠ D.routeSecond.head) (hmid : ω ∈ rootedExitEvent i) :
    ∃ p q : Pairing, let output := switch (switch ω D.routeFirst.head p) D.routeSecond.head q
      p ≠ ω D.routeFirst.head ∧ q ≠ ω D.routeSecond.head ∧
      q = pairingFor D.routeSecond.direction.opposite D.taggedSecond.direction.opposite ∧
      output ∈ rootedExitEvent i \ rootedExitEvent (i+1) ∧
      route.trace output = (D.routeBefore ++ [D.routeFirst]) ++
        (D.taggedBefore ++ [D.taggedFirst]).reverse.map Dart.reverse ∧
      ∃ first : Dart, ∃ rest : List Dart,
        first :: rest = (D.routeBetween ++ [D.routeSecond]) ++
          (D.taggedBetween ++ [D.taggedSecond]).reverse.map Dart.reverse ∧
        TraceSegment.follows output ((first :: rest) ++ [first]) ∧
        (∀ d ∈ first :: rest, d.head ∈ square 0 (2^(i+1)-1) ∧
          d.tail ∈ square 0 (2^(i+1)-1)) ∧
        ∃ d ∈ first :: rest, d.bond = (⟨0,.east⟩ : Dart).bond := by
  let q := pairingFor D.routeSecond.direction.opposite D.taggedSecond.direction.opposite
  let mid := switch ω D.routeSecond.head q
  have hsecond := D.second_trace
  change route.trace mid = _ ∧ q ≠ _ at hsecond
  let t := successor ω D.taggedFirst
  have hd : D.taggedBetween ≠ [] := List.ne_nil_of_mem D.hit_mem
  let K : TerminalContactCut ω tagged D.taggedFirst :=
    ⟨D.taggedBefore,(D.taggedBetween ++ [D.taggedSecond]) ++ D.taggedAfter,
      by simpa only [List.append_assoc] using D.taggedTrace,by simp⟩
  obtain ⟨u,hu⟩ := List.exists_cons_of_ne_nil hd
  obtain ⟨s,hs⟩ := hu
  have ht : u = t := by
    have h := K.ends
    change ((D.taggedBetween ++ [D.taggedSecond]) ++ D.taggedAfter).head? = some t at h
    rwa [hs,List.cons_append,List.cons_append,List.head?_cons,Option.some.injEq] at h
  subst u
  let tail := (D.taggedBefore ++ [D.taggedFirst]).reverse.map Dart.reverse
  let B := D.routeBetween ++ [D.routeSecond,D.taggedSecond.reverse] ++ s.reverse.map Dart.reverse
  let C := B ++ [t.reverse]
  let P := D.routeBefore ++ [D.routeFirst]
  have hsplit : route.trace mid = (P ++ C) ++ tail := by
    rw [hsecond.1,hs]
    simp [P,C,B,tail,List.reverse_append,List.map_append,List.append_assoc]
  have htHead : t.reverse.head = D.routeFirst.head := by
    rw [Dart.head_reverse,successor_tail, D.firstHeads]
  have htail : tail ≠ [] := by simp [tail]
  let p := crossPairing (mid D.routeFirst.head) D.routeFirst.direction.opposite
    t.reverse.direction.opposite
  let out := switch mid D.routeFirst.head p
  have hsplitClose := terminal_trace_close_between mid route D.routeFirst t.reverse
    D.routeBefore B tail hsplit htail htHead.symm
  change route.trace out = _ ∧ TraceSegment.follows out (C ++ [successor mid D.routeFirst]) ∧
    p ≠ mid D.routeFirst.head at hsplitClose
  have hp : p ≠ ω D.routeFirst.head := by
    simpa only [mid,switch_eq_of_ne _ _ _ _ hxy] using hsplitClose.2.2
  have hCS : C.head? = some (successor mid D.routeFirst) := by
    let J : TerminalContactCut mid route D.routeFirst :=
      ⟨D.routeBefore,C ++ tail,by simpa only [P,List.append_assoc] using hsplit,by simp [C]⟩
    have h := J.ends
    change (C ++ tail).head? = _ at h
    have hne : C ≠ [] := by simp [C]
    obtain ⟨d,u,he⟩ := List.exists_cons_of_ne_nil hne
    simpa [he] using h
  obtain ⟨rest,hC⟩ := List.head?_eq_some_iff.mp hCS
  have hbox : ∀ d ∈ C, d.head ∈ square 0 (2^(i+1)-1) ∧ d.tail ∈ square 0 (2^(i+1)-1) :=
    terminal_middle_endpoints mid route P C tail hsplit (by simp [P]) htail
  have hmem : hit.reverse ∈ C := by
    have h := List.mem_map_of_mem (f := Dart.reverse) (List.mem_reverse.mpr D.hit_mem)
    rw [hs,List.reverse_cons,List.map_append,List.map_singleton] at h
    exact List.mem_append.mpr ((List.mem_append.mp h).imp
      (fun h => List.mem_append_right _ h) id)
  have hmiddle : out ∈ rootedExitEvent i := by
    apply (rootedExitEvent_congr_of_agree_inside (ω := ω) (ω' := out) i ?_).mp hmid
    intro x hx'
    have hxn : x ≠ D.routeFirst.head := fun h => hx (h ▸ hx')
    have hyn : x ≠ D.routeSecond.head := fun h => hy (h ▸ hx')
    simp only [out,mid,switch_eq_of_ne _ _ _ _ hxn,switch_eq_of_ne _ _ _ _ hyn]
  have hclosed := hsplitClose.2.1
  rw [hC] at hclosed hbox hmem
  have hout : out ∉ rootedExitEvent (i+1) := by
    rw [rootedExitEvent_eq_terminalTagEvent (by omega), mem_terminalTagEvent]
    apply closed_inside_excludes_terminal_tag out (successor mid D.routeFirst) _ rest hclosed hbox
    exact ⟨hit.reverse,hmem,hit.bond_reverse.trans htag⟩
  refine ⟨p,q,?_⟩
  rw [switch_comm ω hxy p q]
  have heq : successor mid D.routeFirst :: rest = (D.routeBetween ++ [D.routeSecond]) ++
      (D.taggedBetween ++ [D.taggedSecond]).reverse.map Dart.reverse := by
    rw [← hC,hs]
    simp [C,B,List.reverse_append,List.reverse_cons,List.map_append,List.append_assoc]
  exact ⟨hp,hsecond.2,rfl,⟨hmiddle,hout⟩,hsplitClose.1,_,rest,heq,hclosed,hbox,
    hit.reverse,hmem,hit.bond_reverse.trans htag⟩

theorem RootedClosingPieces.annular_output {i : ℕ} (hi : 1 ≤ i) {ω : Config}
    {route tagged : CutStub (square 0 (2^(i+1)-1))} {hit : Dart}
    (D : RootedClosingPieces ω route tagged hit)
    (htag : hit.bond = (⟨0,.east⟩ : Dart).bond)
    (hx : D.routeFirst.head ∉ square 0 (2^i-1))
    (hy : D.routeSecond.head ∉ square 0 (2^i-1))
    (hxy : D.routeFirst.head ≠ D.routeSecond.head) (hmid : ω ∈ rootedExitEvent i) :
    ∃ p q : Pairing, let output := switch (switch ω D.routeFirst.head p) D.routeSecond.head q
      p ≠ ω D.routeFirst.head ∧ q ≠ ω D.routeSecond.head ∧
      output ∈ rootedExitEvent i \ rootedExitEvent (i+1) ∧
      ∃ first : Dart, ∃ rest : List Dart, TraceSegment.follows output ((first :: rest) ++ [first]) ∧
        (∀ d ∈ first :: rest, d.head ∈ square 0 (2^(i+1)-1) ∧
          d.tail ∈ square 0 (2^(i+1)-1)) ∧
        ∃ d ∈ first :: rest, d.bond = (⟨0,.east⟩ : Dart).bond := by
  obtain ⟨p,q,hp,hq,_,hout,_,first,rest,_,hc,hbox,hmark⟩ :=
    D.annular_output_with_traces hi htag hx hy hxy hmid
  exact ⟨p,q,hp,hq,hout,first,rest,hc,hbox,hmark⟩

end Lorentz.Surgery
