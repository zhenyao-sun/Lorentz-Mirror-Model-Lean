module

public import Lorentz.RectangleElongation.StoppedInverse
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical Function Lorentz.Geometry Lorentz.LocalCounts Lorentz.Surgery

private theorem indexed_mem_index {l : List Dart} {a : Arrival}
    (ha : a ∈ indexedArrivals l) :
    ∃ (i : ℕ) (hi : i < l.length), l[i] = a.dart ∧ a.time = i+1 := by
  obtain ⟨⟨d,i⟩,hi,he⟩ := List.mem_map.mp ha
  have hg := List.mk_mem_zipIdx_iff_getElem?.mp hi
  obtain ⟨hb,hd⟩ := List.getElem?_eq_some_iff.mp hg
  exact ⟨i,hb,hd.trans (congrArg Arrival.dart he),(congrArg Arrival.time he).symm⟩

/-- Recover the exact prefix lengths of two ordered surviving arrivals
in the original trace, retaining their finite-time identities. -/
theorem ordered_arrival_cuts {l : List Dart} {x y : Arrival}
    (hx : x ∈ indexedArrivals l.dropLast) (hy : y ∈ indexedArrivals l.dropLast)
    (hxy : x.time < y.time) :
    ∃ p m r : List Dart,
      l = p ++ x.dart :: (m ++ y.dart :: r) ∧ r ≠ [] ∧
        x.time = p.length+1 ∧ y.time = (p ++ x.dart :: m).length+1 := by
  obtain ⟨i,hi,hei,hti⟩ := indexed_mem_index hx
  obtain ⟨j,hj,hej,htj⟩ := indexed_mem_index hy
  have hij : i < j := by omega
  rw [List.getElem_dropLast] at hei hej
  have hi' : i < l.length := by
    rw [List.length_dropLast] at hi
    omega
  have hj' : j + 1 < l.length := by
    rw [List.length_dropLast] at hj
    omega
  let p := l.take i
  let tail := l.drop (i+1)
  let m := tail.take (j-i-1)
  let r := l.drop (j+1)
  have ht : List.length tail = l.length - (i+1) := by simp [tail]
  have hjt : j-i-1 < tail.length := by rw [ht]; omega
  have hget : tail[j-i-1] = y.dart := by
    dsimp [tail]
    rw [List.getElem_drop]
    have he : i+1+(j-i-1) = j := by omega
    simpa only [he] using hej
  have htail : tail = m ++ y.dart :: r := by
    conv_lhs => rw [← List.take_append_drop (j-i-1) tail]
    rw [List.drop_eq_getElem_cons hjt, hget]
    have he : tail.drop (j-i-1+1) = r := by
      dsimp [tail,r]
      rw [List.drop_drop]
      congr 1
      omega
    rw [he]
  refine ⟨p,m,r,?_,?_,?_,?_⟩
  · conv_lhs => rw [← List.take_append_drop i l]
    rw [List.drop_eq_getElem_cons hi',hei]
    change p ++ x.dart :: tail = _
    rw [htail]
  · intro h
    have hl : r.length = l.length - (j+1) := by simp [r]
    rw [h] at hl
    simp at hl
    omega
  · simp [p, Nat.min_eq_left hi'.le, hti]
  · simp [p,m,Nat.min_eq_left hi'.le,Nat.min_eq_left hjt.le,htj]
    omega

/-- The reverse orientation keeps all physical bonds. -/
theorem otherEnd_support {whole : Finset Vertex} (a : CutStub whole) (ω : Config) :
    TraceSegment.support ((otherEnd a ω).trace ω) = TraceSegment.support (a.trace ω) :=
  show TraceSegment.support ((reverseStub a ω).trace ω) = _ from reverseStub_support a ω

/-- The two contacts, taken on the original erased transverse trace,
give genuine splice data on the three full terminals and remember the
stopping prefixes of the local sides. -/
structure ClippedSplice {whole left right : Finset Vertex} (ω : Config)
    (v a b : CutStub whole) (localA : CutStub left) (localB : CutStub right) where
  splice : OrderedSplice ω v a (otherEnd b ω)
  aTail : List Dart
  bTail : List Dart
  aTail_ne : aTail ≠ []
  aTail_prefix : aTail.IsPrefix splice.aAfter
  bTail_prefix : bTail.IsPrefix (splice.bBefore.reverse.map Dart.reverse)
  aLocal : localA.trace ω = splice.aBefore ++ splice.aAt :: aTail
  bLocal : localB.trace ω =
    splice.bAfter.reverse.map Dart.reverse ++ splice.bAt.reverse :: bTail
  firstContact : contactWith (terminalSites localA ω ∪ terminalSites localB ω)
    (indexedArrivals (v.trace ω).dropLast) = some ⟨splice.vFirst,splice.vBefore.length+1⟩
  secondContact : contactWith (terminalSites localB ω)
    (indexedArrivals (v.trace ω).dropLast) =
      some ⟨splice.vSecond,(splice.vBefore ++ splice.vFirst :: splice.vMiddle).length+1⟩

theorem clippedSplice_of_ordered_contacts {whole left right : Finset Vertex} (ω : Config)
    (v a b : CutStub whole) (localA : CutStub left) (localB : CutStub right)
    (hAP : (localA.trace ω).IsPrefix (a.trace ω))
    (hBP : (localB.trace ω).IsPrefix (b.trace ω))
    (hVA : Disjoint (TraceSegment.support (v.trace ω)) (TraceSegment.support (a.trace ω)))
    (hVB : Disjoint (TraceSegment.support (v.trace ω)) (TraceSegment.support (b.trace ω)))
    (hAB : Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω)))
    {x y : Arrival}
    (hx : contactWith (terminalSites localA ω ∪ terminalSites localB ω)
      (indexedArrivals (v.trace ω).dropLast) = some x)
    (hy : contactWith (terminalSites localB ω) (indexedArrivals (v.trace ω).dropLast) = some y)
    (hxA : x.site ∈ terminalSites localA ω) (hxy : x.time < y.time) :
    Nonempty (ClippedSplice ω v a b localA localB) := by
  have hx' : x ∈ indexedArrivals (v.trace ω).dropLast :=
    (eraseCutTrace_sublist v ω).subset (List.mem_of_find?_eq_some hx)
  have hy' : y ∈ indexedArrivals (v.trace ω).dropLast :=
    (eraseCutTrace_sublist v ω).subset (List.mem_of_find?_eq_some hy)
  have hyB : y.site ∈ terminalSites localB ω := by simpa using List.find?_some hy
  have hne : x.site ≠ y.site := by
    intro h
    have hh := List.inj_on_of_nodup_map (eraseCutTrace_nodup v ω)
      (List.mem_of_find?_eq_some hx) (List.mem_of_find?_eq_some hy) h
    exact (lt_irrefl _ (hh ▸ hxy))
  obtain ⟨vp,vm,vr,hV,hVr,hXt,hYt⟩ := ordered_arrival_cuts hx' hy' hxy
  obtain ⟨aHit,hAHit,hA⟩ := List.mem_map.mp (List.mem_toFinset.mp hxA)
  obtain ⟨bHit,hBHit,hB⟩ := List.mem_map.mp (List.mem_toFinset.mp hyB)
  obtain ⟨ap,aRestLocal,hAL⟩ := terminal_trace_split_at localA ω aHit hAHit
  obtain ⟨bp,bt,hBL⟩ := terminal_trace_split_at localB ω bHit hBHit
  obtain ⟨aRest,hAfull⟩ := hAP
  obtain ⟨bRest,hBfull⟩ := hBP
  let bAfter := (bp ++ [bHit]).reverse.map Dart.reverse
  have hBrev : (otherEnd b ω).trace ω =
      ((bt ++ bRest).reverse.map Dart.reverse) ++ (successor ω bHit).reverse :: bAfter := by
    rw [trace_otherEnd,← hBfull,hBL]
    simp [bAfter,List.reverse_append,List.append_assoc]
  have hBafter : bAfter.reverse.map Dart.reverse = bp ++ [bHit] := by
    simp [bAfter,← List.map_reverse,List.map_map,Function.comp_def]
  have hAdata : a.trace ω = ap ++ aHit :: ((successor ω aHit :: aRestLocal) ++ aRest) := by
    rw [← hAfull,hAL]
    simp [List.append_assoc]
  let c : OrderedSplice ω v a (otherEnd b ω) :=
    { vBefore := vp
      vFirst := x.dart
      vMiddle := vm
      vSecond := y.dart
      vAfter := vr
      aBefore := ap
      aAt := aHit
      aAfter := (successor ω aHit :: aRestLocal) ++ aRest
      bBefore := (bt ++ bRest).reverse.map Dart.reverse
      bAt := (successor ω bHit).reverse
      bAfter := bAfter
      vTrace := hV
      aTrace := hAdata
      bTrace := hBrev
      vAfter_ne := hVr
      aAfter_ne := by simp
      bAfter_ne := by simp [bAfter]
      firstSites := hA.symm
      secondSites := by
        rw [Dart.head_reverse, successor_tail]
        exact hB.symm
      sites_ne := hne
      vertical_first := hVA
      vertical_second := by rwa [otherEnd_support]
      first_second := by rwa [otherEnd_support] }
  refine ⟨⟨c,successor ω aHit :: aRestLocal,bt,by simp,List.prefix_append _ aRest,?_,hAL,?_,?_,?_⟩⟩
  · change bt.IsPrefix (((bt ++ bRest).reverse.map Dart.reverse).reverse.map Dart.reverse)
    simp [← List.map_reverse,List.map_map,Function.comp_def]
  · change localB.trace ω = bAfter.reverse.map Dart.reverse ++ (successor ω bHit).reverse.reverse :: bt
    rw [Dart.reverse_reverse,hBafter,hBL]
    simp
  · change contactWith _ _ = some ⟨x.dart,vp.length+1⟩
    exact hx.trans (congrArg some (by cases x; simp_all))
  · change contactWith _ _ = some ⟨y.dart,(vp ++ x.dart :: vm).length+1⟩
    exact hy.trans (congrArg some (by cases y; simp_all))

end Lorentz.RectangleElongation
