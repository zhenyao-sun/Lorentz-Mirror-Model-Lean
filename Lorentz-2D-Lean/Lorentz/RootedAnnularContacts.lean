module

public import Lorentz.RootedAnnularArms
public import Lorentz.SupportContacts
public import Lorentz.BackwardMoments.OuterPacking

@[expose] public section

namespace Lorentz

open Geometry Surgery Function
open scoped Classical

theorem head_or_start_of_walk_vertex {u v : Vertex} {l : List Dart}
    (h : EdgeWalk u l v) {d : Dart} (hd : d ∈ l) :
    d.tail = u ∨ d.tail ∈ l.map Dart.head := by
  induction h with
  | nil => simp at hd
  | @cons a l w h ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Or.inl rfl
    · right
      rcases ih hd with he | hm
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons_of_mem _ hm

private theorem walk_suffix_after_head {u v : Vertex} {l : List Dart}
    (h : EdgeWalk u l v) {d : Dart} (hd : d ∈ l) :
    ∃ rest : List Dart, rest.Sublist l ∧ EdgeWalk d.head rest v := by
  induction h with
  | nil => simp at hd
  | @cons a l w h ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨l,List.sublist_cons_self _ _,h⟩
    · obtain ⟨rest,hsub,hw⟩ := ih hd
      exact ⟨rest,hsub.cons _,hw⟩

/-- The chosen point on an inward arm gives a genuine path to the tag
tail using only vertices read before the tag pairing. -/
theorem preTag_armWalk {inside : Finset Vertex} (ω : Config) (stub : CutStub inside)
    (tag hit : Dart) (hhit : hit ∈ stub.trace ω) (hb : hit.bond = tag.bond)
    {x : Vertex} (hx : x ∈ (traceBeforeTag stub ω tag).map Dart.head) :
    ∃ l : List Dart, EdgeWalk x l hit.tail ∧
      ∀ d ∈ l, d.tail ∈ (traceBeforeTag stub ω tag).map Dart.head ∧
        d.head ∈ (traceBeforeTag stub ω tag).map Dart.head := by
  obtain ⟨pre, post, hs, _⟩ := List.eq_append_cons_of_mem hhit
  have hpre : ∀ d ∈ pre, d.bond ≠ tag.bond := by
    have hn := stub.trace_bond_nodup ω
    rw [hs,List.map_append,List.nodup_append] at hn
    intro d hd he
    exact hn.2.2 _ (List.mem_map_of_mem hd) hit.bond (by simp) (he.trans hb.symm)
  have hp := traceBeforeTag_of_split stub ω tag hit pre post hs hb hpre
  rw [hp] at hx ⊢
  have hf : TraceSegment.follows ω (pre ++ [hit]) := by
    have h := stub.trace_follows ω
    rw [hs,show pre ++ hit :: post = (pre ++ [hit]) ++ post by simp] at h
    exact (List.isChain_append.mp h).1
  have hhead : (pre ++ [hit]).head? = some stub.dart := by
    rw [← terminal_head?_eq stub ω,hs]
    cases pre <;> rfl
  have hw := (edgeWalk_of_followed hf hhead (by simp : (pre ++ [hit]).getLast? = some hit)).split_last.1
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
  obtain ⟨l,hl,hw'⟩ := walk_suffix_after_head hw hd
  refine ⟨l,hw',?_⟩
  intro e he
  refine ⟨?_,List.mem_map_of_mem (hl.subset he)⟩
  rcases head_or_start_of_walk_vertex hw' he with he' | hm
  · exact he'.symm ▸ List.mem_map_of_mem hd
  · exact (hl.map Dart.head).subset hm

theorem preTag_read_mem_inside {inside : Finset Vertex} (ω : Config) (a : CutStub inside)
    (tag hit : Dart) (hhit : hit ∈ a.trace ω) (hb : hit.bond = tag.bond)
    {x : Vertex} (hx : x ∈ (traceBeforeTag a ω tag).map Dart.head) : x ∈ inside := by
  obtain ⟨pre,post,hs,_⟩ := List.eq_append_cons_of_mem hhit
  have hpre : ∀ d ∈ pre, d.bond ≠ tag.bond := by
    have hn := a.trace_bond_nodup ω
    rw [hs,List.map_append,List.nodup_append] at hn
    intro d hd he
    exact hn.2.2 _ (List.mem_map_of_mem hd) hit.bond (by simp) (he.trans hb.symm)
  rw [traceBeforeTag_of_split a ω tag hit pre post hs hb hpre] at hx
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
  apply terminal_dropLast_head_inside a ω
  rw [hs,List.dropLast_append_cons]
  exact List.mem_append_left _ hd

/-- A parity mismatch across the tagged arm forces an actual contact
with an erased arrival of the route. The closing path stays outside the
terminal cut, while every vertex of the selected arm is inside. -/
theorem firstContact_of_annular_parity {inside : Finset Vertex} (ω : Config)
    (route arm : CutStub inside) (tag hit last : Dart)
    (hhit : hit ∈ arm.trace ω) (hb : hit.bond = tag.bond)
    (hlast : (route.trace ω).getLast? = some last)
    (closing : List Dart) (hclose : EdgeWalk last.head closing route.dart.tail)
    (hout : ∀ d ∈ closing, d.head ∉ inside ∧ d.tail ∉ inside)
    {x : Vertex} (hx : x ∈ (traceBeforeTag arm ω tag).map Dart.head)
    (hparity : contourParity (((eraseCutTrace route ω).map Arrival.dart ++ [last]) ++ closing) x ≠
      contourParity (((eraseCutTrace route ω).map Arrival.dart ++ [last]) ++ closing) hit.tail) :
    ∃ base, contactWith ((traceBeforeTag arm ω tag).map Dart.head).toFinset
      (indexedArrivals (route.trace ω).dropLast) = some base := by
  let R := (eraseCutTrace route ω).map Arrival.dart
  let S := ((traceBeforeTag arm ω tag).map Dart.head).toFinset
  have hwalk := CutStub.erasedCutTrace_edgeWalk route ω last hlast
  obtain ⟨l,ha,hA⟩ := preTag_armWalk ω arm tag hit hhit hb hx
  obtain ⟨d,hd,e,he,hde⟩ := closed_walk_parity_separates (hwalk.append hclose) ha hparity
  obtain ⟨het,heh⟩ := hA e he
  have ht := preTag_read_mem_inside ω arm tag hit hhit hb het
  have hh := preTag_read_mem_inside ω arm tag hit hhit hb heh
  obtain ⟨z,hz,hi,hjoin⟩ : ∃ z : Vertex, z ∈ S ∧ z ∈ inside ∧ (z = d.tail ∨ z = d.head) := by
    rcases hde with h | h | h | h
    · exact ⟨e.tail,List.mem_toFinset.mpr het,ht,Or.inl h.symm⟩
    · exact ⟨e.head,List.mem_toFinset.mpr heh,hh,Or.inl h.symm⟩
    · exact ⟨e.tail,List.mem_toFinset.mpr het,ht,Or.inr h.symm⟩
    · exact ⟨e.head,List.mem_toFinset.mpr heh,hh,Or.inr h.symm⟩
  have hlastOuter : last.head ∉ inside := by
    obtain ⟨d,hd,hout⟩ := terminal_last_head_outside route ω
    rw [hlast] at hd
    exact (Option.mem_some_iff.mp hd) ▸ hout
  have hd' : d ∈ R ++ [last] := by
    rcases List.mem_append.mp hd with hd' | hd'
    · exact hd'
    · rcases hjoin with rfl | rfl
      · exact ((hout d hd').2 hi).elim
      · exact ((hout d hd').1 hi).elim
  have hz' : z ∈ R.map Dart.head := by
    rcases hjoin with rfl | rfl
    · rcases head_or_start_of_walk_vertex hwalk hd' with heq | hm
      · exact (route.tail_outside (heq ▸ hi)).elim
      · rw [List.map_append,List.map_singleton,List.mem_append,List.mem_singleton] at hm
        exact hm.resolve_right (fun h => hlastOuter (h ▸ hi))
    · rcases List.mem_append.mp hd' with h | h
      · exact List.mem_map_of_mem h
      · exact (hlastOuter (List.mem_singleton.mp h ▸ hi)).elim
  obtain ⟨d',hd',he⟩ := List.mem_map.mp hz'
  obtain ⟨base,hbase,rfl⟩ := List.mem_map.mp hd'
  have htest : base.site ∈ S := by
    change base.dart.head ∈ S
    rwa [he]
  have hfind : (eraseCutTrace route ω).find? (fun a => decide (a.site ∈ S)) ≠ none := by
    intro h
    exact (List.find?_eq_none.mp h base hbase) (decide_eq_true htest)
  cases h : (eraseCutTrace route ω).find? (fun a => decide (a.site ∈ S)) with
  | none => exact (hfind h).elim
  | some a => exact ⟨a,h⟩

/-- A window endpoint satisfying the captured U-route margin cannot
belong to the tagged path, in either orientation. -/
theorem RootedAnnularArms.route_support_disjoint {v : ℕ} {ω : Config}
    (A : RootedAnnularArms v ω) (route : CutStub (square 0 (2^v-1)))
    (hnear : |(route.dart.tail.1 : ℝ) / (2 : ℝ)^v - Exposure.entranceGapCoordinate A.gap|
      < (1 : ℝ) / 25) :
    Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (A.left.trace ω)) := by
  apply terminalSupports_disjoint
  · intro h
    rw [h] at hnear
    exact (not_lt_of_ge (A.gap_avoids 0)) hnear
  · intro h
    rw [h] at hnear
    exact (not_lt_of_ge (A.gap_avoids 1)) hnear

end Lorentz
