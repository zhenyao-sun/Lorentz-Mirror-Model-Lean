module

public import Lorentz.RootedAnnularClosing
public import Lorentz.SupportingArc

@[expose] public section

namespace Lorentz.Surgery

open Geometry Function
open scoped Classical

private theorem traceBeforeTag_split_bond {inside : Finset Vertex} (ω : Config)
    (stub : CutStub inside) (tag hit : Dart) (pre post : List Dart)
    (hs : stub.trace ω = pre ++ hit :: post) (hb : hit.bond = tag.bond) :
    traceBeforeTag stub ω tag = pre := by
  apply traceBeforeTag_of_split stub ω tag hit pre post hs hb
  have hn := stub.trace_bond_nodup ω
  rw [hs,List.map_append,List.nodup_append] at hn
  intro d hd he
  exact hn.2.2 _ (List.mem_map_of_mem hd) hit.bond (by simp) (he.trans hb.symm)

/-- A contact of the reverse inward arm, away from both tag endpoints,
is the head of an actual arrival after the tag in the forward trace. -/
theorem exists_forward_secondArm_arrival {inside : Finset Vertex} (ω : Config)
    (stub : CutStub inside) (tag hit : Dart) (pre post : List Dart)
    (hs : stub.trace ω = pre ++ hit :: post) (hb : hit.bond = tag.bond)
    {x : Vertex} (hx : x ∈ (traceBeforeTag (reverseStub stub ω) ω tag).map Dart.head)
    (ht : x ≠ hit.tail) (hh : x ≠ hit.head) :
    ∃ d ∈ post.dropLast, d.head = x := by
  have hrs : (reverseStub stub ω).trace ω =
      post.reverse.map Dart.reverse ++ hit.reverse :: pre.reverse.map Dart.reverse := by
    rw [reverseStub_trace,hs,List.reverse_append,List.reverse_cons,List.map_append,
      List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
  have hbt : hit.reverse.bond = tag.bond := hit.bond_reverse.trans hb
  have hxI : x ∈ inside := preTag_read_mem_inside ω (reverseStub stub ω) tag hit.reverse
    (by simp [hrs]) hbt hx
  rw [traceBeforeTag_split_bond _ _ _ _ _ _ hrs hbt] at hx
  obtain ⟨d',hd',he⟩ := List.mem_map.mp hx
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hd'
  have htail : d.tail = x := by simpa only [Dart.head_reverse] using he
  have hf : TraceSegment.follows ω (hit :: post) := by
    have h := stub.trace_follows ω
    rw [hs] at h
    exact (List.isChain_append.mp h).2.1
  obtain ⟨lst,hl,hout⟩ := terminal_last_head_outside stub ω
  rw [hs,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl
  have walk := edgeWalk_of_followed hf rfl hl
  rcases head_or_start_of_walk_vertex walk (List.mem_cons_of_mem _ (List.mem_reverse.mp hd)) with h | hm
  · exact (ht (htail.symm.trans h)).elim
  · obtain ⟨e,he,heq⟩ := List.mem_map.mp hm
    rcases List.mem_cons.mp he with rfl | hep
    · exact (hh (htail.symm.trans heq.symm)).elim
    · have hp : post ≠ [] := List.ne_nil_of_mem hep
      rw [List.getLast?_cons_of_ne_nil hp] at hl
      have hpost : post.dropLast ++ [lst] = post :=
        List.dropLast_append_getLast? lst (by rw [hl]; rfl)
      have he' : e ∈ post.dropLast ++ [lst] := hpost.symm ▸ hep
      rcases List.mem_append.mp he' with h' | h'
      · exact ⟨e,h',heq.trans htail⟩
      · have h := List.mem_singleton.mp h'
        exact (hout ((h ▸ (heq.trans htail)).symm ▸ hxI)).elim

private theorem arrival_index {l : List Dart} {a : Arrival} (h : a ∈ indexedArrivals l) :
    ∃ i : ℕ, a.time = i+1 ∧ l[i]? = some a.dart := by
  unfold indexedArrivals at h
  obtain ⟨⟨d,i⟩,hi,rfl⟩ := List.mem_map.mp h
  exact ⟨i,rfl,List.mk_mem_zipIdx_iff_getElem?.mp hi⟩

private theorem ordered_split_getElem {l : List Dart} {a b : Dart} {i j : ℕ}
    (ha : l[i]? = some a) (hb : l[j]? = some b) (hij : i < j) :
    ∃ P M N : List Dart, l = (P ++ [a]) ++ (M ++ [b]) ++ N ∧
      P.length = i ∧ (P ++ [a] ++ M).length = j := by
  have hi : i < l.length := List.getElem?_eq_some_iff.mp ha |>.choose
  have hj : j < l.length := List.getElem?_eq_some_iff.mp hb |>.choose
  let P := l.take i
  let M := (l.drop (i+1)).take (j-(i+1))
  let N := l.drop (j+1)
  have ha' : l[i] = a := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans ha)
  have hb' : l[j] = b := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hb)
  have hL : l = P ++ a :: l.drop (i+1) := by
    conv_lhs => rw [← List.take_append_drop i l]
    rw [List.drop_eq_getElem_cons hi,ha']
  have hk : j-(i+1) < (l.drop (i+1)).length := by simp; omega
  have hₖ : (l.drop (i+1))[j-(i+1)] = b := by
    rw [List.getElem_drop]
    simp only [show i+1+(j-(i+1)) = j by omega,hb']
  have hR : l.drop (i+1) = M ++ b :: N := by
    conv_lhs => rw [← List.take_append_drop (j-(i+1)) (l.drop (i+1))]
    rw [List.drop_eq_getElem_cons hk,hₖ,List.drop_drop,show i+1+(j-(i+1)+1)=j+1 by omega]
  refine ⟨P,M,N,?_,by simp [P, Nat.min_eq_left hi.le],?_⟩
  · calc
      l = P ++ a :: l.drop (i+1) := hL
      _ = P ++ a :: (M ++ b :: N) := by rw [hR]
      _ = _ := by simp [List.append_assoc]
  · have hPm : P.length = i := by simp [P,Nat.min_eq_left hi.le]
    have hMm : M.length = j-(i+1) := by
      simp only [M,List.length_take,List.length_drop]
      rw [Nat.min_eq_left (by omega)]
    simp only [List.length_append,List.length_singleton,hPm,hMm]
    omega

/-- The first erased arrivals against the two actual arms, once ordered
in the route traversal, cut the two original terminal paths at
well-defined occurrences. -/
theorem exists_ordered_rootedClosingPieces {inside : Finset Vertex} (ω : Config)
    (route tagged : CutStub inside) (tag hit : Dart)
    (hhit : hit ∈ tagged.trace ω) (hb : hit.bond = tag.bond)
    (dis : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (tagged.trace ω)))
    (a b : Arrival)
    (ha : contactWith ((traceBeforeTag tagged ω tag).map Dart.head).toFinset
      (indexedArrivals (route.trace ω).dropLast) = some a)
    (hb' : contactWith ((traceBeforeTag (reverseStub tagged ω) ω tag).map Dart.head).toFinset
      (indexedArrivals (route.trace ω).dropLast) = some b)
    (horder : a.time < b.time) (hnt : b.site ≠ hit.tail) (hnh : b.site ≠ hit.head) :
    ∃ D : RootedClosingPieces ω route tagged hit,
      D.routeFirst = a.dart ∧ D.routeSecond = b.dart ∧
      a.time = D.routeBefore.length+1 ∧
      b.time = (D.routeBefore ++ [D.routeFirst] ++ D.routeBetween).length+1 := by
  obtain ⟨pre,post,hs,_⟩ := List.eq_append_cons_of_mem hhit
  have haSite : a.site ∈ (traceBeforeTag tagged ω tag).map Dart.head := by
    have h := List.find?_some ha
    simpa only [decide_eq_true_eq,List.mem_toFinset] using h
  rw [traceBeforeTag_split_bond ω tagged tag hit pre post hs hb] at haSite
  obtain ⟨u,hu,heu⟩ := List.mem_map.mp haSite
  have hbSite : b.site ∈ (traceBeforeTag (reverseStub tagged ω) ω tag).map Dart.head := by
    have h := List.find?_some hb'
    simpa only [decide_eq_true_eq,List.mem_toFinset] using h
  obtain ⟨v,hv,hev⟩ :=
    exists_forward_secondArm_arrival ω tagged tag hit pre post hs hb hbSite hnt hnh
  obtain ⟨A,S,hPS,_⟩ := List.eq_append_cons_of_mem hu
  obtain ⟨T,E,hTE,_⟩ := List.eq_append_cons_of_mem (List.mem_of_mem_dropLast hv)
  have hE : E ≠ [] := by
    intro he
    rw [hTE,he,show T ++ v :: ([] : List Dart) = T ++ [v] by rfl,List.dropLast_concat] at hv
    have hn := tagged.trace_bond_nodup ω
    rw [hs,hTE,he,List.map_append,List.nodup_append] at hn
    have h := hn.2.1
    simp only [List.map_cons,List.map_append,List.map_singleton,List.nodup_cons,List.mem_append,
      List.mem_singleton,not_or,List.nodup_append] at h
    exact h.2.2.2 _ (List.mem_map_of_mem hv) _ (by simp) rfl
  have haRead := (eraseCutTrace_sublist route ω).subset (List.mem_of_find?_eq_some ha)
  have hbRead := (eraseCutTrace_sublist route ω).subset (List.mem_of_find?_eq_some hb')
  obtain ⟨i,hi,hai⟩ := arrival_index haRead
  obtain ⟨j,hj,hbj⟩ := arrival_index hbRead
  have hlt : i < j := by omega
  have hjL : j < (route.trace ω).dropLast.length := (List.getElem?_eq_some_iff.mp hbj).choose
  have hiL : i < (route.trace ω).dropLast.length := hlt.trans hjL
  have hai' : (route.trace ω)[i]? = some a.dart := by
    rw [List.getElem?_eq_getElem (hiL.trans_le (by rw [List.length_dropLast]; omega)),
      ← List.getElem_dropLast (h := hiL),← List.getElem?_eq_getElem hiL]
    exact hai
  have hbj' : (route.trace ω)[j]? = some b.dart := by
    rw [List.getElem?_eq_getElem (hjL.trans_le (by rw [List.length_dropLast]; omega)),
      ← List.getElem_dropLast (h := hjL),← List.getElem?_eq_getElem hjL]
    exact hbj
  obtain ⟨P,M,N,hR,hP,hM⟩ := ordered_split_getElem hai' hbj' hlt
  have hN : N ≠ [] := by
    intro h
    rw [List.length_dropLast,hR,h] at hjL
    simp only [List.length_append,List.length_singleton,List.length_nil,add_zero] at hjL hM
    omega
  have hT : tagged.trace ω = (A ++ [u]) ++ ((S ++ hit :: T) ++ [v]) ++ E := by
    rw [hs,hPS,hTE]
    simp [List.append_assoc]
  let D : RootedClosingPieces ω route tagged hit :=
    ⟨P,M,N,A,S ++ hit :: T,E,a.dart,b.dart,u,v,hR,hT,hN,hE,heu.symm,hev.symm,by simp,dis⟩
  exact ⟨D,rfl,rfl,hi.trans (congrArg (·+1) hP.symm),hj.trans (congrArg (·+1) hM.symm)⟩

end Lorentz.Surgery
