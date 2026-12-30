module

public import Lorentz.RootedAnnularLeftovers
public import Lorentz.RetentionSharedPassage
public import Lorentz.UniqueRay

@[expose] public section

namespace Lorentz.Surgery

open Geometry Function
open scoped Classical

private theorem orbit_nat_apply (ω : Config) (d : Dart) (n : ℕ) :
    orbit ω d n = (successor ω)^[n] d := by
  simp only [orbit,zpow_natCast,Equiv.Perm.coe_pow]

/-- The decoder's sites are the physical cycle sites, independently
of its starting occurrence and orientation. -/
theorem cycleSites_mem_iff_signed_tail {ω : Config} {tag : Dart} (hp : Periodic ω tag)
    {x : Vertex} : x ∈ cycleSites ω tag ↔ ∃ i : ℤ, (orbit ω tag i).tail = x := by
  rw [cycleSites,Finset.mem_image]
  constructor
  · rintro ⟨n,_,rfl⟩
    exact ⟨(n:ℤ)+1,by rw [← orbit_head_geometry,orbit_nat_apply]⟩
  · rintro ⟨i,hi⟩
    obtain ⟨n,hn⟩ := periodic_signed_reaches_forward hp (i-1)
    obtain ⟨m,hm,hret⟩ := hp
    have hperiod : IsPeriodicPt (successor ω) m tag := hret
    let M := minimalPeriod (successor ω) tag
    have hM := hperiod.minimalPeriod_pos hm
    refine ⟨n % M,Finset.mem_range.mpr (Nat.mod_lt _ hM),?_⟩
    rw [iterate_mod_minimalPeriod_eq,hn,orbit_head_geometry,sub_add_cancel,hi]

private theorem cycleSites_iterate (ω : Config) (d : Dart) (i : ℤ) (hd : Periodic ω d) :
    cycleSites ω (orbit ω d i) = cycleSites ω d := by
  have ho : Periodic ω (orbit ω d i) := (UniqueRay.periodic_orbit_iff ω d i).mpr hd
  ext x
  rw [cycleSites_mem_iff_signed_tail ho,cycleSites_mem_iff_signed_tail hd]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k+i,by simpa [orbit_shift_geometry] using hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨k-i,by simpa [orbit_shift_geometry,sub_add_cancel] using hk⟩

theorem cycleSites_reverse (ω : Config) (d : Dart) (hd : Periodic ω d) :
    cycleSites ω d.reverse = cycleSites ω d := by
  ext x
  rw [cycleSites_mem_iff_signed_tail ((periodic_reverse ω d).mpr hd),cycleSites_mem_iff_signed_tail hd]
  constructor
  · rintro ⟨i,hi⟩
    have hr := reverse_visit_vertex ω d (1-i)
    rw [sub_sub_cancel] at hr
    exact ⟨1-i,hr.symm.trans hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨1-i,(reverse_visit_vertex ω d i).trans hi⟩

theorem cycleSites_eq_of_tagged_closed_trace (ω : Config) (tag first : Dart) (rest : List Dart)
    (hf : TraceSegment.follows ω ((first :: rest) ++ [first]))
    (ht : ∃ d ∈ first :: rest, d.bond = tag.bond) :
    cycleSites ω tag = ((first :: rest).map Dart.head).toFinset := by
  obtain ⟨d,hd,hbond⟩ := ht
  have hp : Periodic ω first := periodic_of_closed_trace ω first first rest hf ⟨first,by simp,rfl⟩
  have hper : Periodic ω d := periodic_of_closed_trace ω first d rest hf ⟨d,hd,rfl⟩
  obtain ⟨n,hn,he⟩ := List.getElem_of_mem hd
  have heq := follows_getElem_iterate ω first _ (by simp : ((first :: rest) ++ [first]).head? = some first)
    hf n (lt_of_lt_of_le hn (by simp))
  rw [List.getElem_append_left hn,he,← orbit_nat_apply] at heq
  have hsites : cycleSites ω d = cycleSites ω first := heq.symm ▸ cycleSites_iterate ω first n hp
  have htag : cycleSites ω tag = cycleSites ω d := by
    rcases (Dart.bond_eq_iff _ _).mp hbond with h | h
    · rw [h]
    · have hr : tag = d.reverse := by rw [h,Dart.reverse_reverse]
      rw [hr,cycleSites_reverse ω d hper]
  rw [htag,hsites,cycleSites_eq_of_closed_trace ω first rest hf]

theorem follows_heads_dropLast_eq_tails_tail {ω : Config} {l : List Dart}
    (h : TraceSegment.follows ω l) :
    l.dropLast.map Dart.head = l.tail.map Dart.tail := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      change (a :: b :: l).IsChain (fun e f => successor ω e = f) at h
      rw [List.isChain_cons_cons] at h
      have hhead : a.head = b.tail := by rw [← h.1,successor_tail]
      simp only [List.dropLast_cons_cons,List.map_cons,List.tail_cons,hhead,ih h.2]

private theorem traceBeforeTag_split_actual {inside : Finset Vertex} (ω : Config)
    (stub : CutStub inside) (tag hit : Dart) (pre post : List Dart)
    (hs : stub.trace ω = pre ++ hit :: post) (hb : hit.bond = tag.bond) :
    traceBeforeTag stub ω tag = pre := by
  apply traceBeforeTag_of_split stub ω tag hit pre post hs hb
  have hn := stub.trace_bond_nodup ω
  rw [hs,List.map_append,List.nodup_append] at hn
  intro d hd he
  exact hn.2.2 _ (List.mem_map_of_mem hd) hit.bond (by simp) (he.trans hb.symm)

theorem secondArmSites_eq_postTag_heads {inside : Finset Vertex} (ω : Config) (stub : CutStub inside)
    (tag hit : Dart) (pre post : List Dart) (hs : stub.trace ω = pre ++ hit :: post)
    (hb : hit.bond = tag.bond) :
    ((traceBeforeTag (reverseStub stub ω) ω tag).map Dart.head).toFinset =
      ((hit :: post).dropLast.map Dart.head).toFinset := by
  have hs' : (reverseStub stub ω).trace ω =
      post.reverse.map Dart.reverse ++ hit.reverse :: pre.reverse.map Dart.reverse := by
    rw [reverseStub_trace,hs,List.reverse_append,List.reverse_cons,List.map_append,
      List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
  have hf : TraceSegment.follows ω (hit :: post) := by
    have h := stub.trace_follows ω
    rw [hs] at h
    exact (List.isChain_append.mp h).2.1
  rw [traceBeforeTag_split_actual ω (reverseStub stub ω) tag hit.reverse _ _ hs'
    (hit.bond_reverse.trans hb), follows_heads_dropLast_eq_tails_tail hf]
  simp [List.map_map,Function.comp_def,Dart.head_reverse]

theorem terminalSites_eq_armSites_union {inside : Finset Vertex} (ω : Config)
    (stub : CutStub inside) (tag hit : Dart) (hhit : hit ∈ stub.trace ω) (hb : hit.bond = tag.bond) :
    terminalSites stub ω =
      ((traceBeforeTag stub ω tag).map Dart.head).toFinset ∪
      ((traceBeforeTag (reverseStub stub ω) ω tag).map Dart.head).toFinset := by
  obtain ⟨pre,post,hs,_⟩ := List.eq_append_cons_of_mem hhit
  rw [traceBeforeTag_split_actual ω stub tag hit pre post hs hb,
    secondArmSites_eq_postTag_heads ω stub tag hit pre post hs hb,terminalSites,hs,
    List.dropLast_append_cons,List.map_append,List.toFinset_append]

private theorem indexedArrivals_pairwise_time (L : List Dart) :
    (indexedArrivals L).Pairwise (fun a b => a.time < b.time) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hlt
  simp only [indexedArrivals,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
  omega

private theorem find_union_of_order {S T : Finset Vertex} {L : List Arrival} {a b : Arrival}
    (horder : L.Pairwise (fun a b => a.time < b.time))
    (ha : L.find? (fun p => decide (p.site ∈ S)) = some a)
    (hb : L.find? (fun p => decide (p.site ∈ T)) = some b) (hlt : a.time < b.time) :
    L.find? (fun p => decide (p.site ∈ S ∪ T)) = some a := by
  induction L with
  | nil => cases ha
  | cons d L ih =>
    by_cases hS : d.site ∈ S
    · have he : d = a := by simpa [List.find?_cons,hS] using ha
      have hU : decide (d.site ∈ S ∪ T) = true := decide_eq_true (Finset.mem_union_left _ hS)
      rw [List.find?_cons,hU,he]
    · by_cases hT : d.site ∈ T
      · have he : d = b := by simpa [List.find?_cons,hT] using hb
        have ha' : L.find? (fun p => decide (p.site ∈ S)) = some a := by simpa [List.find?_cons,hS] using ha
        have hf := (List.pairwise_cons.mp horder).1 a (List.mem_of_find?_eq_some ha')
        exact (lt_asymm hlt (he ▸ hf)).elim
      · have hU : decide (d.site ∈ S ∪ T) = false := decide_eq_false (by simp [hS,hT])
        have ha' : L.find? (fun p => decide (p.site ∈ S)) = some a := by simpa [List.find?_cons,hS] using ha
        have hb' : L.find? (fun p => decide (p.site ∈ T)) = some b := by simpa [List.find?_cons,hT] using hb
        simpa only [List.find?_cons,hU] using ih (List.pairwise_cons.mp horder).2 ha' hb'

theorem firstContact_union_of_order {S T : Finset Vertex} {L : List Dart} {a b : Arrival}
    (ha : contactWith S (indexedArrivals L) = some a)
    (hb : contactWith T (indexedArrivals L) = some b) (hlt : a.time < b.time) :
    contactWith (S ∪ T) (indexedArrivals L) = some a :=
  find_union_of_order (List.Pairwise.sublist (erase_sublist Arrival.site _) (indexedArrivals_pairwise_time L)) ha hb hlt

/-- Transport the strict-prefix argument to an explicit replay of the
second arm. The replay is a list ending just before the tag. -/
def ContactPrefix.of_dart_splices {oldSites newSites : Finset Vertex}
    (pre oldAfter newAfter : List Dart) (a : Dart)
    (hbefore : ∀ d ∈ pre, d.head ≠ a.head)
    (hafter : ∀ d ∈ oldAfter, d.head ≠ a.head)
    (hfirst : contactWith oldSites (indexedArrivals (pre ++ a :: oldAfter)) =
      some ⟨a,pre.length+1⟩)
    (hnew : a.head ∈ newSites)
    (hnewSites : ∀ x ∈ newSites, x ∈ oldSites ∨ x ∈ oldAfter.map Dart.head)
    (hreplace : ∀ d ∈ newAfter, d.head ≠ a.head ∧
      (d.head ∈ oldSites ∨ d.head ∈ oldAfter.map Dart.head)) :
    ContactPrefix newSites (indexedArrivals (pre ++ a :: newAfter)) ⟨a,pre.length+1⟩ := by
  rw [indexedArrivals_split] at hfirst ⊢
  apply ContactPrefix.of_firstContact_changed_target _ _ _ _ ?_ ?_ hfirst hnew ?_ ?_
  · rintro hm
    obtain ⟨d,hd,he⟩ := List.mem_map.mp hm
    exact hbefore _ (arrivals_mem_dart hd) he
  · rintro hm
    obtain ⟨d,hd,he⟩ := List.mem_map.mp hm
    exact hafter _ (arrivalsFrom_mem_dart hd) he
  · intro x hx
    rcases hnewSites x hx with h | h
    · exact Or.inl h
    · obtain ⟨d,hd,he⟩ := List.mem_map.mp h
      have hd' : d ∈ (arrivalsFrom (pre.length+1) oldAfter).map Arrival.dart := by
        rwa [arrivalsFrom_map_dart]
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd'
      exact Or.inr ⟨v,hv,he⟩
  · intro d hd
    obtain ⟨hn,hh⟩ := hreplace d.dart (arrivalsFrom_mem_dart hd)
    refine ⟨hn,?_⟩
    rcases hh with h | h
    · exact Or.inl h
    · obtain ⟨v,hv,he⟩ := List.mem_map.mp h
      have hv' : v ∈ (arrivalsFrom (pre.length+1) oldAfter).map Arrival.dart := by
        rwa [arrivalsFrom_map_dart]
      obtain ⟨arr,harr,rfl⟩ := List.mem_map.mp hv'
      exact Or.inr ⟨arr,harr,he⟩

end Lorentz.Surgery
