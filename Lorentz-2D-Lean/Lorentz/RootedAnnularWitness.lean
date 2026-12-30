module

public import Lorentz.RootedAnnularLong

@[expose] public section

namespace Lorentz

open Geometry Surgery Function
open scoped Classical

/-- Geometry supplied by a counted, left-to-right route in the
selected gap. The winding tests are at the two actual arm points and
the two tag endpoints. -/
structure RootedAnnularRouteEvidence {i : ℕ} {ω : Config}
    (A : RootedAnnularArms (i+1) ω) (route : CutStub (square 0 (2^(i+1)-1))) where
  last : Dart
  last_eq : (route.trace ω).getLast? = some last
  closing : List Dart
  closure : EdgeWalk last.head closing route.dart.tail
  closure_outside : ∀ d ∈ closing, d.head ∉ square 0 (2^(i+1)-1) ∧ d.tail ∉ square 0 (2^(i+1)-1)
  left_parity : let loop := ((eraseCutTrace route ω).map Arrival.dart ++ [last]) ++ closing
    contourParity loop A.referenceLeft ≠ contourParity loop ((⟨0,.east⟩ : Dart).tail)
  right_parity : let loop := ((eraseCutTrace route ω).map Arrival.dart ++ [last]) ++ closing
    contourParity loop A.referenceRight ≠ contourParity loop ((⟨0,.east⟩ : Dart).head)
  outside_middle : ∀ a ∈ eraseCutTrace route ω, a.site ∉ square 0 (2^i-1)
  near_left : |(route.dart.tail.1 : ℝ) / (2 : ℝ)^(i+1) -
    Exposure.entranceGapCoordinate A.gap| ≤ 101 / 5000 + ((2 : ℝ)^(i+1))⁻¹
  near_right : |((reverseStub route ω).dart.tail.1 : ℝ) / (2 : ℝ)^(i+1) -
    Exposure.entranceGapCoordinate A.gap| ≤ 101 / 5000 + ((2 : ℝ)^(i+1))⁻¹

/-- A physical output with the data needed by the finite-energy count.
In particular the left-oriented output start identifies the old route. -/
structure RootedAnnularWitness (i : ℕ) (old : Config)
    (route : CutStub (square 0 (2^(i+1)-1))) (gap : Fin 9) where
  output : Config
  record : TwoSwitchRecord (square 0 (2^(i+1)-1))
  cert : TwoSwitchCertificate record old output
    (cycleSites output (⟨0,.east⟩ : Dart)) (some (⟨0,.east⟩ : Dart))
  left_eq : record.left = route
  gap_eq : record.gap = gap.val
  first_outer : cert.firstArrival.site ∈ square 0 (2^(i+1)-1)
  second_outer : cert.secondArrival.site ∈ square 0 (2^(i+1)-1)
  first_annulus : cert.firstArrival.site ∉ square 0 (2^i-1)
  second_annulus : cert.secondArrival.site ∉ square 0 (2^i-1)
  first : Dart
  rest : List Dart
  follows_closed : TraceSegment.follows output ((first :: rest) ++ [first])
  confined : ∀ d ∈ first :: rest, d.head ∈ square 0 (2^(i+1)-1) ∧ d.tail ∈ square 0 (2^(i+1)-1)
  contains_tag : ∃ d ∈ first :: rest, d.bond = (⟨0,.east⟩ : Dart).bond
  left_long : LocalCounts.spanTest (squarePoints 0 (2^(i+1))) ((2 : ℝ)^(i+1) / 100) (record.left.trace output)
  right_long : LocalCounts.spanTest (squarePoints 0 (2^(i+1))) ((2 : ℝ)^(i+1) / 100) (record.right.trace output)

private theorem distinct_arm_contact_sites {inside : Finset Vertex} {ω : Config}
    (route tagged : CutStub inside) (tag hit : Dart) (hhit : hit ∈ tagged.trace ω)
    (hbond : hit.bond = tag.bond)
    (hdis : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (tagged.trace ω)))
    (a b : Arrival) (ha : a ∈ eraseCutTrace route ω)
    (hA : a.site ∈ (traceBeforeTag tagged ω tag).map Dart.head)
    (hB : b.site ∈ (traceBeforeTag (reverseStub tagged ω) ω tag).map Dart.head)
    (hnt : b.site ≠ hit.tail) (hnh : b.site ≠ hit.head) : a.site ≠ b.site := by
  obtain ⟨pre,post,hs,_⟩ := List.eq_append_cons_of_mem hhit
  have hpre : ∀ d ∈ pre, d.bond ≠ tag.bond := by
    have hn := tagged.trace_bond_nodup ω
    rw [hs,List.map_append,List.nodup_append] at hn
    intro d hd he
    exact hn.2.2 _ (List.mem_map_of_mem hd) _ (by simp) (he.trans hbond.symm)
  rw [traceBeforeTag_of_split tagged ω tag hit pre post hs hbond hpre] at hA
  obtain ⟨u,hu,heu⟩ := List.mem_map.mp hA
  obtain ⟨v,hv,hev⟩ :=
    exists_forward_secondArm_arrival ω tagged tag hit pre post hs hbond hB hnt hnh
  have hu' : u ∈ (tagged.trace ω).dropLast := by
    rw [hs,List.dropLast_append_cons]
    exact List.mem_append_left _ hu
  have hv' : v ∈ (tagged.trace ω).dropLast := by
    obtain ⟨d,r,hr⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (List.mem_of_mem_dropLast hv))
    rw [hs,hr,List.dropLast_append_cons,List.dropLast_cons_cons]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (hr ▸ hv))
  obtain ⟨K⟩ := exists_terminalContactCut ω tagged u hu'
  obtain ⟨L⟩ := exists_terminalContactCut ω route a.dart (arrivals_mem_dart ((eraseCutTrace_sublist _ _).subset ha))
  intro eq
  have he := contact_unique_left_arrival ω _ _ u a.dart v (List.mem_of_mem_dropLast hu') K.arrivals.2
    (List.mem_of_mem_dropLast L.arrivals.1) L.arrivals.2 (List.mem_of_mem_dropLast hv') heu
    ((hev.trans eq.symm).trans heu.symm) (tagged.trace_bond_nodup ω) hdis.symm
  have hn := tagged.trace_bond_nodup ω
  rw [hs,List.map_append,List.nodup_append] at hn
  exact hn.2.2 _ (List.mem_map_of_mem hu) _
    (List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_of_mem_dropLast hv))) (congrArg Dart.bond he.symm)

private theorem arrival_same_time {l : List Dart} {a b : Arrival}
    (ha : a ∈ indexedArrivals l) (hb : b ∈ indexedArrivals l) (h : a.time = b.time) : a = b := by
  unfold indexedArrivals at ha hb
  obtain ⟨⟨x,i⟩,hi,rfl⟩ := List.mem_map.mp ha
  obtain ⟨⟨y,j⟩,hj,rfl⟩ := List.mem_map.mp hb
  change i+1 = j+1 at h
  have hij : i = j := by omega
  subst j
  have hEq := Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp hi).symm.trans
    (List.mk_mem_zipIdx_iff_getElem?.mp hj))
  subst y
  rfl

private theorem rootedAnnularWitness_ordered {i : ℕ} (hi : 1 ≤ i) (hi' : 7 ≤ i+1)
    {ω : Config} {route tagged : CutStub (square 0 (2^(i+1)-1))} {hit : Dart} (gap : Fin 9) (role : Bool)
    (hhit : hit ∈ tagged.trace ω) (hbond : hit.bond = (⟨0,.east⟩ : Dart).bond)
    (hdis : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (tagged.trace ω)))
    (a b : Arrival)
    (ha : contactWith ((traceBeforeTag tagged ω (⟨0,.east⟩ : Dart)).map Dart.head).toFinset
      (indexedArrivals (route.trace ω).dropLast) = some a)
    (hb : contactWith ((traceBeforeTag (reverseStub tagged ω) ω (⟨0,.east⟩ : Dart)).map Dart.head).toFinset
      (indexedArrivals (route.trace ω).dropLast) = some b)
    (hord : a.time < b.time) (hxy : a.site ≠ b.site)
    (hx : a.site ∉ square 0 (2^i-1)) (hy : b.site ∉ square 0 (2^i-1))
    (hlt : b.site ≠ hit.tail) (hlh : b.site ≠ hit.head) (hex : ω ∈ rootedExitEvent i)
    (hl : |(route.dart.tail.1 : ℝ) / (2 : ℝ)^(i+1) - Exposure.entranceGapCoordinate gap| ≤
      101 / 5000 + ((2 : ℝ)^(i+1))⁻¹)
    (hr : |((reverseStub route ω).dart.tail.1 : ℝ) / (2 : ℝ)^(i+1) - Exposure.entranceGapCoordinate gap| ≤
      101 / 5000 + ((2 : ℝ)^(i+1))⁻¹)
    (htl : (1 : ℝ) / 25 ≤ |(tagged.dart.tail.1 : ℝ) / (2 : ℝ)^(i+1) -
      Exposure.entranceGapCoordinate gap|)
    (htr : (1 : ℝ) / 25 ≤ |((reverseStub tagged ω).dart.tail.1 : ℝ) / (2 : ℝ)^(i+1) -
      Exposure.entranceGapCoordinate gap|) :
    Nonempty (RootedAnnularWitness i ω route gap) := by
  let tag : Dart := ⟨0,.east⟩
  obtain ⟨D,hD₁,hD₂,ht₁,ht₂⟩ :=
    exists_ordered_rootedClosingPieces ω route tagged tag hit hhit hbond hdis a b ha hb hord hlt hlh
  have haD : D.firstRecord = a := by cases a; simp_all [RootedClosingPieces.firstRecord]
  have hbD : D.secondRecord = b := by cases b; simp_all [RootedClosingPieces.secondRecord]
  have hFirst : contactWith (terminalSites tagged ω) (indexedArrivals (route.trace ω).dropLast) =
      some D.firstRecord := by
    rw [terminalSites_eq_armSites_union ω tagged tag hit hhit hbond,haD]
    exact firstContact_union_of_order ha hb hord
  have hx' : D.routeFirst.head ∉ square 0 (2^i-1) := by rw [hD₁]; exact hx
  have hy' : D.routeSecond.head ∉ square 0 (2^i-1) := by rw [hD₂]; exact hy
  have hd : D.routeFirst.head ≠ D.routeSecond.head := by rw [hD₁,hD₂]; exact hxy
  obtain ⟨out,cert,hc₁,hc₂,_,hL,hR,first,rest,hf,hbox,hm⟩ :=
    D.annular_certificate hi gap.val role hbond hx' hy' hd hex hFirst (hbD.symm ▸ hb)
  have hLong := D.leftovers_long hi' gap hL hR hl hr htl htr
  have haI := (eraseCutTrace_sublist route ω).subset (List.mem_of_find?_eq_some ha)
  have hbI := (eraseCutTrace_sublist route ω).subset (List.mem_of_find?_eq_some hb)
  have h1 : cert.firstArrival.site = a.site := by rw [hc₁,haD]
  have h2 : cert.secondArrival.site = b.site := by rw [hc₂,hbD]
  refine ⟨⟨out,_,cert,rfl,rfl,?_,?_,?_,?_,first,rest,hf,hbox,hm,hLong.1,hLong.2⟩⟩
  · rw [h1]
    exact terminal_dropLast_head_inside route ω (arrivals_mem_dart haI)
  · rw [h2]
    exact terminal_dropLast_head_inside route ω (arrivals_mem_dart hbI)
  · rwa [h1]
  · rwa [h2]

theorem rootedAnnularWitness_of_route {i : ℕ} (hi : 7 ≤ i+1) {ω : Config}
    (A : RootedAnnularArms (i+1) ω) (route : CutStub (square 0 (2^(i+1)-1)))
    (G : RootedAnnularRouteEvidence A route) (hex : ω ∈ rootedExitEvent i) :
    Nonempty (RootedAnnularWitness i ω route A.gap) := by
  let tag : Dart := ⟨0,.east⟩
  have hi₁ : 1 ≤ i := by omega
  have ht : tag.tail ∈ square 0 (2^i-1) := square_mono 0 (by
    have h : (2:ℕ)^1 ≤ 2^i := Nat.pow_le_pow_right (by decide) hi₁
    omega) (by decide : (0 : Vertex) ∈ square 0 1)
  have hh : tag.head ∈ square 0 (2^i-1) := square_mono 0 (by
    have h : (2:ℕ)^1 ≤ 2^i := Nat.pow_le_pow_right (by decide) hi₁
    omega) (by decide : (⟨0,.east⟩ : Dart).head ∈ square 0 1)
  have hrHit : tag.reverse ∈ A.right.trace ω := by
    change tag.reverse ∈ (reverseStub A.left ω).trace ω
    rw [reverseStub_trace]
    exact List.mem_map_of_mem (List.mem_reverse.mpr A.tag_mem)
  obtain ⟨a,ha⟩ :=
    firstContact_of_annular_parity ω route A.left tag tag G.last A.tag_mem rfl G.last_eq
      G.closing G.closure G.closure_outside A.referenceLeft_mem G.left_parity
  obtain ⟨b,hb⟩ :=
    firstContact_of_annular_parity ω route A.right tag tag.reverse G.last hrHit tag.bond_reverse
      G.last_eq G.closing G.closure G.closure_outside A.referenceRight_mem G.right_parity
  have ha' : a ∈ eraseCutTrace route ω := List.mem_of_find?_eq_some ha
  have hb' : b ∈ eraseCutTrace route ω := List.mem_of_find?_eq_some hb
  have hx := G.outside_middle a ha'
  have hy := G.outside_middle b hb'
  have hdis := A.route_support_disjoint route (G.near_left.trans_lt (by
    have hN' : (128 : ℝ) ≤ (2 : ℝ)^(i+1) := by
      have h : (128 : ℕ) ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
      exact_mod_cast h
    have hInv : ((2 : ℝ)^(i+1))⁻¹ ≤ (128 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hN'
    linarith))
  have haS : a.site ∈ (traceBeforeTag A.left ω tag).map Dart.head := by
    simpa only [decide_eq_true_eq,List.mem_toFinset] using List.find?_some ha
  have hbS : b.site ∈ (traceBeforeTag A.right ω tag).map Dart.head := by
    simpa only [decide_eq_true_eq,List.mem_toFinset] using List.find?_some hb
  have hxy := distinct_arm_contact_sites route A.left tag tag A.tag_mem rfl hdis
    a b ha' haS hbS (fun h => hy (h.symm ▸ ht)) (fun h => hy (h.symm ▸ hh))
  have htne : a.time ≠ b.time := by
    intro ht'
    exact hxy (congrArg Arrival.site (arrival_same_time
      ((eraseCutTrace_sublist route ω).subset ha') ((eraseCutTrace_sublist route ω).subset hb') ht'))
  have hfL := A.gap_avoids 0
  have hfR := A.gap_avoids 1
  rcases lt_or_gt_of_ne htne with hord | hord
  · exact rootedAnnularWitness_ordered hi₁ hi A.gap true A.tag_mem rfl hdis a b ha hb hord hxy hx hy
      (fun h => hy (h.symm ▸ ht)) (fun h => hy (h.symm ▸ hh)) hex G.near_left G.near_right hfL hfR
  · have hrev : reverseStub A.right ω = A.left := reverseStub_involution A.left ω
    have hdis' : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (A.right.trace ω)) := by
      change Disjoint _ (TraceSegment.support ((reverseStub A.left ω).trace ω))
      rwa [reverseStub_support]
    have ha'' : contactWith ((traceBeforeTag (reverseStub A.right ω) ω tag).map Dart.head).toFinset
        (indexedArrivals (route.trace ω).dropLast) = some a := by rwa [hrev]
    exact rootedAnnularWitness_ordered hi₁ hi A.gap false hrHit tag.bond_reverse hdis' b a hb ha'' hord
      hxy.symm hy hx (fun h => hx (h.symm ▸ hh)) (fun h => hx (h.symm ▸ ht)) hex G.near_left
      G.near_right hfR (by rw [hrev]; exact hfL)

end Lorentz
