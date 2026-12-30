module

public import Lorentz.TaggedArcInverse
public import Lorentz.SupportingMultiplicity

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.Surgery

/-- The two tagged bonds split a followed arc into its protected exterior
pieces and the two pieces incident to the selected switch. -/
structure TaggedArcSplit (ω : Config) (arc : List Dart) (tagFirst tagSecond contact : Dart) where
  lead : List Dart
  before : List Dart
  after : List Dart
  tail : List Dart
  split : arc = lead ++ (tagFirst :: before) ++ [contact] ++
    (successor ω contact :: after) ++ tagSecond :: tail

def TaggedArcSplit.middle {ω : Config} {arc : List Dart} {tagFirst tagSecond contact : Dart}
    (s : TaggedArcSplit ω arc tagFirst tagSecond contact) : List Dart :=
  (tagFirst :: s.before) ++ [contact] ++ (successor ω contact :: s.after)

noncomputable def TaggedArcSplit.sites {ω : Config} {arc : List Dart} {tagFirst tagSecond contact : Dart}
    (s : TaggedArcSplit ω arc tagFirst tagSecond contact) : Finset Vertex :=
  (s.middle.map Dart.head).toFinset

private theorem bond_ne_of_split {l pre post : List Dart} (d : Dart)
    (h : l = pre ++ d :: post) (hn : (l.map Dart.bond).Nodup)
    (a : Dart) (ha : a ∈ pre ∨ a ∈ post) : a.bond ≠ d.bond := by
  rw [h, List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at hn
  rcases ha with ha | ha
  · exact hn.2.2 a.bond (List.mem_map_of_mem ha) d.bond (by simp)
  · intro he
    exact hn.2.1.1 (he ▸ List.mem_map_of_mem ha)

private theorem follows_tail_of_mem_after {ω : Config} {first d : Dart} {rest : List Dart}
    (h : TraceSegment.follows ω (first :: rest)) (hd : d ∈ rest) :
    ∃ a ∈ (first :: rest).dropLast, a.head = d.tail := by
  obtain ⟨j, hj, hd'⟩ := List.getElem_of_mem hd
  have hnext : j+1 < (first :: rest).length := by simp only [List.length_cons]; omega
  have hpre : j < (first :: rest).dropLast.length := by simp only [List.length_dropLast, List.length_cons]; omega
  have he := List.isChain_iff_getElem.mp h j hnext
  have hn : (first :: rest)[j+1] = d := by simpa using hd'
  rw [hn] at he
  refine ⟨(first :: rest)[j]'(by omega), ?_, ?_⟩
  · simpa only [List.getElem_dropLast] using List.getElem_mem (l := (first :: rest).dropLast) hpre
  · rw [← he, successor_tail]

private theorem TaggedArcSplit.middle_follows {ω : Config} {arc : List Dart} {tagFirst tagSecond contact : Dart}
    (s : TaggedArcSplit ω arc tagFirst tagSecond contact) (h : TraceSegment.follows ω arc) :
    TraceSegment.follows ω s.middle := by
  have he : arc = s.lead ++ (s.middle ++ tagSecond :: s.tail) := by
    simpa [TaggedArcSplit.middle, List.append_assoc] using s.split
  rw [he] at h
  exact (List.isChain_append.mp (List.isChain_append.mp h).2.1).1

private theorem TaggedArcSplit.tail_mem_sites {ω : Config} {arc : List Dart}
    {tagFirst tagSecond contact : Dart}
    (s : TaggedArcSplit ω arc tagFirst tagSecond contact) (h : TraceSegment.follows ω arc)
    (d : Dart) (hd : d ∈ s.before ∨ d = contact) : d.tail ∈ s.sites := by
  let rest := s.before ++ [contact] ++ (successor ω contact :: s.after)
  have he : s.middle = tagFirst :: rest := rfl
  obtain ⟨a, ha, htail⟩ := follows_tail_of_mem_after (he ▸ s.middle_follows h)
    (show d ∈ rest from by simp [rest, hd.elim Or.inl (fun h ↦ Or.inr (Or.inl h))])
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, he.symm ▸ List.mem_of_mem_dropLast ha, htail⟩)

/-- Terminal traces after the supporting switch, stopping at the original
two tags. These lists keep only the old supporting return suffix and the
parts of the marked arc between the two tags. -/
theorem tagged_arc_switch_prefixes {inside : Finset Vertex}
    (ret arc : CutStub inside) (ω : Config) (a b tagFirst tagSecond : Dart)
    (retPre retPost : List Dart)
    (hret : ret.trace ω = retPre ++ a :: successor ω a :: retPost)
    (split : TaggedArcSplit ω (arc.trace ω) tagFirst tagSecond b)
    (hh : a.head = b.head)
    (hdis : Disjoint (TraceSegment.support (ret.trace ω)) (TraceSegment.support (arc.trace ω))) :
    let p := crossPairing (ω a.head) a.direction.opposite b.direction.opposite
    let out := switch ω a.head p
    let left := reverseStub arc out
    p ≠ ω a.head ∧
      traceBeforeTag ret out tagSecond = retPre ++ a :: successor ω b :: split.after ∧
      traceBeforeTag left out tagFirst =
        ((successor ω a :: retPost).reverse.map Dart.reverse) ++ b.reverse :: split.before.reverse.map Dart.reverse ∧
      (∃ d ∈ ret.trace out, d.bond = tagSecond.bond) ∧
      (∃ d ∈ left.trace out, d.bond = tagFirst.bond) := by
  let p := crossPairing (ω a.head) a.direction.opposite b.direction.opposite
  let out := switch ω a.head p
  let left := reverseStub arc out
  let arcPre := split.lead ++ tagFirst :: split.before
  let arcPost := split.after ++ tagSecond :: split.tail
  have harc : arc.trace ω = arcPre ++ b :: successor ω b :: arcPost := by
    simpa [arcPre, arcPost, List.append_assoc] using split.split
  have ha : a ∈ ret.trace ω := by simp [hret]
  have ha' : successor ω a ∈ ret.trace ω := by simp [hret]
  have hb : b ∈ arc.trace ω := by simp [harc]
  have hb' : successor ω b ∈ arc.trace ω := by simp [harc]
  obtain ⟨hne, hsep⟩ := contact_port_hypotheses_of_disjoint ω _ _ a b ha ha' hb hh hdis
  have hp : p ≠ ω a.head := (cross_successors ω a b hh hne hsep).2.2
  have hR : ret.trace out = retPre ++ a :: successor ω b :: arcPost :=
    terminal_trace_after_cross_switch ret arc ω a b retPre arcPost retPost arcPre hret harc hh hdis
  have hL₀ : arc.trace out = arcPre ++ b :: successor ω a :: retPost := by
    have he := terminal_trace_after_cross_switch arc ret ω b a arcPre retPost arcPost retPre harc hret hh.symm hdis.symm
    dsimp only at he
    rwa [← hh, ← crossPairing_comm_of_disjoint _ _ _ hne hsep] at he
  let prefixRight := retPre ++ a :: successor ω b :: split.after
  let prefixLeft := ((successor ω a :: retPost).reverse.map Dart.reverse) ++
    b.reverse :: split.before.reverse.map Dart.reverse
  have hR' : ret.trace out = prefixRight ++ tagSecond :: split.tail := by
    rw [hR]
    simp [arcPost, prefixRight, List.append_assoc]
  have hL' : left.trace out = prefixLeft ++ tagFirst.reverse :: split.lead.reverse.map Dart.reverse := by
    change (reverseStub arc out).trace out = _
    rw [reverseStub_trace, hL₀]
    simp [arcPre, prefixLeft, List.reverse_append, List.map_append, List.append_assoc]
  have hArcTag₂ : arc.trace ω =
      (arcPre ++ b :: successor ω b :: split.after) ++ tagSecond :: split.tail := by
    simpa [arcPost, List.append_assoc] using harc
  have hArcTag₁ : arc.trace ω =
      split.lead ++ tagFirst :: (split.before ++ b :: successor ω b :: arcPost) := by
    simpa [arcPre, List.append_assoc] using harc
  have htag₂ : tagSecond ∈ arc.trace ω := by simp [hArcTag₂]
  have htag₁ : tagFirst ∈ arc.trace ω := by simp [hArcTag₁]
  have retAvoid (d : Dart) (hd : d ∈ ret.trace ω) (tag : Dart) (ht : tag ∈ arc.trace ω) :
      d.bond ≠ tag.bond := by
    intro he
    exact Finset.disjoint_left.mp hdis
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, he⟩))
      (List.mem_toFinset.mpr (List.mem_map_of_mem ht))
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · refine traceBeforeTag_of_split ret out tagSecond tagSecond prefixRight split.tail hR' rfl ?_
    intro d hd
    change d ∈ retPre ++ a :: successor ω b :: split.after at hd
    rcases List.mem_append.mp hd with h | h
    · exact retAvoid d (by simp [hret, h]) _ htag₂
    · rcases List.mem_cons.mp h with he | h
      · exact retAvoid d (by simp [hret, he]) _ htag₂
      · exact bond_ne_of_split tagSecond hArcTag₂ (arc.trace_bond_nodup ω) d
          (Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
  · refine traceBeforeTag_of_split left out tagFirst tagFirst.reverse prefixLeft _ hL' (by simp) ?_
    intro d hd
    change d ∈ ((successor ω a :: retPost).reverse.map Dart.reverse) ++
      b.reverse :: split.before.reverse.map Dart.reverse at hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
      rw [Dart.bond_reverse]
      exact retAvoid d' (hret ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_reverse.mp hd')))
        _ htag₁
    · rcases List.mem_cons.mp hd with hd | hd
      · rw [hd, Dart.bond_reverse]
        exact bond_ne_of_split tagFirst hArcTag₁ (arc.trace_bond_nodup ω) b (Or.inr (by simp))
      · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
        rw [Dart.bond_reverse]
        exact bond_ne_of_split tagFirst hArcTag₁ (arc.trace_bond_nodup ω) d'
          (Or.inr (List.mem_append_left _ (List.mem_reverse.mp hd')))
  · change ∃ d ∈ ret.trace out, d.bond = tagSecond.bond
    exact ⟨tagSecond, by simp [hR'], rfl⟩
  · change ∃ d ∈ left.trace out, d.bond = tagFirst.bond
    exact ⟨tagFirst.reverse, by simp [hL'], Dart.bond_reverse _⟩


/-- A supporting switch at the first surviving contact with the marked
segment has an inverse that reads only to the two tagged bonds. -/
theorem tagged_arc_switch_and_recover {inside : Finset Vertex}
    (ret arc : CutStub inside) (ω : Config) (a b tagFirst tagSecond : Dart)
    (retPre retPost : List Dart)
    (hret : ret.trace ω = retPre ++ a :: successor ω a :: retPost)
    (split : TaggedArcSplit ω (arc.trace ω) tagFirst tagSecond b)
    (hh : a.head = b.head)
    (hdis : Disjoint (TraceSegment.support (ret.trace ω)) (TraceSegment.support (arc.trace ω)))
    (hfirst : contactWith split.sites (indexedArrivals (ret.trace ω).dropLast) =
      some ⟨a,retPre.length+1⟩) :
    let p := crossPairing (ω a.head) a.direction.opposite b.direction.opposite
    p ≠ ω a.head ∧
      ω ∈ taggedArcCandidatesAtLine inside (switch ω a.head p) tagFirst tagSecond := by
  let p := crossPairing (ω a.head) a.direction.opposite b.direction.opposite
  let out := switch ω a.head p
  let left := reverseStub arc out
  let base : Arrival := ⟨a,retPre.length+1⟩
  let oldSites := split.sites
  let newSites := sitesBeforeTag left out tagFirst
  let oldTail := successor ω a :: retPost
  let newTail := successor ω b :: split.after
  let oldAfter := arrivalsFrom (retPre.length+1) oldTail.dropLast
  let newAfter := arrivalsFrom (retPre.length+1) newTail
  let before := indexedArrivals retPre
  obtain ⟨hp, hnewRet, hnewArc, ht₂, ht₁⟩ :=
    tagged_arc_switch_prefixes ret arc ω a b tagFirst tagSecond retPre retPost hret split hh hdis
  have harc : arc.trace ω =
      (split.lead ++ tagFirst :: split.before) ++ b :: successor ω b :: (split.after ++ tagSecond :: split.tail) := by
    simpa [List.append_assoc] using split.split
  have ha : a ∈ ret.trace ω := by simp [hret]
  have ha' : successor ω a ∈ ret.trace ω := by simp [hret]
  have hb : b ∈ arc.trace ω := by simp [harc]
  have hb' : successor ω b ∈ arc.trace ω := by simp [harc]
  have huniqueRet (d : Dart) (hd : d ∈ ret.trace ω) (he : d.head = a.head) : d = a :=
    contact_unique_left_arrival ω _ _ a b d ha ha' hb hb' hd hh he (ret.trace_bond_nodup ω) hdis
  have huniqueArc (d : Dart) (hd : d ∈ arc.trace ω) (he : d.head = a.head) : d = b :=
    contact_unique_left_arrival ω _ _ b a d hb hb' ha ha' hd hh.symm (he.trans hh)
      (arc.trace_bond_nodup ω) hdis.symm
  have hbefore (d : Dart) (hd : d ∈ retPre) : d.head ≠ a.head := by
    intro he
    exact bond_ne_of_split a hret (ret.trace_bond_nodup ω) d (Or.inl hd)
      (congrArg Dart.bond (huniqueRet d (hret ▸ List.mem_append_left _ hd) he))
  have hafter (d : Dart) (hd : d ∈ oldTail) : d.head ≠ a.head := by
    intro he
    exact bond_ne_of_split a hret (ret.trace_bond_nodup ω) d (Or.inr hd)
      (congrArg Dart.bond (huniqueRet d (hret ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hd)) he))
  have hbefore' : base.site ∉ before.map Arrival.site := by
    rintro h
    obtain ⟨d, hd, he⟩ := List.mem_map.mp h
    exact hbefore _ (arrivals_mem_dart hd) he
  have hafter' : base.site ∉ oldAfter.map Arrival.site := by
    rintro h
    obtain ⟨d, hd, he⟩ := List.mem_map.mp h
    exact hafter _ (List.mem_of_mem_dropLast (arrivalsFrom_mem_dart hd)) he
  have hOld : indexedArrivals (ret.trace ω).dropLast = before ++ base :: oldAfter := by
    rw [hret, List.dropLast_append_cons, List.dropLast_cons_cons, indexedArrivals_split]
  have hFirst : contactWith oldSites (before ++ base :: oldAfter) = some base := by
    rwa [← hOld]
  obtain ⟨hbase, _, _⟩ := firstContact_split before oldAfter base hbefore' hafter' hFirst
  have hNewBase : base.site ∈ newSites := by
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(successor ω a).reverse, ?_, ?_⟩)
    · rw [hnewArc]
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_reverse.mpr (by simp)))
    · simp [Arrival.site, base, successor_tail]
  have htailFollows : TraceSegment.follows ω oldTail :=
    (List.isChain_append_cons_cons.mp (hret ▸ ret.trace_follows ω)).2.2
  have hTailSites (d : Dart) (hd : d ∈ oldTail) :
      d.tail ∈ oldSites ∨ ∃ e ∈ oldAfter, e.site = d.tail := by
    rcases List.mem_cons.mp hd with h | h
    · rw [h, successor_tail]
      exact Or.inl hbase
    · obtain ⟨prev, hprev, he⟩ := follows_tail_of_mem_after htailFollows h
      have hm : prev ∈ oldAfter.map Arrival.dart := by rwa [arrivalsFrom_map_dart]
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp hm
      exact Or.inr ⟨e, he', he⟩
  have hNewSites (x : Vertex) (hx : x ∈ newSites) :
      x ∈ oldSites ∨ ∃ d ∈ oldAfter, d.site = x := by
    obtain ⟨d, hd, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    rw [hnewArc] at hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
      rw [Dart.head_reverse] at he
      exact he ▸ hTailSites d' (List.mem_reverse.mp hd')
    · rcases List.mem_cons.mp hd with hd | hd
      · rw [hd, Dart.head_reverse] at he
        exact Or.inl (he ▸ split.tail_mem_sites (arc.trace_follows ω) b (Or.inr rfl))
      · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
        rw [Dart.head_reverse] at he
        exact Or.inl (he ▸ split.tail_mem_sites (arc.trace_follows ω) d' (Or.inl (List.mem_reverse.mp hd')))
  have hReplace (d : Arrival) (hd : d ∈ newAfter) :
      d.site ≠ base.site ∧ (d.site ∈ oldSites ∨ ∃ t ∈ oldAfter, t.site = d.site) := by
    have hd' : d.dart ∈ newTail := arrivalsFrom_mem_dart hd
    have hpost : d.dart ∈ successor ω b :: (split.after ++ tagSecond :: split.tail) := by
      rcases List.mem_cons.mp hd' with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
    refine ⟨?_, Or.inl ?_⟩
    · intro he
      have hdarc : d.dart ∈ arc.trace ω := harc ▸ List.mem_append_right _ (List.mem_cons_of_mem b hpost)
      have heq := huniqueArc _ hdarc he
      exact bond_ne_of_split b harc (arc.trace_bond_nodup ω) _ (Or.inr hpost) (congrArg Dart.bond heq)
    · exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨d.dart, List.mem_append_right _ hd', rfl⟩)
  have hc := ContactPrefix.of_firstContact_changed_target before oldAfter newAfter base
    hbefore' hafter' hFirst hNewBase hNewSites hReplace
  have hdesc : indexedArrivals (traceBeforeTag ret out tagSecond) = before ++ base :: newAfter := by
    rw [hnewRet, indexedArrivals_split]
  refine ⟨hp, ?_⟩
  exact mem_taggedArcCandidatesAtLine ω left ret base p tagFirst tagSecond hp ht₁ ht₂
    (hdesc.symm ▸ hc).recovers


/-- A supporting return meets the tested middle segment in a surviving
arrival, provided any intersection outside the rank cut is a tested site. -/
theorem supporting_return_firstContact_in_set {inside small : Finset Vertex}
    (ret : CutStub inside) (ω : Config) (last : Dart)
    (hlast : (ret.trace ω).getLast? = some last)
    (p q : Vertex) (walk : List Dart) (hwalk : EdgeWalk p walk q) (tested : Finset Vertex)
    (htested : ∀ d ∈ walk, ∀ x, d.tail = x ∨ d.head = x → x ∉ small → x ∈ tested)
    (havoid : ∀ d ∈ ret.trace ω, d.head ∉ small)
    (s xOrigin yOrigin : ℝ) (hs : 0 < s) (hline : ret.dart.tail.2 = last.head.2)
    (hbase : ret.dart.tail.1 ≤ p.1 ∧ ret.dart.tail.2 ≤ p.2 ∧ p.1 < last.head.1)
    (hoffset : |(p.1 : ℝ) + 1/2 - xOrigin| ≤ 2 * s)
    (hrow : (p.2 : ℝ) - yOrigin < 21 * s / 4)
    (htube : ∀ d ∈ ret.trace ω, supportTube s
      ((d.point (1/2)).1 - xOrigin, (d.point (1/2)).2 - yOrigin))
    (hfar : ∀ d ∈ ret.trace ω, d.tail.2 ≤ q.2 ∧ d.head.2 ≤ q.2)
    (hinner : ∀ d ∈ walk, ret.dart.tail.2 < d.tail.2 ∧ ret.dart.tail.2 < d.head.2) :
    ∃ base : Arrival, contactWith tested (indexedArrivals (ret.trace ω).dropLast) = some base := by
  let R := (eraseCutTrace ret ω).map Arrival.dart ++ [last]
  have hr : EdgeWalk ret.dart.tail R last.head := CutStub.erasedCutTrace_edgeWalk ret ω last hlast
  have hR : R.Sublist (ret.trace ω) := CutStub.erasedCutTrace_append_sublist ret ω last hlast
  obtain ⟨a, ha, b, hb, hc⟩ := supportTube_return_meets_arc_of_offset hr hwalk s xOrigin yOrigin hs hline hbase
    hoffset hrow (fun d hd ↦ htube d (hR.subset hd)) (fun d hd ↦ hfar d (hR.subset hd)) hinner
  have hex : ∃ x, (a.tail = x ∨ a.head = x) ∧ (b.tail = x ∨ b.head = x) := by
    rcases hc with h | h | h | h
    · exact ⟨a.tail, Or.inl rfl, Or.inl h.symm⟩
    · exact ⟨a.tail, Or.inl rfl, Or.inr h.symm⟩
    · exact ⟨a.head, Or.inr rfl, Or.inl h.symm⟩
    · exact ⟨a.head, Or.inr rfl, Or.inr h.symm⟩
  obtain ⟨x, hax, hbx⟩ := hex
  have hx : ret.dart.tail.2 < x.2 := hbx.elim
    (fun he ↦ he ▸ (hinner b hb).1) (fun he ↦ he ▸ (hinner b hb).2)
  have hstart : x ≠ ret.dart.tail := by
    intro he
    rw [he] at hx
    exact lt_irrefl _ hx
  have hend : x ≠ last.head := by
    intro he
    rw [he, ← hline] at hx
    exact lt_irrefl _ hx
  obtain ⟨d, hd, hdx⟩ := hr.incident_head hstart ⟨a, ha, hax⟩
  have hxSmall : x ∉ small := hdx ▸ havoid d (hR.subset hd)
  have hd' : d ∈ (eraseCutTrace ret ω).map Arrival.dart := by
    rcases List.mem_append.mp hd with hm | hm
    · exact hm
    · exact (hend ((List.mem_singleton.mp hm ▸ hdx).symm)).elim
  obtain ⟨ar, har, he⟩ := List.mem_map.mp hd'
  have hSite : ar.site = x := (congrArg Dart.head he).trans hdx
  have hhit : ar.site ∈ tested := hSite ▸ htested b hb x hbx hxSmall
  unfold contactWith
  cases hh : firstContact (fun x ↦ decide (x ∈ tested))
      (erase Arrival.site (indexedArrivals (ret.trace ω).dropLast)) with
  | none =>
    have hn := List.find?_eq_none.mp hh ar har
    simp [hhit] at hn
  | some a => exact ⟨a, rfl⟩

/-- A U-return supplies a certified switch between two prescribed tagged
bonds, provided the arc segment stays on the inner side of the support line.
The returned switch site is outside the rank cut. -/
theorem supporting_return_switch_tagged_arc {inside small : Finset Vertex}
    (ret arc : CutStub inside) (ω : Config) (last tagFirst tagSecond : Dart)
    (hlast : (ret.trace ω).getLast? = some last)
    (lead middle tail : List Dart)
    (harc : arc.trace ω = lead ++ (tagFirst :: middle) ++ tagSecond :: tail)
    (htag₁ : tagFirst.tail ∈ small ∧ tagFirst.head ∈ small)
    (htag₂ : tagSecond.tail ∈ small)
    (hdis : Disjoint (TraceSegment.support (ret.trace ω)) (TraceSegment.support (arc.trace ω)))
    (p q : Vertex) (walk : List Dart) (hwalk : EdgeWalk p walk q)
    (hseg : ∀ d ∈ walk, d ∈ tagFirst :: middle)
    (havoid : ∀ d ∈ ret.trace ω, d.head ∉ small)
    (s xOrigin yOrigin : ℝ) (hs : 0 < s) (hline : ret.dart.tail.2 = last.head.2)
    (hbase : ret.dart.tail.1 ≤ p.1 ∧ ret.dart.tail.2 ≤ p.2 ∧ p.1 < last.head.1)
    (hoffset : |(p.1 : ℝ) + 1/2 - xOrigin| ≤ 2 * s)
    (hrow : (p.2 : ℝ) - yOrigin < 21 * s / 4)
    (htube : ∀ d ∈ ret.trace ω, supportTube s
      ((d.point (1/2)).1 - xOrigin, (d.point (1/2)).2 - yOrigin))
    (hfar : ∀ d ∈ ret.trace ω, d.tail.2 ≤ q.2 ∧ d.head.2 ≤ q.2)
    (hinner : ∀ d ∈ walk, ret.dart.tail.2 < d.tail.2 ∧ ret.dart.tail.2 < d.head.2) :
    ∃ c : InteriorContact ω (arc.trace ω) (ret.trace ω), c.site ∈ inside ∧ c.site ∉ small ∧
      ∃ pairing : Pairing, pairing ≠ ω c.site ∧
        ω ∈ taggedArcCandidatesAtLine inside (switch ω c.site pairing) tagFirst tagSecond := by
  let tested := ((tagFirst :: middle).map Dart.head).toFinset
  have hArcFollow : TraceSegment.follows ω (lead ++ ((tagFirst :: middle) ++ tagSecond :: tail)) := by
    have h := arc.trace_follows ω
    rw [harc] at h
    simpa only [List.cons_append, List.append_assoc] using h
  have hTailFollow : TraceSegment.follows ω ((tagFirst :: middle) ++ tagSecond :: tail) :=
    (List.isChain_append.mp hArcFollow).2.1
  have hf : TraceSegment.follows ω (tagFirst :: middle) :=
    (List.isChain_append.mp hTailFollow).1
  have htested (d : Dart) (hd : d ∈ walk) (x : Vertex)
      (hx : d.tail = x ∨ d.head = x) (hn : x ∉ small) : x ∈ tested := by
    rcases hx with hx | hx
    · rcases List.mem_cons.mp (hseg d hd) with he | hm
      · exact (hn ((he ▸ hx) ▸ htag₁.1)).elim
      · obtain ⟨a, ha, he⟩ := follows_tail_of_mem_after hf hm
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, List.mem_of_mem_dropLast ha, he.trans hx⟩)
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hseg d hd, hx⟩)
  obtain ⟨base, hfirst⟩ := supporting_return_firstContact_in_set ret ω last hlast p q walk hwalk tested
    htested havoid s xOrigin yOrigin hs hline hbase hoffset hrow htube hfar hinner
  let a := base.dart
  have hkeep : base ∈ eraseCutTrace ret ω := List.mem_of_find?_eq_some hfirst
  have hmem := (eraseCutTrace_sublist ret ω).subset hkeep
  have ha : a ∈ (ret.trace ω).dropLast := arrivals_mem_dart hmem
  have hbaseAvoid : a.head ∉ small := havoid _ (List.mem_of_mem_dropLast ha)
  have hbaseSite : base.site ∈ tested := by simpa using List.find?_some hfirst
  obtain ⟨b, hb₀, hh'⟩ := List.mem_map.mp (List.mem_toFinset.mp hbaseSite)
  have hh : a.head = b.head := hh'.symm
  have hb : b ∈ middle := by
    rcases List.mem_cons.mp hb₀ with he | hm
    · exact (hbaseAvoid (hh ▸ (he.symm ▸ htag₁.2))).elim
    · exact hm
  obtain ⟨before, after, hmid, _⟩ := List.eq_append_cons_of_mem hb
  have hstructure : arc.trace ω =
      (lead ++ tagFirst :: before) ++ b :: (after ++ tagSecond :: tail) := by
    rw [harc, hmid]
    simp [List.append_assoc]
  have hAfter : after ≠ [] := by
    intro he
    have hsplit : arc.trace ω = (lead ++ tagFirst :: before) ++ b :: tagSecond :: tail := by
      simpa only [he, List.nil_append] using hstructure
    have hstep := (List.isChain_append_cons_cons.mp (hsplit ▸ arc.trace_follows ω)).2.1
    have hhead : a.head = tagSecond.tail := hh.trans ((successor_tail ω b).symm.trans
      (congrArg Dart.tail (show successor ω b = tagSecond from hstep)))
    exact hbaseAvoid (hhead ▸ htag₂)
  obtain ⟨c, after, hc⟩ := List.exists_cons_of_ne_nil hAfter
  have hsplit : arc.trace ω =
      (lead ++ tagFirst :: before) ++ b :: c :: (after ++ tagSecond :: tail) := by
    simpa only [hc, List.cons_append] using hstructure
  have hsplitFollow : TraceSegment.follows ω
      ((lead ++ tagFirst :: before) ++ b :: c :: (after ++ tagSecond :: tail)) := hsplit ▸ arc.trace_follows ω
  have hstep : successor ω b = c := by
    have h := List.isChain_append_cons_cons.mp hsplitFollow
    exact h.2.1
  let split : TaggedArcSplit ω (arc.trace ω) tagFirst tagSecond b :=
    ⟨lead, before, after, tail, by
      simpa only [hstep, List.cons_append, List.nil_append, List.append_assoc] using hsplit⟩
  have hsites : split.sites = tested := by
    have hmid' : middle = before ++ b :: successor ω b :: after := by
      rw [hmid, hc, hstep]
    simp only [TaggedArcSplit.sites, TaggedArcSplit.middle, split, tested, hmid', List.cons_append,
      List.nil_append, List.append_assoc]
  obtain ⟨retPre, retPost, hret⟩ := terminal_trace_split_at ret ω a ha
  have hbaseTime : base = ⟨a, retPre.length+1⟩ := by
    have hds : (ret.trace ω).dropLast = retPre ++ a :: (successor ω a :: retPost).dropLast := by
      rw [hret, List.dropLast_append_cons, List.dropLast_cons_cons]
    rw [hds, indexedArrivals_split, List.mem_append, List.mem_cons] at hmem
    rcases hmem with h | h | h
    · exact (bond_ne_of_split a hret (ret.trace_bond_nodup ω) a (Or.inl (arrivals_mem_dart h)) rfl).elim
    · exact h
    · exact (bond_ne_of_split a hret (ret.trace_bond_nodup ω) a
        (Or.inr (List.mem_of_mem_dropLast (arrivalsFrom_mem_dart h))) rfl).elim
  have hfirst' : contactWith split.sites (indexedArrivals (ret.trace ω).dropLast) =
      some ⟨a, retPre.length+1⟩ := by
    rw [hsites, hfirst, ← hbaseTime]
  obtain ⟨hp, hinv⟩ :=
    tagged_arc_switch_and_recover ret arc ω a b tagFirst tagSecond retPre retPost hret split hh hdis hfirst'
  let contact : InteriorContact ω (arc.trace ω) (ret.trace ω) :=
    ⟨b, a, by simp [hsplit], by simp [hstep, hsplit], List.mem_of_mem_dropLast ha,
      by simp [hret], hh.symm⟩
  have hinside : contact.site ∈ inside := by
    change b.head ∈ inside
    rw [← hh]
    exact terminal_dropLast_head_inside ret ω ha
  have houtside : contact.site ∉ small := by
    change b.head ∉ small
    rwa [← hh]
  exact ⟨contact, hinside, houtside, _, by simpa [contact, InteriorContact.site, ← hh] using hp,
    by simpa [contact, InteriorContact.site, ← hh] using hinv⟩

end Lorentz.Geometry
