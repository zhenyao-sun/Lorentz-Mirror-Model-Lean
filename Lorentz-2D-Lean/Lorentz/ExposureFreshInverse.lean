module

public import Lorentz.ExposureEarlierInverse

@[expose] public section

namespace Lorentz.Exposure

open Function Surgery

private theorem drop_at_append_cut {α : Type*} {l pre post : List α} (h : l = pre ++ post) :
    l.drop pre.length = post := by
  rw [h, List.drop_append, List.drop_length, Nat.sub_self, List.drop_zero, List.nil_append]

/-- The first contact among two tested sets is the contact with the
smaller original arrival time. Erasure retains that time order. -/
theorem entrance_firstContact_union {inside : Finset Vertex} (route : CutStub inside) (ω : Config)
    (S T : Finset Vertex) (u v : Arrival)
    (hS : contactWith S (nominationArrivals route ω) = some u)
    (hT : contactWith T (nominationArrivals route ω) = some v) (huv : u.time < v.time) :
    contactWith (S ∪ T) (nominationArrivals route ω) = some u := by
  classical
  let kept := eraseCutTrace route ω
  have hordered : kept.Pairwise (fun a b ↦ a.time < b.time) := by
    apply List.Pairwise.sublist (eraseCutTrace_sublist route ω)
    change (nominationArrivals route ω).Pairwise _
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [nominationArrivals_getElem, nominationArrivals_getElem]
    exact Nat.succ_lt_succ hij
  change kept.find? (fun a ↦ decide (a.site ∈ S)) = some u at hS
  change kept.find? (fun a ↦ decide (a.site ∈ T)) = some v at hT
  obtain ⟨hu, up, uq, hsplitU, hubefore⟩ := List.find?_eq_some_iff_append.mp hS
  obtain ⟨_, vp, vq, hsplitV, hvbefore⟩ := List.find?_eq_some_iff_append.mp hT
  change kept.find? (fun a ↦ decide (a.site ∈ S ∪ T)) = some u
  refine List.find?_eq_some_iff_append.mpr ⟨decide_eq_true (Finset.mem_union_left _ (of_decide_eq_true hu)),
    up, uq, hsplitU, ?_⟩
  intro a ha
  have haU : a.time < u.time := by
    simpa only using ((List.pairwise_append.mp (hsplitU ▸ hordered)).2.2 a ha u List.mem_cons_self)
  have haV : a.time < v.time := haU.trans huv
  have hamem : a ∈ kept := hsplitU.symm ▸ List.mem_append_left _ ha
  have hnotT : a.site ∉ T := by
    rw [hsplitV] at hamem
    rcases List.mem_append.mp hamem with hpre | hpost
    · simpa using hvbefore a hpre
    · rcases List.mem_cons.mp hpost with rfl | h
      · exact (Nat.lt_irrefl _ haV).elim
      · exact ((Nat.not_lt_of_ge ((List.pairwise_cons.mp
          (List.pairwise_append.mp (hsplitV ▸ hordered)).2.1).1 a h).le) haV).elim
  have hnotS : a.site ∉ S := by simpa using hubefore a ha
  simp [hnotS, hnotT]

/-- The first contacts with two mutually bond-disjoint arms occur at
different original arrival times. The two paths meeting at either
contact already use all four ports of that site. -/
theorem entrance_firstContact_times_ne {inside : Finset Vertex}
    (route a b : CutStub inside) (ω : Config) (u v : Arrival)
    (hu : contactWith (terminalSites a ω) (nominationArrivals route ω) = some u)
    (hv : contactWith (terminalSites b ω) (nominationArrivals route ω) = some v)
    (hqa : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (a.trace ω)))
    (hqb : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (b.trace ω)))
    (hab : Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω))) :
    u.time ≠ v.time := by
  obtain ⟨j, k, d, pre, post, aPre, aPost, htime, _, _, hqd, _, hA, _, _, hq, ha⟩ :=
    entrance_firstContact_splits route a ω u hu
  obtain ⟨j', k', e, bqPre, bqPost, bPre, bPost, htime', _, _, hqd', _, hB, _, _, _, hb⟩ :=
    entrance_firstContact_splits route b ω v hv
  intro hh
  have heq : j = j' := by omega
  have hDart : u.dart = v.dart := hqd.trans (heq.symm ▸ hqd'.symm)
  have hHit : e.head = u.dart.head := hB.symm.trans (congrArg Dart.head hDart).symm
  have hmem {l : List Dart} {e : Dart} (h : e ∈ l) : e.bond ∈ TraceSegment.support l :=
    List.mem_toFinset.mpr (List.mem_map_of_mem h)
  have he : e.bond ∈ TraceSegment.support (b.trace ω) := hmem (by simp [hb])
  obtain ⟨hne, hsep⟩ := contact_port_hypotheses_of_disjoint ω (route.trace ω) (a.trace ω)
    u.dart d (by simp [hq]) (by simp [hq]) (by simp [ha]) hA hqa
  rcases contact_consumes_bonds ω u.dart d e hA hHit hne hsep with h | h | h | h
  · exact Finset.disjoint_left.mp hqb (hmem (by simp [hq])) (h ▸ he)
  · exact Finset.disjoint_left.mp hab (hmem (by simp [ha])) (h ▸ he)
  · exact Finset.disjoint_left.mp hqb (hmem (by simp [hq])) (h ▸ he)
  · exact Finset.disjoint_left.mp hab (hmem (by simp [ha])) (h ▸ he)

/-- Ordered first contacts on the actual erased route give the full
two-switch inverse certificate. The strict prefix at the left contact
misses the joined path. Undoing that switch makes the right contact
recoverable from the precise second trace read by the decoder. -/
theorem entrance_fresh_ordered_certificate {inside : Finset Vertex}
    (route leftArm rightArm : CutStub inside) (ω : Config) (leftHit rightHit : Arrival)
    (gap : ℕ) (leftRole : Bool)
    (hleft : contactWith (terminalSites leftArm ω) (nominationArrivals route ω) = some leftHit)
    (hright : contactWith (terminalSites rightArm ω) (nominationArrivals route ω) = some rightHit)
    (horder : leftHit.time < rightHit.time)
    (hlq : Disjoint (TraceSegment.support (leftArm.trace ω)) (TraceSegment.support (route.trace ω)))
    (hlr : Disjoint (TraceSegment.support (leftArm.trace ω)) (TraceSegment.support (rightArm.trace ω)))
    (hqr : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (rightArm.trace ω))) :
    let record : TwoSwitchRecord inside := ⟨route, reverseStub route ω, gap, leftRole⟩
    ∃ p₁ p₂ : Pairing, leftHit.site ≠ rightHit.site ∧
      p₁ ≠ ω leftHit.site ∧ p₂ ≠ ω rightHit.site ∧
      let output := Surgery.switch (Surgery.switch ω leftHit.site p₁) rightHit.site p₂
      Nonempty (TwoSwitchCertificate record ω output (terminalSites leftArm output) none) ∧
        reverseStub leftArm output = reverseStub rightArm ω ∧
        reverseStub route output = reverseStub leftArm ω ∧
        reverseStub (reverseStub route ω) output = rightArm ∧
        ∃ k₁ k₂, k₁ < leftArm.exitIndex ω ∧ k₂ < rightArm.exitIndex ω ∧
          ((successor ω)^[k₁] leftArm.dart).head = leftHit.site ∧
          ((successor ω)^[k₂] rightArm.dart).head = rightHit.site ∧
          (∀ n < k₁, ((successor ω)^[n] leftArm.dart).head ∈ terminalSites leftArm output) ∧
          (∀ n, k₂ < n → n < rightArm.exitIndex ω →
            ((successor ω)^[n] rightArm.dart).head ∈ terminalSites leftArm output) ∧
          record.first output (terminalSites leftArm output) = some leftHit ∧
          record.second output leftHit (ω leftHit.site) none = some rightHit := by
  obtain ⟨j₁, k₁, u, qPre, qAfter, aPre, aPost, ht₁, hj₁, hk₁, hw₁, hu, huSite, hqPre, haPre, hq₁, ha⟩ :=
    entrance_firstContact_splits route leftArm ω leftHit hleft
  obtain ⟨j₂, k₂, v, qPre', qPost, bPre, bPost, ht₂, hj₂, hk₂, hw₂, hv, hvSite, hqPre', hbPre, hq₂, hb⟩ :=
    entrance_firstContact_splits route rightArm ω rightHit hright
  have hj : j₁ < j₂ := by omega
  let middle := ((route.trace ω).drop (j₁+1)).take (j₂-(j₁+1))
  have htrail : successor ω leftHit.dart :: qAfter = middle ++ rightHit.dart :: successor ω rightHit.dart :: qPost := by
    have hd₁ := drop_at_append_cut (show route.trace ω = (qPre ++ [leftHit.dart]) ++
      successor ω leftHit.dart :: qAfter from by simpa only [List.append_assoc, List.singleton_append] using hq₁)
    have hd₂ := drop_at_append_cut hq₂
    simp only [List.length_append, List.length_singleton, hqPre] at hd₁
    rw [hqPre'] at hd₂
    rw [← hd₁, ← hd₂]
    have hDrop := List.drop_take_append_drop (route.trace ω) (j₁+1) (j₂-(j₁+1))
    rw [Nat.add_sub_of_le hj] at hDrop
    exact hDrop.symm
  let p₁ := crossPairing (ω leftHit.site) u.direction.opposite leftHit.dart.direction.opposite
  let p₂ := crossPairing (ω rightHit.site) rightHit.dart.direction.opposite v.direction.opposite
  let output := Surgery.switch (Surgery.switch ω leftHit.site p₁) rightHit.site p₂
  have hforward := entrance_twoSwitch_joined_trace leftArm route rightArm ω u leftHit.dart rightHit.dart v
    aPre aPost qPre qAfter middle qPost bPre bPost ha hq₁ hb htrail huSite.symm hvSite hlq hlr hqr
  dsimp only at hforward
  obtain ⟨hneq, hp₁, hp₂, hJoined, hLeft, hrOut⟩ := hforward
  have hdiff : leftHit.site ≠ rightHit.site := fun h ↦ hneq (huSite.symm.trans h)
  have hFirstHead : u.head = leftHit.dart.head := huSite.symm
  have hp₁' : p₁ ≠ ω leftHit.site := by simpa only [p₁, ← huSite] using hp₁
  have hrOut' : (reverseStub route ω).trace output = qPost.reverse.map Dart.reverse ++
      (successor ω rightHit.dart).reverse :: v.reverse :: bPre.reverse.map Dart.reverse := by
    simpa only [output, p₁, p₂, hFirstHead, Arrival.site] using hrOut
  obtain ⟨_, _, hrSingle⟩ := entrance_oneSwitch_traces route rightArm ω rightHit.dart v
    qPre' qPost bPre bPost hq₂ hb hvSite hqr
  have hrEq : (reverseStub route ω).trace output =
      (reverseStub route ω).trace (Surgery.switch ω rightHit.site p₂) := hrOut'.trans hrSingle.symm
  obtain ⟨p, k, hk, hkSite, hp, _, ⟨hc⟩, _, _, _⟩ :=
    entrance_oneSwitch_contact_certificate route rightArm ω rightHit hright hqr
  have hsite : ((successor ω)^[k₂] rightArm.dart).head = ((successor ω)^[j₂] route.dart).head := by
    rw [← hv, ← hw₂]
    exact hvSite.symm
  have hkEq := entrance_uniqueContactIndex rightArm route ω hk₂ hj₂ hsite hqr.symm k hk
    (hkSite.trans (hvSite.trans (congrArg Dart.head hv)))
  have hpEq : p = p₂ := by rw [hp, hkEq, ← hv]
  rw [hpEq] at hc
  let record : TwoSwitchRecord inside := ⟨route, reverseStub route ω, gap, leftRole⟩
  have hrestore : Surgery.switch output leftHit.site (ω leftHit.site) = Surgery.switch ω rightHit.site p₂ := by
    dsimp only [output]
    rw [switch_comm (Surgery.switch ω leftHit.site p₁) hdiff.symm p₂ (ω leftHit.site), switch_restore]
  have hs : terminalSites (reverseStub route ω) output =
      terminalSites (reverseStub route ω) (Surgery.switch ω rightHit.site p₂) := by
    unfold terminalSites
    rw [hrEq]
  have hSecond : ContactPrefix (terminalSites record.right output)
      (record.secondArrivals output leftHit (ω leftHit.site) none) rightHit := by
    change ContactPrefix (terminalSites (reverseStub route ω) output)
      (nominationArrivals route (Surgery.switch output leftHit.site (ω leftHit.site))) rightHit
    rwa [hrestore, hs]
  have hJoined' : leftArm.trace output =
      aPre ++ u :: (middle ++ rightHit.dart :: successor ω v :: bPost) := by
    simpa only [output, p₁, p₂, hFirstHead, Arrival.site] using hJoined
  have hLeft' : route.trace output = qPre ++ leftHit.dart :: successor ω u :: aPost := by
    simpa only [output, p₁, p₂, hFirstHead, Arrival.site] using hLeft
  have hBaseIn : leftHit.site ∈ inside := by
    rw [show leftHit.site = ((successor ω)^[j₁] route.dart).head from congrArg Dart.head hw₁]
    exact route.head_before_exitIndex ω hj₁
  have hBase : leftHit.site ∈ terminalSites leftArm output :=
    terminalSites_of_incident leftArm output (d := u) (by simp [hJoined']) hBaseIn (Or.inr huSite.symm)
  have hCoverage : ∀ x ∈ terminalSites leftArm output,
      x ∈ terminalSites leftArm ω ∪ terminalSites rightArm ω ∨
        ∃ w ∈ (nominationArrivals route ω).drop leftHit.time, w.site = x := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have hinside := terminal_dropLast_head_inside leftArm output hd
    have hd' := List.mem_of_mem_dropLast hd
    rw [hJoined'] at hd'
    rcases List.mem_append.mp hd' with ha' | ha'
    · exact Or.inl (Finset.mem_union_left _ (terminalSites_of_incident leftArm ω
        (ha ▸ List.mem_append_left _ ha') hinside (Or.inr rfl)))
    · rcases List.mem_cons.mp ha' with rfl | ha'
      · exact Or.inl (Finset.mem_union_left _ (terminalSites_of_incident leftArm ω
          (by simp [ha]) hinside (Or.inr rfl)))
      · suffices hroute : d ∈ middle ++ rightHit.dart :: successor ω rightHit.dart :: qPost ∨
            d ∈ successor ω v :: bPost by
          rcases hroute with hroute | hArm
          · right
            have hsplit : route.trace ω = (qPre ++ [leftHit.dart]) ++
                (middle ++ rightHit.dart :: successor ω rightHit.dart :: qPost) := by
              rw [List.append_assoc, List.singleton_append, ← htrail]
              exact hq₁
            obtain ⟨n, hn, hn', hD⟩ := trace_suffix_index route ω hsplit hroute
            have hD' := congrArg Dart.head hD
            have hexit := trace_inside_arrival_index route ω hn' (hD'.symm ▸ hinside)
            have htime : leftHit.time ≤ n := by simpa only [List.length_append, List.length_singleton,
              hqPre, ht₁] using hn
            obtain ⟨w, hw, he⟩ := arrival_in_suffix route ω htime hexit
            exact ⟨w, hw, he.trans hD'⟩
          · exact Or.inl (Finset.mem_union_right _ (terminalSites_of_incident rightArm ω
              (hb ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hArm)) hinside (Or.inr rfl)))
        rcases List.mem_append.mp ha' with hm | hm
        · exact Or.inl (List.mem_append_left _ hm)
        · rcases List.mem_cons.mp hm with rfl | hm
          · exact Or.inl (by simp)
          · exact Or.inr hm
  obtain ⟨p, k, hk, hkSite, hp, _, _, _, hCert, _⟩ :=
    entrance_oneSwitch_contact_certificate route leftArm ω leftHit hleft hlq.symm
  have hfirstSite : ((successor ω)^[k₁] leftArm.dart).head = ((successor ω)^[j₁] route.dart).head := by
    rw [← hu, ← hw₁]
    exact huSite.symm
  have hkEq := entrance_uniqueContactIndex leftArm route ω hk₁ hj₁ hfirstSite hlq k hk
    (hkSite.trans (huSite.trans (congrArg Dart.head hu)))
  obtain ⟨hne, hsep⟩ := contact_port_hypotheses_of_disjoint ω (leftArm.trace ω) (route.trace ω)
    u leftHit.dart (by simp [ha]) (by simp [ha]) (by simp [hq₁]) huSite.symm hlq
  have hComm : crossPairing (ω leftHit.dart.head) leftHit.dart.direction.opposite u.direction.opposite = p₁ := by
    simpa only [hFirstHead, p₁, Arrival.site] using (crossPairing_comm (ω u.head)
      u.direction.opposite leftHit.dart.direction.opposite hne hsep)
  have hpEq : p = p₁ := by
    rw [hp, hkEq, ← hu]
    exact hComm
  rw [hpEq] at hCert
  obtain ⟨hFirst⟩ := hCert (terminalSites rightArm ω) (terminalSites leftArm output)
    (entrance_firstContact_union route ω _ _ _ _ hleft hright horder) hBase hCoverage
  have hSingleLeft := terminal_trace_after_cross_switch route leftArm ω leftHit.dart u qPre aPost
    qAfter aPre hq₁ ha huSite hlq.symm
  have hRoute : nominationArrivals route output = nominationArrivals route (Surgery.switch ω leftHit.site p₁) := by
    have hSingleLeft' : route.trace (Surgery.switch ω leftHit.site p₁) =
        qPre ++ leftHit.dart :: successor ω u :: aPost := by
      simpa only [hComm, Arrival.site] using hSingleLeft
    unfold nominationArrivals
    rw [hLeft', hSingleLeft']
  rw [← hRoute] at hFirst
  refine ⟨p₁, p₂, hdiff, hp₁', hp₂, ⟨⟨leftHit, rightHit, p₁, p₂, hdiff, hp₁', hp₂, rfl,
    hFirst, hSecond⟩⟩, ?_, ?_, ?_, k₁, k₂, hk₁, hk₂, by rw [← hu, ← huSite], by rw [← hv, ← hvSite],
    ?_, ?_, hFirst.recovers, hSecond.recovers⟩
  · apply entrance_end_eq_of_trace_suffix leftArm rightArm output ω
      (aPre ++ u :: (middle ++ [rightHit.dart])) (bPre ++ [v]) (successor ω v :: bPost) (by simp)
    · simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using hJoined'
    · simpa only [List.append_assoc, List.singleton_append] using hb
  · apply entrance_end_eq_of_trace_suffix route leftArm output ω
      (qPre ++ [leftHit.dart]) (aPre ++ [u]) (successor ω u :: aPost) (by simp)
    · simpa only [List.append_assoc, List.singleton_append] using hLeft'
    · simpa only [List.append_assoc, List.singleton_append] using ha
  · have hvRev : (reverseStub rightArm ω).trace ω =
        (bPost.reverse.map Dart.reverse ++ [(successor ω v).reverse]) ++ v.reverse :: bPre.reverse.map Dart.reverse := by
      rw [reverseStub_trace, hb]
      simp [List.append_assoc]
    have hEnd := entrance_end_eq_of_trace_suffix (reverseStub route ω) (reverseStub rightArm ω) output ω
      (qPost.reverse.map Dart.reverse ++ [(successor ω rightHit.dart).reverse])
      (bPost.reverse.map Dart.reverse ++ [(successor ω v).reverse])
      (v.reverse :: bPre.reverse.map Dart.reverse) (by simp)
      (by simpa only [List.append_assoc, List.singleton_append] using hrOut') hvRev
    exact hEnd.trans (LocalCounts.otherEnd_otherEnd rightArm ω)
  · intro n hn
    let d := (successor ω)^[n] leftArm.dart
    have hnTrace : n < (leftArm.trace ω).length := by simp; omega
    have hnPre : n < aPre.length := by omega
    have hD : (leftArm.trace ω)[n]? = some d := by rw [List.getElem?_eq_getElem hnTrace, leftArm.trace_getElem]
    rw [ha, List.getElem?_append_left hnPre] at hD
    have hJ : (leftArm.trace output)[n]? = some d := by rwa [hJoined', List.getElem?_append_left hnPre]
    exact terminalSites_of_incident leftArm output (List.mem_of_getElem? hJ)
      (leftArm.head_before_exitIndex ω (hn.trans hk₁)) (Or.inr rfl)
  · intro n hn hnExit
    let d := (successor ω)^[n] rightArm.dart
    have hnTrace : n < (rightArm.trace ω).length := by simp; omega
    have hnPre : (bPre ++ [v]).length ≤ n := by simp [hbPre]; omega
    have hD : (rightArm.trace ω)[n]? = some d := by rw [List.getElem?_eq_getElem hnTrace, rightArm.trace_getElem]
    have hB : rightArm.trace ω = (bPre ++ [v]) ++ successor ω v :: bPost := by
      simpa only [List.append_assoc, List.singleton_append] using hb
    rw [hB, List.getElem?_append_right hnPre] at hD
    have hmem := List.mem_of_getElem? hD
    have hJ : d ∈ leftArm.trace output := by
      rw [hJoined']
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hmem)))
    exact terminalSites_of_incident leftArm output hJ (rightArm.head_before_exitIndex ω hnExit) (Or.inr rfl)

private theorem orient_arm_for_anchor {inside : Finset Vertex}
    (a : CutStub inside) (ω : Config) (x y : Vertex) (after : Prop)
    (hx : x ∈ terminalSites a ω) (hy : y ∈ terminalSites a ω) (hne : x ≠ y) :
    ∃ b : CutStub inside, terminalSites b ω = terminalSites a ω ∧
      TraceSegment.support (b.trace ω) = TraceSegment.support (a.trace ω) ∧
      (b = a ∨ b = reverseStub a ω) ∧
      ∃ n k, n < b.exitIndex ω ∧ k < b.exitIndex ω ∧
        ((successor ω)^[n] b.dart).head = x ∧ ((successor ω)^[k] b.dart).head = y ∧
        (after → k < n) ∧ (¬ after → n < k) := by
  classical
  obtain ⟨n, hn, hxn⟩ := Finset.mem_image.mp ((terminalSites_eq_readSites _ _) ▸ hx)
  obtain ⟨k, hk, hyk⟩ := Finset.mem_image.mp ((terminalSites_eq_readSites _ _) ▸ hy)
  have hn' := Finset.mem_range.mp hn
  have hk' := Finset.mem_range.mp hk
  have hnk : n ≠ k := fun h ↦ hne (hxn.symm.trans (h ▸ hyk))
  by_cases hflip : (after ∧ n < k) ∨ (¬ after ∧ k < n)
  · let b := reverseStub a ω
    have hN := reversed_arrival_index a ω hn'
    have hK := reversed_arrival_index a ω hk'
    change a.exitIndex ω - (n+1) < b.exitIndex ω ∧ _ at hN
    change a.exitIndex ω - (k+1) < b.exitIndex ω ∧ _ at hK
    refine ⟨b, terminalSites_reverseStub_eq a ω, reverse_support a ω, Or.inr rfl, _, _, hN.1, hK.1,
      hN.2.trans hxn, hK.2.trans hyk, ?_, ?_⟩
    · intro h
      have hh := (hflip.resolve_right (fun hn ↦ hn.1 h)).2
      change a.exitIndex ω - (k+1) < a.exitIndex ω - (n+1)
      omega
    · intro h
      have hh := (hflip.resolve_left (fun hn ↦ h hn.1)).2
      change a.exitIndex ω - (n+1) < a.exitIndex ω - (k+1)
      omega
  · exact ⟨a, rfl, rfl, Or.inl rfl, n, k, hn', hk', hxn, hyk,
      fun h ↦ lt_of_le_of_ne (Nat.le_of_not_gt (fun hh ↦ hflip (Or.inl ⟨h, hh⟩))) hnk.symm,
      fun h ↦ lt_of_le_of_ne (Nat.le_of_not_gt (fun hh ↦ hflip (Or.inr ⟨h, hh⟩))) hnk⟩

/-- Whichever path meets the route first, the fresh two-switch record
keeps the marked anchor on the joined passage from the actual incoming
stub. The role bit records the contact order in the left-window erasure. -/
theorem entrance_fresh_anchor_certificate {inside : Finset Vertex}
    (route incoming marked : CutStub inside) (ω : Config) (inHit markHit : Arrival) (gap : ℕ)
    (hi : contactWith (terminalSites incoming ω) (nominationArrivals route ω) = some inHit)
    (hm : contactWith (terminalSites marked ω) (nominationArrivals route ω) = some markHit)
    (hqi : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (incoming.trace ω)))
    (hqm : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (marked.trace ω)))
    (him : Disjoint (TraceSegment.support (incoming.trace ω)) (TraceSegment.support (marked.trace ω)))
    {x : Vertex} (hx : x ∈ terminalSites marked ω) (hne : x ≠ markHit.site) :
    ∃ (record : TwoSwitchRecord inside) (leftHit rightHit : Arrival) (p₁ p₂ : Pairing),
      ((leftHit = inHit ∧ rightHit = markHit) ∨ (leftHit = markHit ∧ rightHit = inHit)) ∧
      let output := Surgery.switch (Surgery.switch ω leftHit.site p₁) rightHit.site p₂
      x ∈ terminalSites incoming output ∧
      Nonempty (TwoSwitchCertificate record ω output (terminalSites incoming output) none) ∧
      record.left = route ∧
      (EntranceLeftovers.fresh record).markedContactAtSites ω output (terminalSites incoming output) =
        some markHit ∧ leftHit.site ≠ rightHit.site ∧ p₁ ≠ ω leftHit.site ∧ p₂ ≠ ω rightHit.site ∧
      record.right = reverseStub route ω ∧ record.gap = gap ∧
      (∀ s, s = record.left ∨ s = record.right →
        reverseStub s output = incoming ∨ reverseStub s output = reverseStub incoming ω ∨
        reverseStub s output = marked ∨ reverseStub s output = reverseStub marked ω) := by
  have hdiff := entrance_firstContact_times_ne route incoming marked ω inHit markHit hi hm hqi hqm him
  have hmHit : markHit.site ∈ terminalSites marked ω := by
    classical
    change (eraseCutTrace route ω).find? (fun a ↦ decide (a.site ∈ terminalSites marked ω)) = some markHit at hm
    exact of_decide_eq_true (List.find?_some (p := fun a : Arrival ↦ decide (a.site ∈ terminalSites marked ω)) hm)
  rcases lt_or_gt_of_ne hdiff with h | h
  · obtain ⟨b, hb, hbSupport, hbOrient, n, k, hn, hk, hnSite, hkSite, hAfter, _⟩ :=
      orient_arm_for_anchor marked ω x markHit.site True hx hmHit hne
    have hm' : contactWith (terminalSites b ω) (nominationArrivals route ω) = some markHit := by rwa [hb]
    have hqm' : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (b.trace ω)) := by rwa [hbSupport]
    have him' : Disjoint (TraceSegment.support (incoming.trace ω)) (TraceSegment.support (b.trace ω)) := by rwa [hbSupport]
    obtain ⟨p₁, p₂, hsites, hp₁, hp₂, cert, _, hEndL, hEndR, i, j, _, hj, _, hjSite, _, hRight, hRead₁, hRead₂⟩ :=
      entrance_fresh_ordered_certificate route incoming b ω inHit markHit gap true hi hm' h hqi.symm him' hqm'
    obtain ⟨l, _, _, _, _, _, _, _, hl, _, hrouteSite, _, _, _, _, _, _⟩ :=
      entrance_firstContact_splits route b ω markHit hm'
    have hRouteSite : ((successor ω)^[l] route.dart).head = markHit.site := congrArg Dart.head hrouteSite.symm
    have he := entrance_uniqueContactIndex b route ω hk hl (hkSite.trans hRouteSite.symm)
      hqm'.symm j hj (hjSite.trans hkSite.symm)
    refine ⟨⟨route, reverseStub route ω, gap, true⟩, inHit, markHit, p₁, p₂, Or.inl ⟨rfl, rfl⟩,
      hnSite ▸ hRight n (he.symm ▸ hAfter trivial) hn, cert, rfl, ?_, hsites, hp₁, hp₂, rfl, rfl, ?_⟩
    · simpa [EntranceLeftovers.markedContactAtSites, hRead₁] using hRead₂
    · intro s hs
      rcases hs with rfl | rfl
      · exact Or.inr (Or.inl hEndL)
      · exact Or.inr (Or.inr (hbOrient.elim (fun h ↦ Or.inl (hEndR.trans h)) (fun h ↦ Or.inr (hEndR.trans h))))
  · obtain ⟨b, hb, hbSupport, hbOrient, n, k, hn, hk, hnSite, hkSite, _, hBefore⟩ :=
      orient_arm_for_anchor marked ω x markHit.site False hx hmHit hne
    let a := reverseStub incoming ω
    have hm' : contactWith (terminalSites b ω) (nominationArrivals route ω) = some markHit := by rwa [hb]
    have hi' : contactWith (terminalSites a ω) (nominationArrivals route ω) = some inHit := by
      change contactWith (terminalSites (reverseStub incoming ω) ω) _ = _
      rwa [terminalSites_reverseStub_eq]
    have hbq : Disjoint (TraceSegment.support (b.trace ω)) (TraceSegment.support (route.trace ω)) := by
      rw [hbSupport]; exact hqm.symm
    have hqa : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (a.trace ω)) := by
      change Disjoint _ (TraceSegment.support ((reverseStub incoming ω).trace ω))
      rwa [reverse_support]
    have hba : Disjoint (TraceSegment.support (b.trace ω)) (TraceSegment.support (a.trace ω)) := by
      change Disjoint _ (TraceSegment.support ((reverseStub incoming ω).trace ω))
      rw [hbSupport, reverse_support]
      exact him.symm
    obtain ⟨p₁, p₂, hsites, hp₁, hp₂, cert, hEnds, hEndL, hEndR, i, j, hi, _, hiSite, _, hLeft, _, hRead₁, _⟩ :=
      entrance_fresh_ordered_certificate route b a ω markHit inHit gap false hm' hi' h hbq hba hqa
    obtain ⟨l, _, _, _, _, _, _, _, hl, _, hrouteSite, _, _, _, _, _, _⟩ :=
      entrance_firstContact_splits route b ω markHit hm'
    have hRouteSite : ((successor ω)^[l] route.dart).head = markHit.site := congrArg Dart.head hrouteSite.symm
    have he := entrance_uniqueContactIndex b route ω hk hl (hkSite.trans hRouteSite.symm)
      hbq i hi (hiSite.trans hkSite.symm)
    let out := Surgery.switch (Surgery.switch ω markHit.site p₁) inHit.site p₂
    have hEnds' : reverseStub b out = incoming := hEnds.trans (LocalCounts.otherEnd_otherEnd incoming ω)
    have hEq : terminalSites incoming out = terminalSites b out :=
      hEnds' ▸ terminalSites_reverseStub_eq b out
    refine ⟨⟨route, reverseStub route ω, gap, false⟩, markHit, inHit, p₁, p₂, Or.inr ⟨rfl, rfl⟩,
      ?_, ?_, rfl, ?_, hsites, hp₁, hp₂, rfl, rfl, ?_⟩
    · rw [hEq]
      exact hnSite ▸ hLeft n (he.symm ▸ hBefore (fun h ↦ h))
    · rw [hEq]
      exact cert
    · change (EntranceLeftovers.fresh ⟨route, reverseStub route ω, gap, false⟩).markedContactAtSites
          ω out (terminalSites incoming out) = _
      rw [hEq]
      simp [EntranceLeftovers.markedContactAtSites, hRead₁, out]
    · intro s hs
      rcases hs with rfl | rfl
      · right; right
        rcases hbOrient with h | h
        · exact Or.inr (hEndL.trans (congrArg (fun b ↦ reverseStub b ω) h))
        · exact Or.inl ((hEndL.trans (congrArg (fun b ↦ reverseStub b ω) h)).trans
            (LocalCounts.otherEnd_otherEnd marked ω))
      · exact Or.inr (Or.inl hEndR)

/-- The fresh two-switch witness is decoded from the first active arrival
of the actual modified outer trace. Both contact orders replay the same
old incoming prefix up to the local boundary dart. -/
theorem entrance_fresh_decoded_field {outer inside active : Finset Vertex}
    (start : CutStub outer) (route incoming marked : CutStub inside) (ω : Config)
    (inHit markHit : Arrival) (gap : ℕ)
    (hi : contactWith (terminalSites incoming ω) (nominationArrivals route ω) = some inHit)
    (hm : contactWith (terminalSites marked ω) (nominationArrivals route ω) = some markHit)
    (hqi : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (incoming.trace ω)))
    (hqm : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (marked.trace ω)))
    (him : Disjoint (TraceSegment.support (incoming.trace ω)) (TraceSegment.support (marked.trace ω)))
    {x : Vertex} (hx : x ∈ terminalSites marked ω) (hne : x ≠ markHit.site) (hanchor : x ∈ active)
    (hinside : inside ⊆ outer) (m : ℕ) (hentry : (successor ω)^[m] start.dart = incoming.dart)
    (hprior : ∀ n < m, let d := (successor ω)^[n] start.dart
      d.head ∈ outer ∧ d.head ∉ active ∧ d.head ≠ inHit.site ∧ d.head ≠ markHit.site) :
    ∃ (record : TwoSwitchRecord inside) (leftHit rightHit : Arrival) (p₁ p₂ : Pairing),
      ((leftHit = inHit ∧ rightHit = markHit) ∨ (leftHit = markHit ∧ rightHit = inHit)) ∧
      let output := Surgery.switch (Surgery.switch ω leftHit.site p₁) rightHit.site p₂
      ω ∈ entranceDecodedFields active start output (.fresh record) ∧
      record.left = route ∧ entranceMarkedContact active start ω output (.fresh record) = some markHit ∧
      leftHit.site ≠ rightHit.site ∧ p₁ ≠ ω leftHit.site ∧ p₂ ≠ ω rightHit.site ∧
      record.right = reverseStub route ω ∧ record.gap = gap ∧
      (∀ s, s = record.left ∨ s = record.right →
        reverseStub s output = incoming ∨ reverseStub s output = reverseStub incoming ω ∨
        reverseStub s output = marked ∨ reverseStub s output = reverseStub marked ω) ∧
      ∃ arriving, firstActiveArrival active start output = some arriving ∧ arriving.head ∈ inside := by
  obtain ⟨record, leftHit, rightHit, p₁, p₂, hcase, hx', ⟨cert⟩, hroute, hmark,
    hsites, hp₁, hp₂, hright, hgap, hends⟩ :=
    entrance_fresh_anchor_certificate route incoming marked ω inHit markHit gap hi hm hqi hqm him hx hne
  let mid := Surgery.switch ω leftHit.site p₁
  let out := Surgery.switch mid rightHit.site p₂
  have havoid (n : ℕ) (hn : n < m) :
      ((successor ω)^[n] start.dart).head ≠ leftHit.site ∧
      ((successor ω)^[n] start.dart).head ≠ rightHit.site := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hprior n hn).2.2
    · exact ⟨(hprior n hn).2.2.2, (hprior n hn).2.2.1⟩
  have hreplay (n : ℕ) : n ≤ m → (successor out)^[n] start.dart = (successor ω)^[n] start.dart := by
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have ⟨h₁, h₂⟩ := havoid n (by omega)
      rw [iterate_succ_apply', iterate_succ_apply', ih (by omega)]
      exact (successor_switch_eq_of_ne mid rightHit.site p₂ _ h₂).trans
        (successor_switch_eq_of_ne ω leftHit.site p₁ _ h₁)
  have hstart : (successor out)^[m] start.dart = incoming.dart := (hreplay m le_rfl).trans hentry
  have hprefix (n : ℕ) (hn : n < m) :
      ((successor out)^[n] start.dart).head ∈ outer ∧ ((successor out)^[n] start.dart).head ∉ active := by
    rw [hreplay n hn.le]
    exact ⟨(hprior n hn).1, (hprior n hn).2.1⟩
  rw [terminalSites_eq_readSites] at hx'
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hx'
  obtain ⟨i, hi, harrive, hjoined⟩ := entranceJoined_of_anchored_passage start incoming out hinside m j
    (Finset.mem_range.mp hj) hstart hprefix (he.symm ▸ hanchor)
  refine ⟨record, leftHit, rightHit, p₁, p₂, hcase,
    entranceDecodedFields_fresh_of_anchored_passage start record incoming ω out hinside m j
      (Finset.mem_range.mp hj) hstart hprefix (he.symm ▸ hanchor) cert, hroute, ?_, hsites, hp₁, hp₂,
      hright, hgap, hends, _, harrive, incoming.head_before_exitIndex out (hi.trans_lt (Finset.mem_range.mp hj))⟩
  change entranceMarkedContact active start ω out (.fresh record) = _
  simp only [entranceMarkedContact, hjoined]
  exact hmark

end Lorentz.Exposure
