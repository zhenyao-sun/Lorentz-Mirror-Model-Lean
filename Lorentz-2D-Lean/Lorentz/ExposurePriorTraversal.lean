module

public import Lorentz.ExposureWitnessRecovery

@[expose] public section

namespace Lorentz.Exposure

open Function Surgery LocalCounts

/-- Both cases use route-window leftover stubs, and the opposite ends
are endpoints of the original two arms. -/
def EntranceLeftovers.FitsRoute {inside : Finset Vertex}
    (record : EntranceLeftovers inside) (old output : Config) (route incoming marked : CutStub inside)
    (gap : ℕ) : Prop :=
  let End (s : CutStub inside) := reverseStub s output = incoming ∨
    reverseStub s output = reverseStub incoming old ∨ reverseStub s output = marked ∨
    reverseStub s output = reverseStub marked old
  match record with
  | .earlier s => (s = route ∨ s = reverseStub route old) ∧ End s
  | .fresh r => r.left = route ∧ r.right = reverseStub route old ∧ r.gap = gap ∧ End r.left ∧ End r.right

private theorem terminal_bond_has_inside_end {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    {d : Dart} (hd : d ∈ a.trace ω) : d.head ∈ inside ∨ d.tail ∈ inside := by
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem hd
  rw [a.trace_getElem] at he
  rw [← he]
  rw [a.trace_length] at hn
  by_cases h : n < a.exitIndex ω
  · exact Or.inl (a.head_before_exitIndex ω h)
  · have he : n = a.exitIndex ω := by omega
    rw [he]
    exact Or.inr (Surgery.CutStub.iterate_tail_inside a ω _ (a.exitIndex_pos ω) le_rfl)

/-- Use of any physical bond of a local terminal path before a later
entry entails a complete earlier traversal. The recovered orientation
and the entry index refer to the original outer trace. -/
theorem entrance_earlier_traversal_of_shared_bond {outer inside : Finset Vertex}
    (hregion : inside ⊆ outer) (start : CutStub outer) (q : CutStub inside) (ω : Config)
    (m n : ℕ) (hnm : n < m) (hm : ((successor ω)^[m] start.dart).tail ∉ inside)
    (hshare : ((successor ω)^[n] start.dart).bond ∈ TraceSegment.support (q.trace ω)) :
    ∃ (ℓ : ℕ) (traversed : CutStub inside),
      (traversed = q ∨ traversed = reverseStub q ω) ∧
      ℓ ≤ n ∧ n ≤ ℓ + traversed.exitIndex ω ∧ ℓ + traversed.exitIndex ω < m ∧
      (successor ω)^[ℓ] start.dart = traversed.dart := by
  obtain ⟨d, hd, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hshare)
  have hloc : ((successor ω)^[n] start.dart).head ∈ inside ∨
      ((successor ω)^[n] start.dart).tail ∈ inside := by
    rcases (Dart.bond_eq_iff _ _).mp he with he | he
    · exact he ▸ terminal_bond_has_inside_end q ω hd
    · rcases terminal_bond_has_inside_end q ω hd with hh | hh
      · exact Or.inr (by simpa only [he, Dart.head_reverse] using hh)
      · rw [he] at hh
        exact Or.inl hh
  have hcut : ((successor ω)^[m-1] start.dart).head ∉ inside := by
    have h := hm
    rw [show m = (m-1)+1 by omega, iterate_succ_apply', successor_tail] at h
    exact h
  have hvisit : ∃ u, u ≤ n ∧ n ≤ u + 1 ∧ ((successor ω)^[u] start.dart).head ∈ inside := by
    rcases hloc with h | h
    · exact ⟨n, le_rfl, Nat.le_succ _, h⟩
    · have hn : n ≠ 0 := fun h0 ↦ start.tail_outside (hregion (by simpa [h0] using h))
      have h' := h
      rw [show n = (n-1)+1 by omega, iterate_succ_apply', successor_tail] at h'
      exact ⟨n-1, by omega, by omega, h'⟩
  obtain ⟨u, hu, hu', hvisit⟩ := hvisit
  obtain ⟨ℓ, traversed, hℓ, hentry, hD, hdone, _⟩ :=
    localPassage_at_visit hregion start ω (n := u) (J := m-1) (by omega) hvisit hcut
  let i := n-ℓ
  have hi : i ≤ traversed.exitIndex ω := by dsimp [i]; omega
  have hi' : i < (traversed.trace ω).length := by rw [traversed.trace_length]; omega
  have heq : (successor ω)^[i] traversed.dart = (successor ω)^[n] start.dart := by
    rw [hentry, ← iterate_add_apply, show i + ℓ = n by dsimp [i]; omega]
  have hd' : ((successor ω)^[n] start.dart) ∈ traversed.trace ω := by
    rw [← heq, ← traversed.trace_getElem ω i hi']
    exact List.getElem_mem _
  have hs := eq_or_reverse_of_shared_bond ω traversed q _ d hd' hd he.symm
  exact ⟨ℓ, traversed, hs, by omega, by omega, by omega, hentry.symm⟩

/-- A wholly inactive earlier prefix cannot have used any bond of a
local terminal path with an active interior visit. -/
theorem entrance_prior_avoids_active_path {outer inside active : Finset Vertex}
    (hregion : inside ⊆ outer) (start : CutStub outer) (q : CutStub inside) (ω : Config)
    (m : ℕ) (hm : ((successor ω)^[m] start.dart).tail ∉ inside)
    (hactive : ∃ x ∈ terminalSites q ω, x ∈ active)
    (hPrefix : ∀ n < m, ((successor ω)^[n] start.dart).head ∉ active) :
    ∀ n < m, ((successor ω)^[n] start.dart).bond ∉ TraceSegment.support (q.trace ω) := by
  intro n hn hshare
  obtain ⟨ℓ, q', hor, _, _, hdone, hentry⟩ :=
    entrance_earlier_traversal_of_shared_bond hregion start q ω m n hn hm hshare
  have heq : terminalSites q' ω = terminalSites q ω :=
    hor.elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ terminalSites_reverseStub_eq q ω)
  obtain ⟨x, hx, ha⟩ := hactive
  rw [← heq, terminalSites_eq_readSites] at hx
  obtain ⟨j, hj, hsite⟩ := Finset.mem_image.mp hx
  have hj' := Finset.mem_range.mp hj
  apply hPrefix (j+ℓ) (by omega)
  rw [iterate_add_apply, hentry, hsite]
  exact ha

/-- Bond simplicity of the outer terminal path excludes an earlier
traversal of the local path it is just entering. -/
theorem entrance_prior_avoids_incoming_path {outer inside : Finset Vertex}
    (hregion : inside ⊆ outer) (start : CutStub outer) (a : CutStub inside) (ω : Config)
    (m : ℕ) (hm : m ≤ start.exitIndex ω)
    (hentry : (successor ω)^[m] start.dart = a.dart) :
    ∀ n < m, ((successor ω)^[n] start.dart).bond ∉ TraceSegment.support (a.trace ω) := by
  intro n hn hshare
  obtain ⟨ℓ, q, hq, _, _, hdone, hentry'⟩ := entrance_earlier_traversal_of_shared_bond
    hregion start a ω m n hn (fun h ↦ a.tail_outside (hentry ▸ h)) hshare
  have heq : ∃ j ≤ q.exitIndex ω, ((successor ω)^[j] q.dart).bond = a.dart.bond := by
    rcases hq with rfl | rfl
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · refine ⟨(reverseStub a ω).exitIndex ω, le_rfl, ?_⟩
      change ((successor ω)^[(otherEnd a ω).exitIndex ω] (otherEnd a ω).dart).bond = a.dart.bond
      rw [exitIndex_otherEnd, iterate_otherEnd a ω _ le_rfl, Nat.sub_self, iterate_zero_apply, Dart.bond_reverse]
  obtain ⟨j, hj, hbond⟩ := heq
  have hlt : j + ℓ < m := by omega
  have hl : j + ℓ < (start.trace ω).length := by simp; omega
  have hm' : m < (start.trace ω).length := by simp; omega
  have he : (start.trace ω)[j + ℓ].bond = (start.trace ω)[m].bond := by
    rw [start.trace_getElem, start.trace_getElem, iterate_add_apply, hentry', hentry]
    exact hbond
  have eq := ((start.trace_bond_nodup ω).getElem_inj_iff (i := j+ℓ) (j := m)
    (hi := by simpa using hl) (hj := by simpa using hm')).mp (by simpa only [List.getElem_map] using he)
  omega

private theorem head_ne_contact_of_avoids {inside : Finset Vertex} (a b : CutStub inside)
    (ω : Config) {x : Vertex} (ha : x ∈ terminalSites a ω) (hb : x ∈ terminalSites b ω)
    (hdis : Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω)))
    (e : Dart) (hea : e.bond ∉ TraceSegment.support (a.trace ω))
    (heb : e.bond ∉ TraceSegment.support (b.trace ω)) : e.head ≠ x := by
  rw [terminalSites_eq_readSites] at ha hb
  obtain ⟨j, hj, hu⟩ := Finset.mem_image.mp ha
  obtain ⟨k, hk, hv⟩ := Finset.mem_image.mp hb
  let u := (successor ω)^[j] a.dart
  let v := (successor ω)^[k] b.dart
  obtain ⟨pre, post, _, ha'⟩ := terminal_trace_split_at_arrival a ω j (Finset.mem_range.mp hj)
  obtain ⟨pre', post', _, hb'⟩ := terminal_trace_split_at_arrival b ω k (Finset.mem_range.mp hk)
  change a.trace ω = pre ++ u :: successor ω u :: post at ha'
  change b.trace ω = pre' ++ v :: successor ω v :: post' at hb'
  have hmem {l : List Dart} {d : Dart} (h : d ∈ l) : d.bond ∈ TraceSegment.support l :=
    List.mem_toFinset.mpr (List.mem_map_of_mem h)
  obtain ⟨hne, hsep⟩ := contact_port_hypotheses_of_disjoint ω (a.trace ω) (b.trace ω)
    u v (by simp [ha']) (by simp [ha']) (by simp [hb']) (hu.trans hv.symm) hdis
  intro h
  rcases contact_consumes_bonds ω u v e (hu.trans hv.symm) (h.trans hu.symm) hne hsep with h | h | h | h
  · exact hea (h ▸ hmem (by simp [ha']))
  · exact heb (h ▸ hmem (by simp [hb']))
  · exact hea (h ▸ hmem (by simp [ha']))
  · exact heb (h ▸ hmem (by simp [hb']))

private theorem selected_contact_mem_both {inside : Finset Vertex} (a b : CutStub inside)
    (ω : Config) (hit : Arrival)
    (h : contactWith (terminalSites b ω) (nominationArrivals a ω) = some hit) :
    hit.site ∈ terminalSites a ω ∧ hit.site ∈ terminalSites b ω := by
  obtain ⟨j, k, v, _, _, _, _, _, hj, hk, hu, hv, hs, _, _, _, _⟩ :=
    entrance_firstContact_splits a b ω hit h
  rw [terminalSites_eq_readSites, terminalSites_eq_readSites]
  exact ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, congrArg Dart.head hu.symm⟩,
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, (congrArg Dart.head hv.symm).trans hs.symm⟩⟩

/-- An actual counted route through the selected local passage yields a
decoded entrance witness. Earlier use of the route selects the one-switch
case. Otherwise the first contacts yield the fresh case. In each case the
large-square prefix conditions follow from physical traversal and the old
absence of activity, with no separate replay premise. -/
theorem entrance_decoded_field_at_visit {outer inside oldActive : Finset Vertex}
    (activity : Finset Vertex → Finset Vertex) (start : CutStub outer)
    (incoming marked route : CutStub inside) (ω : Config) (gap : ℕ)
    (hinside : inside ⊆ outer) (m : ℕ) (hm : m ≤ start.exitIndex ω)
    (hentry : (successor ω)^[m] start.dart = incoming.dart)
    (hprefix : ∀ n < m, ((successor ω)^[n] start.dart).head ∈ outer ∧
      ((successor ω)^[n] start.dart).head ∉ oldActive)
    (hqi : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (incoming.trace ω)))
    (hqm : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (marked.trace ω)))
    (him : Disjoint (TraceSegment.support (incoming.trace ω)) (TraceSegment.support (marked.trace ω)))
    (hdelete : ∀ changed, activity changed ⊆ oldActive)
    {x : Vertex} (hx : x ∈ terminalSites marked ω) (hxActive : x ∈ oldActive)
    (hcontacts : ∀ q : CutStub inside, q = route ∨ q = reverseStub route ω →
      ∃ inHit markHit,
        contactWith (terminalSites incoming ω) (nominationArrivals q ω) = some inHit ∧
        contactWith (terminalSites marked ω) (nominationArrivals q ω) = some markHit ∧
        x ≠ markHit.site ∧ x ∈ activity {markHit.site} ∧ x ∈ activity {inHit.site, markHit.site}) :
    ∃ (changed : Finset Vertex) (output : Config) (record : EntranceLeftovers inside),
      changed.card ≤ 2 ∧ changed ⊆ inside ∧ (∀ y, y ∈ changed ↔ output y ≠ ω y) ∧
      ω ∈ entranceDecodedFields (activity changed) start output record ∧
      (route = record.route ∨ route = reverseStub record.route ω) ∧
      (∃ hit, entranceMarkedContact (activity changed) start ω output record = some hit ∧
        hit.site ∈ terminalSites route ω ∧ hit.site ∈ terminalSites marked ω) ∧
      record.FitsRoute ω output route incoming marked gap ∧
      ∃ arriving, firstActiveArrival (activity changed) start output = some arriving ∧ arriving.head ∈ inside := by
  classical
  have htail : ((successor ω)^[m] start.dart).tail ∉ inside := by
    rw [hentry]
    exact incoming.tail_outside
  have hM := entrance_prior_avoids_active_path hinside start marked ω m htail
    ⟨x, hx, hxActive⟩ (fun n hn ↦ (hprefix n hn).2)
  by_cases hearlier : ∃ n < m, ((successor ω)^[n] start.dart).bond ∈ TraceSegment.support (route.trace ω)
  · obtain ⟨n, hn, hshare⟩ := hearlier
    obtain ⟨ℓ, q, hq, _, _, hDone, hEnter⟩ :=
      entrance_earlier_traversal_of_shared_bond hinside start route ω m n hn htail hshare
    let outgoing := reverseStub q ω
    have hflip : outgoing = route ∨ outgoing = reverseStub route ω := by
      rcases hq with hq | hq
      · exact Or.inr (congrArg (fun s ↦ reverseStub s ω) hq)
      · exact Or.inl ((congrArg (fun s ↦ reverseStub s ω) hq).trans (otherEnd_otherEnd route ω))
    obtain ⟨_, hit, _, hfirst, hne, hxRetain, _⟩ := hcontacts outgoing hflip
    have hOutSupport : TraceSegment.support (outgoing.trace ω) = TraceSegment.support (route.trace ω) := by
      rcases hflip with h | h
      · rw [h]
      · rw [h, reverse_support]
    have houtM : Disjoint (TraceSegment.support (outgoing.trace ω)) (TraceSegment.support (marked.trace ω)) := by
      rwa [hOutSupport]
    have hQ := entrance_prior_avoids_incoming_path hinside start q ω ℓ (by omega) hEnter
    have hSite := selected_contact_mem_both outgoing marked ω hit hfirst
    have hprior (j : ℕ) (hj : j < ℓ) : let e := (successor ω)^[j] start.dart
        e.head ∈ outer ∧ e.head ∉ activity {hit.site} ∧ e.head ≠ hit.site := by
      have hjm : j < m := by omega
      exact ⟨(hprefix j hjm).1, fun h ↦ (hprefix j hjm).2 (hdelete _ h),
        head_ne_contact_of_avoids outgoing marked ω hSite.1 hSite.2 houtM _
          (by
            change _ ∉ TraceSegment.support ((reverseStub q ω).trace ω)
            rw [reverse_support]
            exact hQ j hj) (hM j hjm)⟩
    have hEnter' : (successor ω)^[ℓ] start.dart = (reverseStub outgoing ω).dart := by
      rw [hEnter, show reverseStub outgoing ω = q from otherEnd_otherEnd q ω]
    obtain ⟨p, hp, hdecoded, hread, hend, harrive⟩ := entrance_earlier_decoded_field start outgoing marked ω hit hfirst houtM hx hne
      hxRetain hinside ℓ hEnter' hprior
    refine ⟨{hit.site}, Surgery.switch ω hit.site p, .earlier outgoing, by simp, ?_,
      ?_, hdecoded, ?_, ⟨hit, hread, ?_, hSite.2⟩, ⟨hflip, Or.inr (Or.inr hend)⟩, harrive⟩
    · exact Finset.singleton_subset_iff.mpr (marked.readSites_subset ω ((terminalSites_eq_readSites _ _) ▸ hSite.2))
    · intro y
      by_cases hy : y = hit.site
      · subst y
        simp [switch_at, hp]
      · simp [hy, switch_eq_of_ne _ _ _ _ hy]
    · rcases hflip with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by change route = reverseStub outgoing ω; rw [h]; exact (otherEnd_otherEnd route ω).symm)
    · rcases hflip with h | h
      · exact h ▸ hSite.1
      · rw [h, terminalSites_reverseStub_eq] at hSite
        exact hSite.1
  · obtain ⟨inHit, markHit, hFirst, hSecond, hne, _, hxRetain⟩ := hcontacts route (Or.inl rfl)
    have hI := entrance_prior_avoids_incoming_path hinside start incoming ω m hm hentry
    have hQ (j : ℕ) (hj : j < m) : ((successor ω)^[j] start.dart).bond ∉ TraceSegment.support (route.trace ω) :=
      fun h ↦ hearlier ⟨j, hj, h⟩
    have hSiteI := selected_contact_mem_both route incoming ω inHit hFirst
    have hSiteM := selected_contact_mem_both route marked ω markHit hSecond
    have hprior (j : ℕ) (hj : j < m) : let e := (successor ω)^[j] start.dart
        e.head ∈ outer ∧ e.head ∉ activity {inHit.site, markHit.site} ∧
          e.head ≠ inHit.site ∧ e.head ≠ markHit.site := by
      exact ⟨(hprefix j hj).1, fun h ↦ (hprefix j hj).2 (hdelete _ h),
        head_ne_contact_of_avoids route incoming ω hSiteI.1 hSiteI.2 hqi _ (hQ j hj) (hI j hj),
        head_ne_contact_of_avoids route marked ω hSiteM.1 hSiteM.2 hqm _ (hQ j hj) (hM j hj)⟩
    obtain ⟨record, leftHit, rightHit, p₁, p₂, hcase, hdecoded, hroute, hread, hsites, hp₁, hp₂,
      hright, hgap, hends, harrive⟩ := entrance_fresh_decoded_field
      start route incoming marked ω inHit markHit gap hFirst hSecond hqi hqm him hx hne hxRetain
      hinside m hentry hprior
    refine ⟨{inHit.site, markHit.site}, Surgery.switch (Surgery.switch ω leftHit.site p₁) rightHit.site p₂,
      .fresh record, Finset.card_le_two, ?_, ?_, hdecoded, Or.inl hroute.symm, ⟨markHit, hread, hSiteM.1, hSiteM.2⟩,
      ⟨hroute, hright, hgap, hends _ (Or.inl rfl), hends _ (Or.inr rfl)⟩, harrive⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact route.readSites_subset ω ((terminalSites_eq_readSites _ _) ▸ hSiteI.1)
      · obtain rfl := Finset.mem_singleton.mp hy
        exact route.readSites_subset ω ((terminalSites_eq_readSites _ _) ▸ hSiteM.1)
    intro y
    have hset : ({inHit.site, markHit.site} : Finset Vertex) = {leftHit.site, rightHit.site} := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Finset.pair_comm _ _
    rw [hset]
    by_cases hyl : y = leftHit.site
    · subst y
      simp [switch_eq_of_ne _ _ _ _ hsites, switch_at, hp₁]
    by_cases hyr : y = rightHit.site
    · subst y
      simp [switch_at, hp₂]
    simp [hyl, hyr, switch_eq_of_ne _ _ _ _ hyr, switch_eq_of_ne _ _ _ _ hyl]

/-- The first fixed-depth visit determines the original local passage
used in the witness count. If the outer prefix is inactive through its
local exit, then the entire local read set is inactive. -/
theorem localPassage_at_fixed_visit_inactive {outer inside active : Finset Vertex}
    (hregion : inside ⊆ outer) (start : CutStub outer) (ω : Config)
    (depth : Point → ℝ) (low high : ℝ) (belongs : Point → Prop) {n J : ℕ}
    (hvisit : firstEntranceVisit start ω depth low high belongs = some n)
    (hneighborhood : ∀ (d : Dart) (t : ℝ), 0 ≤ t → t ≤ 1 → belongs (d.point t) → d.head ∈ inside)
    (hnJ : n ≤ J) (hout : ((successor ω)^[J] start.dart).head ∉ inside)
    (hInactive : ∀ k ≤ J, ((successor ω)^[k] start.dart).head ∉ active) :
    ∃ (m : ℕ) (localPath : CutStub inside), m ≤ n ∧
      (successor ω)^[m] start.dart = localPath.dart ∧
      n - m < localPath.exitIndex ω ∧ m + localPath.exitIndex ω ≤ J ∧
      ((successor ω)^[n - m] localPath.dart) = (successor ω)^[n] start.dart ∧
      Disjoint (terminalSites localPath ω) active := by
  obtain ⟨m, localPath, hmn, hentry, htime, hexit, hd⟩ := localPassage_at_fixed_visit
    hregion start ω depth low high belongs hvisit hneighborhood hnJ hout
  refine ⟨m, localPath, hmn, hentry.symm, htime, hexit, hd, Finset.disjoint_left.mpr ?_⟩
  intro x hx
  rw [terminalSites_eq_readSites] at hx
  obtain ⟨k, hk, hsite⟩ := Finset.mem_image.mp hx
  have hk' := Finset.mem_range.mp hk
  have hbad := hInactive (k + m) (by omega)
  rwa [iterate_add_apply, ← hentry, hsite] at hbad

end Lorentz.Exposure
