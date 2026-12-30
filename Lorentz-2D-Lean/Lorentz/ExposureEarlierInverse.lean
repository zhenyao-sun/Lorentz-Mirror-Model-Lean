module

public import Lorentz.ExposureForwardSwitch

@[expose] public section

namespace Lorentz.Exposure

open Function Surgery

theorem trace_suffix_index {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    {pre post : List Dart} (h : a.trace ω = pre ++ post) {d : Dart} (hd : d ∈ post) :
    ∃ n, pre.length ≤ n ∧ n < (a.trace ω).length ∧ (successor ω)^[n] a.dart = d := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hd
  have hn : i + pre.length < (a.trace ω).length := by rw [h, List.length_append]; omega
  have hn' : i + pre.length < (pre ++ post).length := h ▸ hn
  have hget := congrArg (fun xs : List Dart ↦ xs[i + pre.length]?) h
  simp only [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hn', Option.some.injEq] at hget
  refine ⟨i + pre.length, by omega, hn, ?_⟩
  rw [← a.trace_getElem ω _ hn, hget, ← List.getElem_append_right' pre hi]
  exact he

theorem trace_inside_arrival_index {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    {n : ℕ} (hn : n < (a.trace ω).length) (h : ((successor ω)^[n] a.dart).head ∈ inside) :
    n < a.exitIndex ω := by
  rw [a.trace_length] at hn
  by_contra! hle
  have he : n = a.exitIndex ω := by omega
  exact a.head_exitIndex ω (he ▸ h)

private theorem terminalSites_mem_index {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    (n : ℕ) (hn : n < a.exitIndex ω) : ((successor ω)^[n] a.dart).head ∈ terminalSites a ω := by
  rw [terminalSites_eq_readSites]
  exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩

theorem terminalSites_of_incident {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    {d : Dart} (hd : d ∈ a.trace ω) {x : Vertex} (hx : x ∈ inside)
    (hsite : d.tail = x ∨ d.head = x) : x ∈ terminalSites a ω := by
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem hd
  rw [a.trace_getElem] at he
  subst d
  rcases hsite with hh | rfl
  · cases n with
    | zero =>
      rw [iterate_zero_apply] at hh
      exact (a.tail_outside (hh.symm ▸ hx)).elim
    | succ n =>
      rw [iterate_succ_apply', successor_tail] at hh
      exact hh ▸ terminalSites_mem_index a ω n (by rw [a.trace_length] at hn; omega)
  · exact terminalSites_mem_index a ω n (trace_inside_arrival_index a ω hn hx)

private theorem arrivals_drop_side {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    {n : ℕ} {w : Arrival} (hw : w ∈ (nominationArrivals a ω).drop n) :
    ∃ j, n ≤ j ∧ j < a.exitIndex ω ∧ (successor ω)^[j] a.dart = w.dart := by
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hw
  rw [List.getElem_drop, nominationArrivals_getElem] at he
  refine ⟨n + j, by omega, ?_, congrArg Arrival.dart he⟩
  simp only [List.length_drop, nominationArrivals_length] at hj
  omega

theorem arrival_in_suffix {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    {i j : ℕ} (hij : i ≤ j) (hj : j < a.exitIndex ω) :
    ∃ w ∈ (nominationArrivals a ω).drop i, w.site = ((successor ω)^[j] a.dart).head := by
  have hidx : j-i < ((nominationArrivals a ω).drop i).length := by
    simp only [List.length_drop, nominationArrivals_length]
    omega
  refine ⟨_, List.getElem_mem hidx, ?_⟩
  rw [List.getElem_drop, nominationArrivals_getElem, Nat.add_sub_of_le hij]
  rfl

private theorem arrival_prefix_avoids {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    {j : ℕ} (hj : j < a.exitIndex ω) (x : Vertex)
    (hunique : ∀ n < a.exitIndex ω, ((successor ω)^[n] a.dart).head = x → n = j) :
    x ∉ ((nominationArrivals a ω).take j).map Arrival.site := by
  intro h
  obtain ⟨w, hw, hs⟩ := List.mem_map.mp h
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem hw
  rw [List.getElem_take, nominationArrivals_getElem] at he
  simp only [List.length_take, nominationArrivals_length, Nat.min_eq_left hj.le] at hn
  exact (Nat.ne_of_lt hn) (hunique n (hn.trans hj) ((congrArg Arrival.site he).trans hs))

/-- In the earlier traversal case, the switch at the first erased contact
has a genuine inverse certificate on the oriented leftover. The original
erasure's strict prefix misses the anchored passage in the output, and
the new suffix consists of sites on the original marked path. -/
theorem entrance_oneSwitch_contact_certificate {inside : Finset Vertex}
    (route arm : CutStub inside) (ω : Config) (hit : Arrival)
    (hfirst : contactWith (terminalSites arm ω) (nominationArrivals route ω) = some hit)
    (hdis : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (arm.trace ω))) :
    ∃ (p : Pairing) (k : ℕ), k < arm.exitIndex ω ∧
      ((successor ω)^[k] arm.dart).head = hit.site ∧
      p = crossPairing (ω hit.site) hit.dart.direction.opposite
        ((successor ω)^[k] arm.dart).direction.opposite ∧ p ≠ ω hit.site ∧
      Nonempty (ContactPrefix (terminalSites (reverseStub route ω) (Surgery.switch ω hit.site p))
        (nominationArrivals route (Surgery.switch ω hit.site p)) hit) ∧
      (∀ n < k, ((successor ω)^[n] arm.dart).head ∈
        terminalSites (reverseStub route ω) (Surgery.switch ω hit.site p)) ∧
      (∀ extra target : Finset Vertex,
        contactWith (terminalSites arm ω ∪ extra) (nominationArrivals route ω) = some hit →
        hit.site ∈ target →
        (∀ x ∈ target, x ∈ terminalSites arm ω ∪ extra ∨
          ∃ w ∈ (nominationArrivals route ω).drop hit.time, w.site = x) →
        Nonempty (ContactPrefix target (nominationArrivals route (Surgery.switch ω hit.site p)) hit)) ∧
      reverseStub route (Surgery.switch ω hit.site p) = reverseStub arm ω := by
  classical
  obtain ⟨j, k, v, rp, rq, bp, bq, htime, hj, hk, hu, hv, hs, hrplen, hbplen, hr, hb⟩ :=
    entrance_firstContact_splits route arm ω hit hfirst
  let p := crossPairing (ω hit.site) hit.dart.direction.opposite v.direction.opposite
  let out := Surgery.switch ω hit.site p
  let R := reverseStub route ω
  let old := nominationArrivals route ω
  let new := nominationArrivals route out
  let pre := old.take j
  let oldAfter := old.drop (j+1)
  let newAfter := new.drop (j+1)
  have hsite : ((successor ω)^[j] route.dart).head = ((successor ω)^[k] arm.dart).head := by
    rw [← hu, ← hv]
    exact hs
  have huniqR (n : ℕ) (hn : n < route.exitIndex ω)
      (h : ((successor ω)^[n] route.dart).head = hit.site) : n = j :=
    entrance_uniqueContactIndex route arm ω hj hk hsite hdis n hn (by simpa only [← hu, Arrival.site] using h)
  have huniqB (n : ℕ) (hn : n < arm.exitIndex ω)
      (h : ((successor ω)^[n] arm.dart).head = hit.site) : n = k :=
    entrance_uniqueContactIndex arm route ω hk hj hsite.symm hdis.symm n hn
      (by simpa only [← hv, ← hs] using h)
  have hbefore (n : ℕ) (hn : n < j) : ((successor ω)^[n] route.dart).head ≠ hit.site :=
    fun h ↦ (Nat.ne_of_lt hn) (huniqR n (hn.trans hj) h)
  have hpreUpdate : new.take (j+1) = old.take (j+1) :=
    nominationArrivals_take_update route ω hit.site p hj hbefore
  have hj' : j < old.length := by simpa [old] using hj
  have hget : old[j] = hit := by
    rw [nominationArrivals_getElem, ← hu, ← htime]
  have htake : pre ++ [hit] = old.take (j+1) := by
    simpa only [pre, hget] using List.take_append_getElem hj'
  have hold : old = pre ++ hit :: oldAfter := by
    rw [← List.singleton_append, ← List.append_assoc, htake, List.take_append_drop]
  have hnew : new = pre ++ hit :: newAfter := by
    rw [← List.singleton_append, ← List.append_assoc, htake, ← hpreUpdate, List.take_append_drop]
  have hbefore' : hit.site ∉ pre.map Arrival.site := arrival_prefix_avoids route ω hj _ huniqR
  have hafter' : hit.site ∉ oldAfter.map Arrival.site := by
    intro h
    obtain ⟨w, hw, he⟩ := List.mem_map.mp h
    obtain ⟨n, hn, hn', hd⟩ := arrivals_drop_side route ω hw
    exact (by omega : n ≠ j) (huniqR n hn' ((congrArg Dart.head hd).trans he))
  obtain ⟨hp, hL, hR⟩ := entrance_oneSwitch_traces route arm ω hit.dart v rp rq bp bq hr hb hs hdis
  change route.trace out = _ at hL
  change R.trace out = _ at hR
  have hhitOld : hit.site ∈ inside := by
    rw [← show ((successor ω)^[j] route.dart).head = hit.site from congrArg Dart.head hu.symm]
    exact route.head_before_exitIndex ω hj
  have hhitNew : hit.site ∈ terminalSites R out := by
    apply terminalSites_of_incident R out (d := (successor ω hit.dart).reverse)
      (by simp [hR]) hhitOld
    exact Or.inr (by simp [Arrival.site])
  have hnewSites : ∀ x ∈ terminalSites R out,
      x ∈ terminalSites arm ω ∨ ∃ w ∈ oldAfter, w.site = x := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have hinside := terminal_dropLast_head_inside R out hd
    have hd' := List.mem_of_mem_dropLast hd
    rw [hR] at hd'
    rcases List.mem_append.mp hd' with hd' | hd'
    · right
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd'
      obtain ⟨n, hn, hn', hed⟩ := trace_suffix_index route ω
        (show route.trace ω = (rp ++ [hit.dart, successor ω hit.dart]) ++ rq by simp [hr, List.append_assoc])
        (List.mem_reverse.mp he)
      simp only [List.length_append, List.length_cons, List.length_nil, hrplen] at hn
      have hn₀ : 0 < n := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn₀)
      have htail := congrArg Dart.tail hed
      rw [iterate_succ_apply', successor_tail] at htail
      rw [Dart.head_reverse]
      obtain ⟨w, hw, heq⟩ := arrival_in_suffix route ω (i := j+1) (j := m) (by omega)
        (by rw [route.trace_length] at hn'; omega)
      exact ⟨w, hw, heq.trans htail⟩
    · left
      rcases List.mem_cons.mp hd' with rfl | hd'
      · have hh := terminalSites_mem_index arm ω k hk
        rw [← hv, ← hs] at hh
        simpa [Arrival.site] using hh
      · rcases List.mem_cons.mp hd' with rfl | hd'
        · exact terminalSites_of_incident arm ω (d := v) (by simp [hb]) hinside (Or.inl (by simp))
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd'
          exact terminalSites_of_incident arm ω (hb ▸ List.mem_append_left _ (List.mem_reverse.mp he))
            hinside (Or.inl (by simp))
  have hreplace : ∀ w ∈ newAfter, w.site ≠ hit.site ∧ w.site ∈ terminalSites arm ω := by
    intro w hw
    obtain ⟨n, hn, hn', he⟩ := arrivals_drop_side route out hw
    have hnTrace : n < (route.trace out).length := by simp; omega
    have hm : w.dart ∈ successor ω v :: bq := by
      have hde : (route.trace out)[n] = w.dart := (route.trace_getElem out n hnTrace).trans he
      have hform : route.trace out = (rp ++ [hit.dart]) ++ successor ω v :: bq := by
        simpa only [List.append_assoc, List.singleton_append] using hL
      have hidx : ((rp ++ [hit.dart]).length ≤ n) := by simp [hrplen]; omega
      have hget : (route.trace out)[n]? = some w.dart := by rw [List.getElem?_eq_getElem hnTrace, hde]
      rw [hform, List.getElem?_append_right hidx] at hget
      exact List.mem_of_getElem? hget
    obtain ⟨m, hm', hmTrace, hme⟩ := trace_suffix_index arm ω
      (show arm.trace ω = (bp ++ [v]) ++ successor ω v :: bq by simp [hb, List.append_assoc]) hm
    have hmSite : ((successor ω)^[m] arm.dart).head = w.site := congrArg Dart.head hme
    have hwInside : w.site ∈ inside := by
      change w.dart.head ∈ inside
      rw [← congrArg Dart.head he]
      exact route.head_before_exitIndex out hn'
    have hmExit := trace_inside_arrival_index arm ω hmTrace (hmSite.symm ▸ hwInside)
    exact ⟨fun hc ↦ by have := huniqB m hmExit (hmSite.trans hc); simp [hbplen] at hm'; omega,
      hmSite ▸ terminalSites_mem_index arm ω m hmExit⟩
  refine ⟨p, k, hk, by rw [← hv, ← hs], by rw [← hv], hp, ⟨?_⟩, ?_, ?_, ?_⟩
  · change ContactPrefix (terminalSites R out) new hit
    rw [hnew]
    exact ContactPrefix.of_firstContact_changed_target pre oldAfter newAfter hit hbefore' hafter'
      (hold ▸ hfirst) hhitNew hnewSites (fun w hw ↦ ⟨(hreplace w hw).1, Or.inl (hreplace w hw).2⟩)
  · intro n hn
    let e := (successor ω)^[n + 1] arm.dart
    have he : e ∈ v :: bp.reverse := by
      rcases (Nat.succ_le_of_lt hn).eq_or_lt with he | he
      · exact List.mem_cons.mpr (Or.inl (by
          change (successor ω)^[n+1] arm.dart = v
          rw [show n+1 = k from he, hv]))
      · have hm : n + 1 < bp.length := by omega
        have hm' : n + 1 < (arm.trace ω).length := by simp; omega
        have hg := List.getElem_append_left' hm (v :: successor ω v :: bq)
        have hopt := congrArg (fun l : List Dart ↦ l[n + 1]?) hb
        have hidx : n + 1 < (bp ++ v :: successor ω v :: bq).length := hb ▸ hm'
        simp only [List.getElem?_eq_getElem hm', List.getElem?_eq_getElem hidx, Option.some.injEq] at hopt
        rw [arm.trace_getElem, ← hg] at hopt
        have hmem : e ∈ bp := by
          change (successor ω)^[n+1] arm.dart ∈ bp
          rw [hopt]
          exact List.getElem_mem hm
        exact List.mem_cons_of_mem _ (List.mem_reverse.mpr hmem)
    have he' : e.reverse ∈ R.trace out := by
      rw [hR]
      rcases List.mem_cons.mp he with rfl | he
      · simp
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨e, he, rfl⟩)))
    have htail : e.tail = ((successor ω)^[n] arm.dart).head := by
      change ((successor ω)^[n+1] arm.dart).tail = _
      rw [iterate_succ_apply', successor_tail]
    exact terminalSites_of_incident R out he' (arm.head_before_exitIndex ω (hn.trans hk))
      (Or.inr ((Dart.head_reverse e).trans htail))
  · intro extra target hFirst hBase hTarget
    change Nonempty (ContactPrefix target new hit)
    rw [hnew]
    have hsites (x : Vertex) (hx : x ∈ target) :
        x ∈ terminalSites arm ω ∪ extra ∨ ∃ w ∈ oldAfter, w.site = x := by
      simpa only [oldAfter, old, htime] using hTarget x hx
    exact ⟨ContactPrefix.of_firstContact_changed_target pre oldAfter newAfter hit hbefore' hafter'
      (hold ▸ hFirst) hBase hsites (fun w hw ↦ ⟨(hreplace w hw).1,
        Or.inl (Finset.mem_union_left _ (hreplace w hw).2)⟩)⟩
  · apply entrance_end_eq_of_trace_suffix route arm out ω (rp ++ [hit.dart]) (bp ++ [v])
      (successor ω v :: bq) (by simp)
    · simpa only [List.append_assoc, List.singleton_append] using hL
    · simpa only [List.append_assoc, List.singleton_append] using hb

theorem terminalSites_reverseStub_eq {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    terminalSites (reverseStub a ω) ω = terminalSites a ω := by
  ext x
  constructor
  · intro hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have hin := terminal_dropLast_head_inside (reverseStub a ω) ω he
    have he' := List.mem_of_mem_dropLast he
    rw [reverseStub_trace] at he'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he'
    exact terminalSites_of_incident a ω (List.mem_reverse.mp hd) hin (Or.inl (Dart.head_reverse _).symm)
  · intro hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have he' : e.reverse ∈ (reverseStub a ω).trace ω := by
      rw [reverseStub_trace]
      exact List.mem_map.mpr ⟨e, List.mem_reverse.mpr (List.mem_of_mem_dropLast he), rfl⟩
    exact terminalSites_of_incident (reverseStub a ω) ω he' (terminal_dropLast_head_inside a ω he)
      (Or.inl rfl)

/-- With the earlier route oriented from its outgoing window, the
marked arm can be oriented so that the switched path contains the given
anchor. The same pairing carries the actual inverse certificate. -/
theorem entrance_oneSwitch_anchor_certificate {inside : Finset Vertex}
    (route arm : CutStub inside) (ω : Config) (hit : Arrival) {x : Vertex}
    (hfirst : contactWith (terminalSites arm ω) (nominationArrivals route ω) = some hit)
    (hdis : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (arm.trace ω)))
    (hx : x ∈ terminalSites arm ω) (hne : x ≠ hit.site) :
    ∃ p : Pairing, p ≠ ω hit.site ∧
      x ∈ terminalSites (reverseStub route ω) (Surgery.switch ω hit.site p) ∧
      Nonempty (ContactPrefix (terminalSites (reverseStub route ω) (Surgery.switch ω hit.site p))
        (nominationArrivals route (Surgery.switch ω hit.site p)) hit) ∧
      (reverseStub route (Surgery.switch ω hit.site p) = arm ∨
        reverseStub route (Surgery.switch ω hit.site p) = reverseStub arm ω) := by
  obtain ⟨j, k, v, _, _, _, _, _, hj, hk, hu, hv, hs, _, _, _, _⟩ :=
    entrance_firstContact_splits route arm ω hit hfirst
  have hsite : ((successor ω)^[k] arm.dart).head = hit.site := by rw [← hv, ← hs]
  have hsiteRoute : ((successor ω)^[j] route.dart).head = hit.site := congrArg Dart.head hu.symm
  obtain ⟨n, hn, hnSite⟩ := Finset.mem_image.mp ((terminalSites_eq_readSites _ _) ▸ hx)
  have hn' := Finset.mem_range.mp hn
  rcases lt_or_gt_of_ne (fun h : n = k ↦ hne (hnSite.symm.trans (h ▸ hsite))) with hlt | hgt
  · obtain ⟨p, k', hk', hkSite, _, hp, hc, hAnchor, _, hend⟩ :=
      entrance_oneSwitch_contact_certificate route arm ω hit hfirst hdis
    have hEq := entrance_uniqueContactIndex arm route ω hk hj (hsite.trans hsiteRoute.symm)
      hdis.symm k' hk' (hkSite.trans hsite.symm)
    exact ⟨p, hp, hnSite ▸ hAnchor n (hEq.symm ▸ hlt), hc, Or.inr hend⟩
  · let rev := reverseStub arm ω
    have hsites : terminalSites rev ω = terminalSites arm ω := terminalSites_reverseStub_eq arm ω
    have hfirst' : contactWith (terminalSites rev ω) (nominationArrivals route ω) = some hit := by
      rwa [hsites]
    have hdis' : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (rev.trace ω)) := by
      unfold rev TraceSegment.support
      rw [reverseStub_trace, List.map_map]
      simpa only [TraceSegment.support, Function.comp_def, Dart.bond_reverse, List.map_reverse,
        List.toFinset_reverse] using hdis
    have hcontact := reversed_arrival_index arm ω hk
    change arm.exitIndex ω - (k+1) < rev.exitIndex ω ∧
      ((successor ω)^[arm.exitIndex ω - (k+1)] rev.dart).head = _ at hcontact
    obtain ⟨m, hm, hmSite⟩ := (terminal_suffix_eq_reverse_prefix arm ω hk x).mp ⟨n, hgt, hn', hnSite⟩
    obtain ⟨p, k', hk', hkSite, _, hp, hc, hAnchor, _, hend⟩ :=
      entrance_oneSwitch_contact_certificate route rev ω hit hfirst' hdis'
    have hEq := entrance_uniqueContactIndex rev route ω hcontact.1 hj
      (hcontact.2.trans (hsite.trans hsiteRoute.symm)) hdis'.symm k' hk'
      (hkSite.trans (hcontact.2.trans hsite).symm)
    exact ⟨p, hp, hmSite ▸ hAnchor m (hEq.symm ▸ hm), hc, Or.inl (hend.trans (LocalCounts.otherEnd_otherEnd arm ω))⟩

/-- The earlier traversal, its first erased contact and the retained
anchor give an actual successful record in the modified-arrival decoder.
The large-square prefix is replayed from the original configuration. -/
theorem entrance_earlier_decoded_field {outer inside active : Finset Vertex}
    (start : CutStub outer) (route arm : CutStub inside) (ω : Config) (hit : Arrival)
    (hfirst : contactWith (terminalSites arm ω) (nominationArrivals route ω) = some hit)
    (hdis : Disjoint (TraceSegment.support (route.trace ω)) (TraceSegment.support (arm.trace ω)))
    {x : Vertex} (hx : x ∈ terminalSites arm ω) (hne : x ≠ hit.site) (hanchor : x ∈ active)
    (hinside : inside ⊆ outer) (m : ℕ)
    (hentry : (successor ω)^[m] start.dart = (reverseStub route ω).dart)
    (hprior : ∀ n < m, let d := (successor ω)^[n] start.dart
      d.head ∈ outer ∧ d.head ∉ active ∧ d.head ≠ hit.site) :
    ∃ p : Pairing, p ≠ ω hit.site ∧
      ω ∈ entranceDecodedFields active start (Surgery.switch ω hit.site p) (.earlier route) ∧
      entranceMarkedContact active start ω (Surgery.switch ω hit.site p) (.earlier route) = some hit ∧
      (reverseStub route (Surgery.switch ω hit.site p) = arm ∨
        reverseStub route (Surgery.switch ω hit.site p) = reverseStub arm ω) ∧
      ∃ arriving, firstActiveArrival active start (Surgery.switch ω hit.site p) = some arriving ∧
        arriving.head ∈ inside := by
  obtain ⟨p, hp, hx', ⟨cert⟩, hend⟩ := entrance_oneSwitch_anchor_certificate route arm ω hit hfirst hdis hx hne
  let out := Surgery.switch ω hit.site p
  let joined := reverseStub route ω
  have havoid (n : ℕ) (hn : n < m) : ((successor ω)^[n] start.dart).head ≠ hit.site :=
    (hprior n hn).2.2
  have hreplay := iterate_update_through_first start ω hit.site p havoid
  have hstart : (successor out)^[m] start.dart = joined.dart := (hreplay m le_rfl).trans hentry
  have hprefix (n : ℕ) (hn : n < m) :
      ((successor out)^[n] start.dart).head ∈ outer ∧ ((successor out)^[n] start.dart).head ∉ active := by
    change ((successor (Function.update ω hit.site p))^[n] start.dart).head ∈ outer ∧ _
    have he : (successor out)^[n] start.dart = (successor ω)^[n] start.dart := hreplay n hn.le
    exact ⟨he.symm ▸ (hprior n hn).1, he.symm ▸ (hprior n hn).2.1⟩
  rw [terminalSites_eq_readSites] at hx'
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hx'
  obtain ⟨i, hi, harrive, hjoined⟩ := entranceJoined_of_anchored_passage start joined out hinside m j
    (Finset.mem_range.mp hj) hstart hprefix (he.symm ▸ hanchor)
  refine ⟨p, hp, entranceDecodedFields_earlier_of_anchored_passage start route joined ω hit p hp
    hinside m j (Finset.mem_range.mp hj) hstart hprefix (he.symm ▸ hanchor) cert, ?_, hend,
    _, harrive, joined.head_before_exitIndex out (hi.trans_lt (Finset.mem_range.mp hj))⟩
  change entranceMarkedContact active start ω out (.earlier route) = _
  simp only [entranceMarkedContact, hjoined, EntranceLeftovers.markedContactAtSites]
  exact cert.recovers

end Lorentz.Exposure
