module

public import Lorentz.ExposureGapParity
public import Lorentz.ExposurePriorTraversal
public import Lorentz.ExposureClearing
public import Lorentz.ExposureSwitchCap
public import Lorentz.SupportContacts

@[expose] public section

namespace Lorentz.Exposure

open Geometry

/-- The original terminal arc meets the erased gap route. The top closing
interval lies strictly above the interior arc, so the forced parity
contact cannot occur on that closing interval. -/
theorem entranceRoute_erasedWalk_meets_arc {center : Vertex} {r : ℕ} (hr : 50 ≤ r)
    (g : Fin 9) (ω : Config) (a : CutStub (square center r)) (erased arc : List Dart)
    (hleft : entranceTopWindow g true (entranceNormalize center r (a.dart.point (1 / 2))))
    (hright : entranceTopWindow g false
      (entranceNormalize center r ((LocalCounts.otherEnd a ω).dart.point (1 / 2))))
    (htube : ∀ z ∈ LocalCounts.tracePoints (PackingExits.cutSquare center r) (a.trace ω),
      entranceRouteTube g (entranceNormalize center r z))
    (herased : EdgeWalk a.dart.tail erased (LocalCounts.otherEnd a ω).dart.tail)
    (hsub : erased ⊆ a.trace ω) {p q : Vertex} (harc : EdgeWalk p arc q)
    (hcoreX : |(entranceNormalize center r p.toPoint).1| ≤ 0.1)
    (hcoreY : |(entranceNormalize center r p.toPoint).2| ≤ 0.1)
    (hfar : 0.72 ≤ |(entranceNormalize center r q.toPoint).1| ∨
      0.72 ≤ |(entranceNormalize center r q.toPoint).2|)
    (hgap : 0.04 ≤ |(entranceNormalize center r q.toPoint).1 - entranceGapCoordinate g|)
    (hbelow : ∀ d ∈ arc, d.tail.2 < center.2 + (r : ℤ) + 1 ∧
      d.head.2 < center.2 + (r : ℤ) + 1) :
    ∃ e ∈ erased, ∃ d ∈ arc, e.tail = d.tail ∨ e.tail = d.head ∨
      e.head = d.tail ∨ e.head = d.head := by
  let u := a.dart.tail
  let v := (LocalCounts.otherEnd a ω).dart.tail
  have hrowu : u.2 = center.2 + (r : ℤ) + 1 := (entranceTopWindow_inward_tail a hleft).1
  have hrowv : v.2 = center.2 + (r : ℤ) + 1 :=
    (entranceTopWindow_inward_tail (LocalCounts.otherEnd a ω) hright).1
  obtain ⟨hu, hv⟩ := entranceTopWindows_straddle hr a (LocalCounts.otherEnd a ω) hleft hright
  change u.1 ≤ _ at hu
  change _ < v.1 at hv
  let n := (v.1 - u.1).toNat
  have hn : (n : ℤ) = v.1 - u.1 := Int.toNat_of_nonneg (by omega)
  let close := westClosure v n
  have hclose : EdgeWalk v close u := by
    have he : (v.1 - (n : ℤ), v.2) = u := Prod.ext (by omega) (hrowv.trans hrowu.symm)
    exact he ▸ westClosure_walk v n
  have hzero (x y : ℤ) : (close.map (leftRowCrossing x y)).sum = 0 := by
    have hd (d : Dart) (hm : d ∈ close) : leftRowCrossing x y d = 0 := by
      have ⟨ht, hh⟩ := westClosure_same_row v n d hm
      simp [leftRowCrossing, rowCrossing, rowSide, ht, hh, zmodTwo_add_self]
    rw [List.map_congr_left hd]
    exact List.sum_map_zero
  obtain ⟨hcore, houter⟩ := entranceRoute_erasedWalk_parities hr g ω a erased hleft hright htube
    herased hsub p q hcoreX hcoreY hfar hgap
  have he : contourParity (erased ++ close) p ≠ contourParity (erased ++ close) q := by
    unfold contourParity
    simp only [List.map_append, List.sum_append, hzero, add_zero, hcore, houter]
    decide
  obtain ⟨e, he, d, hd, hcontact⟩ :=
    closed_walk_parity_separates (herased.append hclose) harc he
  rcases List.mem_append.mp he with h | h
  · exact ⟨e, h, d, hd, hcontact⟩
  · have ⟨ht, hh⟩ := westClosure_same_row v n e h
    have ⟨h₁, h₂⟩ := hbelow d hd
    exfalso
    rcases hcontact with hc | hc | hc | hc
    all_goals have he := congrArg Prod.snd hc; omega

private theorem edgeWalk_reverse_for_contact {u v : Vertex} {l : List Dart} (h : EdgeWalk u l v) :
    EdgeWalk v (l.reverse.map Dart.reverse) u := by
  induction h with
  | nil u => exact EdgeWalk.nil u
  | @cons d l v h ih =>
    have he : EdgeWalk d.head [d.reverse] d.tail := by
      have hh : EdgeWalk d.reverse.tail [d.reverse] d.reverse.head :=
        EdgeWalk.cons (EdgeWalk.nil _)
      rw [Dart.head_reverse] at hh
      exact hh
    simpa using ih.append he

private theorem entranceRoute_erasedWalk_meets_arc_either {center : Vertex} {r : ℕ} (hr : 50 ≤ r)
    (g : Fin 9) (ω : Config) (a : CutStub (square center r)) (erased arc : List Dart)
    (hroute : crossesEntranceRoute center r g ω a)
    (herased : EdgeWalk a.dart.tail erased (LocalCounts.otherEnd a ω).dart.tail)
    (hsub : erased ⊆ a.trace ω) {p q : Vertex} (harc : EdgeWalk p arc q)
    (hcoreX : |(entranceNormalize center r p.toPoint).1| ≤ 0.1)
    (hcoreY : |(entranceNormalize center r p.toPoint).2| ≤ 0.1)
    (hfar : 0.72 ≤ |(entranceNormalize center r q.toPoint).1| ∨
      0.72 ≤ |(entranceNormalize center r q.toPoint).2|)
    (hgap : 0.04 ≤ |(entranceNormalize center r q.toPoint).1 - entranceGapCoordinate g|)
    (hbelow : ∀ d ∈ arc, d.tail.2 < center.2 + (r : ℤ) + 1 ∧
      d.head.2 < center.2 + (r : ℤ) + 1) :
    ∃ e ∈ erased, ∃ d ∈ arc, e.tail = d.tail ∨ e.tail = d.head ∨
      e.head = d.tail ∨ e.head = d.head := by
  obtain ⟨⟨hleft, hright⟩ | ⟨hright, hleft⟩, htube⟩ := hroute
  · exact entranceRoute_erasedWalk_meets_arc hr g ω a erased arc hleft hright htube
      herased hsub harc hcoreX hcoreY hfar hgap hbelow
  · let rev := LocalCounts.otherEnd a ω
    have hright' : entranceTopWindow g false
        (entranceNormalize center r ((LocalCounts.otherEnd rev ω).dart.point (1 / 2))) := by
      simpa only [rev, LocalCounts.otherEnd_otherEnd] using hright
    have htube' : ∀ z ∈ LocalCounts.tracePoints (PackingExits.cutSquare center r) (rev.trace ω),
        entranceRouteTube g (entranceNormalize center r z) := by
      simpa only [rev, LocalCounts.trace_otherEnd, LocalCounts.tracePoints_reverse] using htube
    have hwalk : EdgeWalk rev.dart.tail (erased.reverse.map Dart.reverse)
        (LocalCounts.otherEnd rev ω).dart.tail := by
      simpa only [rev, LocalCounts.otherEnd_otherEnd] using edgeWalk_reverse_for_contact herased
    have hsub' : erased.reverse.map Dart.reverse ⊆ rev.trace ω := by
      intro d hd
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
      rw [show rev.trace ω = (a.trace ω).reverse.map Dart.reverse from LocalCounts.trace_otherEnd a ω]
      exact List.mem_map.mpr ⟨d', List.mem_reverse.mpr (hsub (List.mem_reverse.mp hd')), rfl⟩
    obtain ⟨e, he, d, hd, hc⟩ := entranceRoute_erasedWalk_meets_arc hr g ω rev
      (erased.reverse.map Dart.reverse) arc hleft hright' htube' hwalk hsub' harc
      hcoreX hcoreY hfar hgap hbelow
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    rw [Dart.head_reverse] at hc
    change e'.head = d.tail ∨ e'.head = d.head ∨ e'.tail = d.tail ∨ e'.tail = d.head at hc
    exact ⟨e', List.mem_reverse.mp he', d, hd, by tauto⟩

/-- Apply the parity contact to the actual chronological erasure and to
the portion of a second terminal trace between its indicated core
arrival and its final interior vertex. -/
theorem entranceRoute_erasedCutTrace_meets_terminal {center : Vertex} {r : ℕ} (hr : 50 ≤ r)
    (g : Fin 9) (ω : Config) (a b : CutStub (square center r)) (j : ℕ)
    (hj : j < b.exitIndex ω)
    (hroute : crossesEntranceRoute center r g ω a)
    (hcoreX : |(entranceNormalize center r (((successor ω)^[j] b.dart).head.toPoint)).1| ≤ 0.1)
    (hcoreY : |(entranceNormalize center r (((successor ω)^[j] b.dart).head.toPoint)).2| ≤ 0.1)
    (hgap : 0.04 ≤ |(entranceNormalize center r
      (((successor ω)^[b.exitIndex ω] b.dart).tail.toPoint)).1 - entranceGapCoordinate g|) :
    let last := (successor ω)^[a.exitIndex ω] a.dart
    ∃ e ∈ (Surgery.eraseCutTrace a ω).map Surgery.Arrival.dart ++ [last], ∃ d ∈ b.trace ω,
      (d.tail ∈ square center r ∧ d.head ∈ square center r) ∧
        (e.tail = d.tail ∨ e.tail = d.head ∨ e.head = d.tail ∨ e.head = d.head) := by
  obtain ⟨arc, hwalk, hsub, hin⟩ := terminal_arc_to_exit b ω j hj
  let last := (successor ω)^[a.exitIndex ω] a.dart
  have hlast : (a.trace ω).getLast? = some last := by
    rw [List.getLast?_eq_getElem?, CutStub.trace_length, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by simp), a.trace_getElem]
  have hbelow (d : Dart) (hd : d ∈ arc) : d.tail.2 < center.2 + (r : ℤ) + 1 ∧
      d.head.2 < center.2 + (r : ℤ) + 1 := by
    obtain ⟨hu, hv⟩ := hin d hd
    simp only [mem_square] at hu hv
    omega
  obtain ⟨e, he, d, hd, hc⟩ := entranceRoute_erasedWalk_meets_arc_either hr g ω a
    ((Surgery.eraseCutTrace a ω).map Surgery.Arrival.dart ++ [last]) arc hroute
    (CutStub.erasedCutTrace_edgeWalk a ω last hlast)
    (CutStub.erasedCutTrace_append_sublist a ω last hlast).subset hwalk hcoreX hcoreY
    (entranceExitReference_far (by omega) b ω) hgap hbelow
  exact ⟨e, he, d, hsub hd, hin d hd, hc⟩

private theorem walk_vertex_is_arrival {start finish x : Vertex} {l : List Dart}
    (hwalk : EdgeWalk start l finish) (hne : x ≠ start) {e : Dart} (he : e ∈ l)
    (hx : e.tail = x ∨ e.head = x) : ∃ d ∈ l, d.head = x := by
  induction hwalk with
  | nil => simp at he
  | @cons d l v hw ih =>
    by_cases hh : d.head = x
    · exact ⟨d, List.mem_cons_self, hh⟩
    rcases List.mem_cons.mp he with h | h
    · subst e
      exact (hx.elim (fun h ↦ hne h.symm) hh).elim
    · obtain ⟨a, ha, hx'⟩ := ih (Ne.symm hh) h
      exact ⟨a, List.mem_cons_of_mem _ ha, hx'⟩

/-- An actual vertex contact on the erased route supplies an indexed
arrival, including when the geometric intersection was at a dart tail. -/
theorem erased_route_contact_is_indexed {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) {x : Vertex} (hx : x ∈ inside)
    (h : ∃ e ∈ (Surgery.eraseCutTrace a ω).map Surgery.Arrival.dart ++
      [(successor ω)^[a.exitIndex ω] a.dart], e.tail = x ∨ e.head = x) :
    ∃ hit ∈ Surgery.eraseCutTrace a ω, hit.site = x := by
  let last := (successor ω)^[a.exitIndex ω] a.dart
  have hlast : (a.trace ω).getLast? = some last := by
    rw [List.getLast?_eq_getElem?, CutStub.trace_length, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by simp), a.trace_getElem]
  obtain ⟨e, he, hhit⟩ := h
  obtain ⟨d, hd, hdx⟩ := walk_vertex_is_arrival
    (CutStub.erasedCutTrace_edgeWalk a ω last hlast)
    (fun heq ↦ a.tail_outside (heq ▸ hx)) he hhit
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨hit, hmem, rfl⟩ := List.mem_map.mp hd
    exact ⟨hit, hmem, hdx⟩
  · obtain rfl := List.mem_singleton.mp hd
    exact (a.head_exitIndex ω (hdx.symm ▸ hx)).elim

private theorem terminalSites_of_vertex_on_trace {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) {x : Vertex} (hx : x ∈ inside) {d : Dart} (hd : d ∈ a.trace ω)
    (hincident : d.tail = x ∨ d.head = x) : x ∈ Surgery.terminalSites a ω := by
  obtain ⟨last, hlast, hout⟩ := Surgery.terminal_last_head_outside a ω
  have hlast' : (a.trace ω).getLast? = some last := Option.mem_def.mp hlast
  have hwalk := edgeWalk_of_followed (a.trace_follows ω) (Surgery.terminal_head?_eq a ω) hlast'
  obtain ⟨e, he, hxe⟩ := walk_vertex_is_arrival hwalk (fun h ↦ a.tail_outside (h ▸ hx)) hd hincident
  have he' : e ∈ (a.trace ω).dropLast := by
    have hfull := List.dropLast_append_getLast? (l := a.trace ω) last (by simp [hlast'])
    rw [← hfull] at he
    rcases List.mem_append.mp he with he | he
    · exact he
    · obtain rfl := List.mem_singleton.mp he
      exact (hout (hxe.symm ▸ hx)).elim
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he', hxe⟩)

/-- For the actual clipped route, the first chronological erased
contact with a prescribed core terminal passage exists. -/
theorem entranceRoute_firstContact_exists {center : Vertex} {r : ℕ} (hr : 50 ≤ r)
    (g : Fin 9) (ω : Config) (a b : CutStub (square center r)) (j : ℕ)
    (hj : j < b.exitIndex ω)
    (hroute : crossesEntranceRoute center r g ω a)
    (hcoreX : |(entranceNormalize center r (((successor ω)^[j] b.dart).head.toPoint)).1| ≤ 0.1)
    (hcoreY : |(entranceNormalize center r (((successor ω)^[j] b.dart).head.toPoint)).2| ≤ 0.1)
    (hgap : 0.04 ≤ |(entranceNormalize center r
      (((successor ω)^[b.exitIndex ω] b.dart).tail.toPoint)).1 - entranceGapCoordinate g|) :
    ∃ hit, Surgery.contactWith (Surgery.terminalSites b ω)
      (Surgery.indexedArrivals (a.trace ω).dropLast) = some hit := by
  classical
  obtain ⟨e, he, d, hd, hin, hc⟩ := entranceRoute_erasedCutTrace_meets_terminal
    hr g ω a b j hj hroute hcoreX hcoreY hgap
  have hex : ∃ x ∈ square center r, (d.tail = x ∨ d.head = x) ∧ (e.tail = x ∨ e.head = x) := by
    rcases hc with h | h | h | h
    · exact ⟨d.tail, hin.1, Or.inl rfl, Or.inl h⟩
    · exact ⟨d.head, hin.2, Or.inr rfl, Or.inl h⟩
    · exact ⟨d.tail, hin.1, Or.inl rfl, Or.inr h⟩
    · exact ⟨d.head, hin.2, Or.inr rfl, Or.inr h⟩
  obtain ⟨x, hx, hb, ha⟩ := hex
  have hsite := terminalSites_of_vertex_on_trace b ω hx hd hb
  obtain ⟨hit, hhit, hix⟩ := erased_route_contact_is_indexed a ω hx ⟨e, he, ha⟩
  have h := hix.symm ▸ hsite
  rw [← Option.isSome_iff_exists]
  change ((Surgery.eraseCutTrace a ω).find? (fun a ↦ decide (a.site ∈ Surgery.terminalSites b ω))).isSome
  rw [List.find?_isSome]
  exact ⟨hit, hhit, decide_eq_true h⟩

/-- The tube test is a property of the physical route, in either of its
two orientations. -/
theorem crossesEntranceRoute_otherEnd {center : Vertex} {r : ℕ} {g : Fin 9}
    {ω : Config} {a : CutStub (square center r)} (h : crossesEntranceRoute center r g ω a) :
    crossesEntranceRoute center r g ω (LocalCounts.otherEnd a ω) := by
  unfold crossesEntranceRoute at h ⊢
  simp only [LocalCounts.otherEnd_otherEnd, LocalCounts.trace_otherEnd, LocalCounts.tracePoints_reverse]
  exact ⟨h.1.elim (fun h₀ ↦ Or.inr h₀.symm) (fun h₀ ↦ Or.inl h₀.symm), h.2⟩

private theorem selected_gate_contact_in_tube {center : Vertex} {r : ℕ} {g : Fin 9}
    {ω : Config} {oriented b : CutStub (square center r)} (hit : Surgery.Arrival)
    (ht : crossesEntranceRoute center r g ω oriented)
    (hHit : Surgery.contactWith (Surgery.terminalSites b ω) (nominationArrivals oriented ω) = some hit) :
    entranceRouteTube g (entranceNormalize center r hit.site.toPoint) := by
  classical
  have hfind : (Surgery.eraseCutTrace oriented ω).find?
      (fun h ↦ decide (h.site ∈ Surgery.terminalSites b ω)) = some hit := hHit
  have hmarkMem := (Surgery.eraseCutTrace_sublist oriented ω).subset (List.mem_of_find?_eq_some hfind)
  change hit ∈ nominationArrivals oriented ω at hmarkMem
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem hmarkMem
  have hn' : n < oriented.exitIndex ω := by simpa using hn
  rw [nominationArrivals_getElem] at he
  have hD := congrArg Surgery.Arrival.dart he
  have hsites : ((successor ω)^[n] oriented.dart).head = hit.site := congrArg Dart.head hD
  have hnTrace : n < (oriented.trace ω).length := by simp; omega
  refine ht.2 _ ⟨PackingExits.point_mem_cutSquare (hsites ▸ oriented.head_before_exitIndex ω hn'),
    (oriented.trace ω)[n], List.getElem_mem hnTrace, 1, by simp, ?_⟩
  rw [oriented.trace_getElem]
  simp [Dart.point, hsites]

/-- Both first contacts can be chosen on each actually counted witness
pair. The terminal reference points are the last interior vertices, so
the six gap margins refer to the same vertices used by the parity test. -/
theorem entranceWitnessPairs_has_actual_contacts {ι : Type*} [Fintype ι]
    (center : Vertex) (step : ℕ) (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ)
    (a : CutStub (entranceTestSquare center step)) (hr : 50 ≤ 8 * step) (j : ℕ)
    (hj : j < a.exitIndex D.field)
    (hcoreX : |(entranceNormalize center (8 * step)
      (((successor D.field)^[j] a.dart).head.toPoint)).1| ≤ 0.1)
    (hcoreY : |(entranceNormalize center (8 * step)
      (((successor D.field)^[j] a.dart).head.toPoint)).2| ≤ 0.1)
    {b q : CutStub (entranceTestSquare center step)}
    (hpair : let ref (p : CutStub (entranceTestSquare center step)) :=
      ((successor D.field)^[p.exitIndex D.field] p.dart).tail.toPoint
     (b, q) ∈ entranceWitnessPairs center step D clocks a (ref a) ref) :
    ∃ x ∈ entranceAnchorCore center step, ∃ i,
      D.nomination i = some x ∧ activeAnchorMask D clocks i = true ∧
      x ∈ Surgery.terminalSites b D.field ∧
      ∃ g : Fin 9, crossesEntranceRoute center (8*step) g D.field q ∧
      (∀ s, s = a ∨ s = LocalCounts.otherEnd a D.field ∨ s = b ∨ s = LocalCounts.otherEnd b D.field →
        (1 : ℝ) / 25 ≤ |(entranceNormalize center (8*step) (s.dart.point (1/2))).1 - entranceGapCoordinate g|) ∧
      ∀ oriented : CutStub (entranceTestSquare center step),
        oriented = q ∨ oriented = LocalCounts.otherEnd q D.field →
        ∃ inHit markHit,
          Surgery.contactWith (Surgery.terminalSites a D.field) (nominationArrivals oriented D.field) = some inHit ∧
          Surgery.contactWith (Surgery.terminalSites b D.field) (nominationArrivals oriented D.field) = some markHit ∧
          x ≠ markHit.site ∧
          entranceRouteTube g (entranceNormalize center (8*step) inHit.site.toPoint) ∧
          entranceRouteTube g (entranceNormalize center (8*step) markHit.site.toPoint) := by
  classical
  let ref (p : CutStub (entranceTestSquare center step)) :=
    ((successor D.field)^[p.exitIndex D.field] p.dart).tail.toPoint
  have hpair' : (b, q) ∈ entranceWitnessPairs center step D clocks a (ref a) ref := hpair
  obtain ⟨b₀, hmark, hq⟩ := Finset.mem_biUnion.mp hpair'
  have hb := Finset.mem_singleton.mp (Finset.mem_product.mp hq).1
  change b = b₀ at hb
  subst b₀
  let avoid := routeAvoidCoordinates center (8 * step) D.field a b (ref a) (ref b)
  let g := firstAdmissibleEntranceGap avoid
  have hroute : crossesEntranceRoute center (8*step) g D.field q :=
    (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
  have hnumeral : (0.04 : ℝ) = 1 / 25 := by norm_num
  have hgapA : 0.04 ≤ |(entranceNormalize center (8*step) (ref a)).1 - entranceGapCoordinate g| := by
    rw [hnumeral]
    exact firstAdmissibleEntranceGap_spec avoid 4
  have hgapB : 0.04 ≤ |(entranceNormalize center (8*step) (ref b)).1 - entranceGapCoordinate g| := by
    rw [hnumeral]
    exact firstAdmissibleEntranceGap_spec avoid 5
  have hsub : entranceAnchorCore center step ⊆ entranceTestSquare center step :=
    square_mono center (by omega : step / 2 ≤ 8 * step)
  obtain ⟨k, hk⟩ := firstMarkedAnchor_isSome hsub D.field D.nomination (activeAnchorMask D clocks) hmark
  obtain ⟨hk', ⟨hx, i, hkeep, hnom⟩, _⟩ := firstMarkedAnchor_spec hsub D.field D.nomination
    (activeAnchorMask D clocks) b hk
  let x := ((successor D.field)^[k] b.dart).head
  have hxSite : x ∈ Surgery.terminalSites b D.field := by
    rw [terminalSites_eq_readSites]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk', rfl⟩
  refine ⟨x, hx, i, hnom, hkeep, hxSite, g, hroute, ?_, ?_⟩
  · intro s hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact firstAdmissibleEntranceGap_spec avoid 0
    · exact firstAdmissibleEntranceGap_spec avoid 1
    · exact firstAdmissibleEntranceGap_spec avoid 2
    · exact firstAdmissibleEntranceGap_spec avoid 3
  · intro oriented hor
    have ht : crossesEntranceRoute center (8*step) g D.field oriented :=
      hor.elim (fun h ↦ h ▸ hroute) (fun h ↦ h ▸ crossesEntranceRoute_otherEnd hroute)
    have ⟨hcx, hcy⟩ := entranceAnchorCore_normalized hx
    obtain ⟨inHit, hinHit⟩ := entranceRoute_firstContact_exists hr g D.field oriented a j hj ht hcoreX hcoreY hgapA
    obtain ⟨markHit, hmarkHit⟩ := entranceRoute_firstContact_exists hr g D.field oriented b k hk' ht hcx hcy hgapB
    have htubeI := selected_gate_contact_in_tube inHit ht hinHit
    have htubeM := selected_gate_contact_in_tube markHit ht hmarkHit
    have hf := entranceRoute_dist_core hcx hcy htubeM
    refine ⟨inHit, markHit, hinHit, hmarkHit, ?_, htubeI, htubeM⟩
    intro he
    change (((8*step : ℕ) : ℝ) + 1 / 2) / 2 ≤ dist x.toPoint markHit.site.toPoint at hf
    rw [← he, dist_self] at hf
    have hpos : (0 : ℝ) < (((8*step : ℕ) : ℝ) + 1 / 2) / 2 := by positivity
    exact (not_lt_of_ge hf) hpos

/-- The exact switched endpoints put the record in the actual finite
catalog of clipped long leftovers at its recorded gap. -/
theorem entrance_record_mem_long_catalog {center : Vertex} {step : ℕ} (g : Fin 9)
    (a b q : CutStub (entranceTestSquare center step)) (old output : Config)
    (record : EntranceLeftovers (entranceTestSquare center step))
    (hroute : crossesEntranceRoute center (8*step) g old q)
    (hends : ∀ s, s = a ∨ s = LocalCounts.otherEnd a old ∨ s = b ∨ s = LocalCounts.otherEnd b old →
      (1 : ℝ) / 25 ≤ |(entranceNormalize center (8*step) (s.dart.point (1/2))).1 - entranceGapCoordinate g|)
    (hfit : record.FitsRoute old output q a b g.val) :
    (g.val, record) ∈ entranceRecords (entranceLongStubs center step output) (Finset.range 9) := by
  classical
  have hlong (s : CutStub (entranceTestSquare center step))
      (hs : s = q ∨ s = LocalCounts.otherEnd q old)
      (he : let e := LocalCounts.otherEnd s output
        e = a ∨ e = LocalCounts.otherEnd a old ∨ e = b ∨ e = LocalCounts.otherEnd b old) :
      s ∈ entranceLongStubs center step output := by
    have ht : crossesEntranceRoute center (8*step) g old s :=
      hs.elim (fun h ↦ h ▸ hroute) (fun h ↦ h ▸ crossesEntranceRoute_otherEnd hroute)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcast : ((8 * step : ℕ) : ℝ) = 8 * (step : ℝ) := by simp
    rw [← hcast]
    rcases ht.1 with ⟨h, _⟩ | ⟨h, _⟩
    · exact entranceLeftover_long g true output s h (hends _ he)
    · exact entranceLeftover_long g false output s h (hends _ he)
  have hg : g.val ∈ Finset.range 9 := Finset.mem_range.mpr g.isLt
  cases record with
  | earlier s =>
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(g.val, s),
      Finset.mem_product.mpr ⟨hg, hlong s hfit.1 hfit.2⟩, rfl⟩)
  | fresh r =>
    obtain ⟨hL, hR, hgap, hEL, hER⟩ := hfit
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, ?_, ?_⟩)
    · exact Surgery.mem_twoSwitchRecords.mpr
        ⟨hlong _ (Or.inl hL) hEL, hlong _ (Or.inr hR) hER, hgap.symm ▸ hg⟩
    · rw [hgap]

/-- Every actual counted pair at an inactive local visit produces a
decoded output with the genuine clock-defined nomination clearing and
at most two changed pairings. -/
theorem entranceWitnessPairs_decoded_with_clearing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {outer : Finset Vertex} (start : CutStub outer) (center : Vertex) (step : ℕ) (D : ClockTest ι)
    (clocks : ι ⊕ ι → ℝ) (centers : ι → Point) (d : ℝ)
    (hinside : entranceTestSquare center step ⊆ outer)
    (a : CutStub (entranceTestSquare center step)) (hr : 50 ≤ 8 * step) (j m : ℕ)
    (hj : j < a.exitIndex D.field) (hm : m ≤ start.exitIndex D.field)
    (hentry : (successor D.field)^[m] start.dart = a.dart)
    (hprefix : ∀ n < m, ((successor D.field)^[n] start.dart).head ∈ outer ∧
      ((successor D.field)^[n] start.dart).head ∉ entranceActiveVertices D clocks ∅)
    (hlocal : ∀ x ∈ Surgery.terminalSites a D.field, x ∉ entranceActiveVertices D clocks ∅)
    (hcoreX : |(entranceNormalize center (8 * step)
      (((successor D.field)^[j] a.dart).head.toPoint)).1| ≤ 0.1)
    (hcoreY : |(entranceNormalize center (8 * step)
      (((successor D.field)^[j] a.dart).head.toPoint)).2| ≤ 0.1)
    (hd : 0 ≤ d) (hTime : D.start ≤ D.time) (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (hz : ∀ i, 0 ≤ clocks (.inr i))
    (hnom : ∀ i x, D.nomination i = some x → dist (centers i) x.toPoint ≤ d)
    (hmargin : 3*d + 2 + D.alpha * D.threshold D.time < (((8*step : ℕ) : ℝ) + 1/2) / 2)
    {b q : CutStub (entranceTestSquare center step)}
    (hpair : let ref (p : CutStub (entranceTestSquare center step)) :=
      ((successor D.field)^[p.exitIndex D.field] p.dart).tail.toPoint
     (b, q) ∈ entranceWitnessPairs center step D clocks a (ref a) ref) :
    ∃ changed : Finset Vertex, ∃ output : Config,
      ∃ record : EntranceLeftovers (entranceTestSquare center step),
        changed.card ≤ 2 ∧ changed ⊆ entranceTestSquare center step ∧
        (∀ y, y ∈ changed ↔ output y ≠ D.field y) ∧
        let cleared := entranceClearedCenters D clocks centers (entranceInspectionLimit D clocks) d changed
        let nomination := fun i ↦ if i ∈ cleared then none else D.nomination i
        let active := entranceActiveVertices
          ({D with field := output, nomination := nomination} : ClockTest ι) clocks ∅
        D.field ∈ entranceDecodedFields active start output record ∧
        (q = record.route ∨ q = LocalCounts.otherEnd record.route D.field) ∧
        (∃ hit, entranceMarkedContact active start D.field output record = some hit ∧
          hit.site ∈ Surgery.terminalSites q D.field ∧ hit.site ∈ Surgery.terminalSites b D.field) ∧
        (∃ gap, (gap, record) ∈ entranceRecords (entranceLongStubs center step output) (Finset.range 9)) ∧
        ∃ arriving, firstActiveArrival active start output = some arriving ∧
          arriving.head ∈ entranceTestSquare center step := by
  classical
  let ref (p : CutStub (entranceTestSquare center step)) :=
    ((successor D.field)^[p.exitIndex D.field] p.dart).tail.toPoint
  have hsub : entranceAnchorCore center step ⊆ entranceTestSquare center step :=
    square_mono center (by omega : step / 2 ≤ 8 * step)
  have havoids (i : ι) (x : Vertex) (hAct : activeAnchorMask D clocks i = true)
      (hNom : D.nomination i = some x) : x ∉ entranceAnchorCore center step ∨
        ¬ ArmCollisionSums.touches x (a.trace D.field) := by
    by_cases hc : x ∈ entranceAnchorCore center step
    · right
      intro ht
      obtain ⟨d', hd', he⟩ := ht
      exact hlocal x (terminalSites_of_incident a D.field hd' (hsub hc) he.symm)
        ((mem_entranceActiveVertices D clocks ∅ x).mpr ⟨i, by simp, hAct, hNom⟩)
    · exact Or.inl hc
  obtain ⟨hab, hqa, hqb⟩ := entranceWitnessPairs_bond_disjoint center step D clocks a (ref a) ref hpair havoids
  obtain ⟨x, hcore, i, hnom', hkeep, hAnchor, g, hRoute, hEnds, hContacts⟩ :=
    entranceWitnessPairs_has_actual_contacts center step D clocks a hr j hj hcoreX hcoreY hpair
  let cleared (changed : Finset Vertex) :=
    entranceClearedCenters D clocks centers (entranceInspectionLimit D clocks) d changed
  let active (changed : Finset Vertex) := entranceActiveVertices D clocks (cleared changed)
  have hDelete (changed : Finset Vertex) : active changed ⊆ entranceActiveVertices D clocks ∅ := by
    intro y hy
    obtain ⟨i, _, hi, hiy⟩ := (mem_entranceActiveVertices D clocks (cleared changed) y).mp hy
    exact (mem_entranceActiveVertices D clocks ∅ y).mpr ⟨i, by simp, hi, hiy⟩
  have hRetain (changed : Finset Vertex)
      (ht : ∀ y ∈ changed, entranceRouteTube g (entranceNormalize center (8*step) y.toPoint)) :
      x ∈ active changed := by
    have h := entranceAnchor_survives_route_switches D clocks centers (entranceInspectionLimit D clocks)
      center step g changed D.field i hcore hnom' hkeep (hnom i x hnom') hα hg (hz i) hmargin ht
      (fun _ _ ↦ rfl)
    exact (mem_entranceActiveVertices D clocks (cleared changed) x).mpr ⟨i, h.1, hkeep, hnom'⟩
  have hxOld : x ∈ entranceActiveVertices D clocks ∅ :=
    (mem_entranceActiveVertices D clocks ∅ x).mpr ⟨i, by simp, hkeep, hnom'⟩
  have hData (q' : CutStub (entranceTestSquare center step)) (hq' : q' = q ∨ q' = Surgery.reverseStub q D.field) :
      ∃ inHit markHit, Surgery.contactWith (Surgery.terminalSites a D.field) (nominationArrivals q' D.field) = some inHit ∧
        Surgery.contactWith (Surgery.terminalSites b D.field) (nominationArrivals q' D.field) = some markHit ∧
        x ≠ markHit.site ∧ x ∈ active {markHit.site} ∧ x ∈ active {inHit.site, markHit.site} := by
    obtain ⟨inHit, markHit, hI, hM, hN, htI, htM⟩ := hContacts q' hq'
    refine ⟨inHit, markHit, hI, hM, hN, hRetain _ ?_, hRetain _ ?_⟩
    · intro y hy
      obtain rfl := Finset.mem_singleton.mp hy
      exact htM
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact htI
      · obtain rfl := Finset.mem_singleton.mp h
        exact htM
  obtain ⟨changed, output, record, hcard, hchanged, hfield, hdecoded, hroute, ⟨hit, hread, hqt, hbt⟩, hfit, harrive⟩ := entrance_decoded_field_at_visit
    active start a b q D.field g.val hinside m hm hentry hprefix hqa hqb hab hDelete hAnchor hxOld hData
  have hagree : ∀ y ∉ changed, output y = D.field y := fun y hy ↦ not_ne_iff.mp (mt (hfield y).mpr hy)
  refine ⟨changed, output, record, hcard, hchanged, hfield, ?_⟩
  dsimp only
  rw [entranceActiveVertices_after_clearing D clocks centers d changed output hd hTime hg hα hz hnom hagree]
  exact ⟨hdecoded, hroute, ⟨hit, hread, hqt, hbt⟩,
    ⟨g.val, entrance_record_mem_long_catalog g a b q _ output record hRoute hEnds hfit⟩, harrive⟩

/-- A lattice arrival on a bond meeting the physical cell lies in the
normalized entrance core. One lattice unit allows for a visit in the
interior of a bond. -/
theorem entranceCell_visit_head_core {center : Vertex} {step : ℕ} (hstep : 4 ≤ step)
    (d : Dart) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h : d.point s ∈ squarePoints center (step / 2)) :
    d.head ∈ entranceTestSquare center step ∧
    |(entranceNormalize center (8*step) d.head.toPoint).1| ≤ 0.1 ∧
    |(entranceNormalize center (8*step) d.head.toPoint).2| ≤ 0.1 := by
  have hrev : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hm : d.head ∈ square center (step / 2 + 1) :=
    mem_square_of_point_mem (e := d.reverse) hrev (by rwa [Dart.point_reverse])
  refine ⟨square_mono center (by omega : step / 2 + 1 ≤ 8 * step) hm, ?_⟩
  let R : ℕ := step / 2 + 1
  have hR : (0 : ℝ) < ((8 * step : ℕ) : ℝ) + 1 / 2 := by positivity
  have hstep' : (4 : ℝ) ≤ step := by exact_mod_cast hstep
  have hh : ((step / 2 : ℕ) : ℝ) * 2 ≤ (step : ℝ) := by exact_mod_cast Nat.div_mul_le_self step 2
  have hbound : (R : ℝ) ≤ 0.1 * (((8 * step : ℕ) : ℝ) + 1 / 2) := by
    dsimp [R]
    push_cast
    linarith
  change d.head ∈ square center R at hm
  simp only [mem_square] at hm
  have hx₁ : (center.1 : ℝ) - (R : ℝ) ≤ d.head.1 := by
    simpa only [Int.cast_sub, Int.cast_natCast] using (Int.cast_le.mpr hm.1 : (_ : ℝ) ≤ _)
  have hx₂ : (d.head.1 : ℝ) ≤ center.1 + (R : ℝ) := by
    simpa only [Int.cast_add, Int.cast_natCast] using (Int.cast_le.mpr hm.2.1 : (_ : ℝ) ≤ _)
  have hy₁ : (center.2 : ℝ) - (R : ℝ) ≤ d.head.2 := by
    simpa only [Int.cast_sub, Int.cast_natCast] using (Int.cast_le.mpr hm.2.2.1 : (_ : ℝ) ≤ _)
  have hy₂ : (d.head.2 : ℝ) ≤ center.2 + (R : ℝ) := by
    simpa only [Int.cast_add, Int.cast_natCast] using (Int.cast_le.mpr hm.2.2.2 : (_ : ℝ) ≤ _)
  simp only [entranceNormalize, Vertex.toPoint, abs_div, abs_of_pos hR]
  constructor <;> rw [div_le_iff₀ hR, abs_le] <;> constructor <;> linarith

/-- At the actual fixed-depth cell visit, the completely traversed local
path has an interior core arrival and is entirely inactive. The
resulting passage and entry index are the inputs to the counted-pair map. -/
theorem fixed_entrance_cell_visit_passage {outer active : Finset Vertex} (start : CutStub outer)
    (ω : Config) (center : Vertex) (step : ℕ) (hstep : 4 ≤ step)
    (hregion : entranceTestSquare center step ⊆ outer) (depth : Point → ℝ) (low high : ℝ)
    {n J : ℕ}
    (hvisit : firstEntranceVisit start ω depth low high (squarePoints center (step/2)) = some n)
    (hnJ : n ≤ J) (hout : ((successor ω)^[J] start.dart).head ∉ entranceTestSquare center step)
    (hInactive : ∀ k ≤ J, ((successor ω)^[k] start.dart).head ∉ active) :
    ∃ (m j : ℕ) (a : CutStub (entranceTestSquare center step)), m ≤ n ∧
      (successor ω)^[m] start.dart = a.dart ∧ m + j = n ∧ j < a.exitIndex ω ∧
      m + a.exitIndex ω ≤ J ∧ Disjoint (Surgery.terminalSites a ω) active ∧
      |(entranceNormalize center (8*step) (((successor ω)^[j] a.dart).head.toPoint)).1| ≤ 0.1 ∧
      |(entranceNormalize center (8*step) (((successor ω)^[j] a.dart).head.toPoint)).2| ≤ 0.1 := by
  have hnear (d : Dart) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1)
      (hp : d.point s ∈ squarePoints center (step/2)) : d.head ∈ entranceTestSquare center step :=
    (entranceCell_visit_head_core hstep d ⟨h0, h1⟩ hp).1
  obtain ⟨m, a, hm, hentry, hj, hExit, hD, hAct⟩ := localPassage_at_fixed_visit_inactive hregion start ω
    depth low high (squarePoints center (step/2)) hvisit hnear hnJ hout hInactive
  obtain ⟨_, _, _, hn, _, _, _, _, s, hs, hp⟩ :=
    firstEntranceVisit_spec start ω depth low high (squarePoints center (step/2)) hvisit
  rw [start.trace_getElem] at hp
  have hc := (entranceCell_visit_head_core hstep _ hs hp).2
  rw [← hD] at hc
  exact ⟨m, n-m, a, hm, hentry, Nat.add_sub_of_le hm, hj, hExit, hAct, hc⟩

/-- A good cell at the fixed-depth visit contributes at least the product
of its marked-path and route counts. Every pair gives an actual decoded
output and uses the clock-defined clearing rule. -/
theorem fixed_entrance_cell_visit_counted_witnesses {ι : Type*} [Fintype ι] [DecidableEq ι]
    {outer : Finset Vertex} (start : CutStub outer) (center : Vertex)
    (step cap anchors routes : ℕ) (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (centers : ι → Point) (d : ℝ)
    (hregion : entranceTestSquare center step ⊆ outer) (hstep : 4 ≤ step) (hr : 50 ≤ 8*step)
    (depth : Point → ℝ) (low high : ℝ) {n J : ℕ}
    (hvisit : firstEntranceVisit start D.field depth low high (squarePoints center (step/2)) = some n)
    (hnJ : n ≤ J) (hJ : J < start.exitIndex D.field)
    (hout : ((successor D.field)^[J] start.dart).head ∉ entranceTestSquare center step)
    (hInactive : ∀ k ≤ J, ((successor D.field)^[k] start.dart).head ∉ entranceActiveVertices D clocks ∅)
    (hgood : goodEntranceCell center step cap anchors routes D clocks)
    (hd : 0 ≤ d) (hTime : D.start ≤ D.time) (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (hz : ∀ i, 0 ≤ clocks (.inr i))
    (hnom : ∀ i x, D.nomination i = some x → dist (centers i) x.toPoint ≤ d)
    (hmargin : 3*d + 2 + D.alpha * D.threshold D.time < (((8*step : ℕ) : ℝ) + 1/2) / 2) :
    ∃ (m : ℕ) (a : CutStub (entranceTestSquare center step)),
      m ≤ n ∧ (successor D.field)^[m] start.dart = a.dart ∧
      let ref (p : CutStub (entranceTestSquare center step)) :=
        ((successor D.field)^[p.exitIndex D.field] p.dart).tail.toPoint
      let witnesses := entranceWitnessPairs center step D clocks a (ref a) ref
      anchors * routes ≤ witnesses.card ∧ ∀ pair ∈ witnesses,
        ∃ changed : Finset Vertex, ∃ output : Config,
          ∃ record : EntranceLeftovers (entranceTestSquare center step),
            changed.card ≤ 2 ∧ changed ⊆ entranceTestSquare center step ∧
            (∀ y, y ∈ changed ↔ output y ≠ D.field y) ∧
            (entranceLongStubs center step output).card ≤ 2 * (cap + 4) ∧
            let cleared := entranceClearedCenters D clocks centers (entranceInspectionLimit D clocks) d changed
            let nomination := fun i ↦ if i ∈ cleared then none else D.nomination i
            let active := entranceActiveVertices
              ({D with field := output, nomination := nomination} : ClockTest ι) clocks ∅
            D.field ∈ entranceDecodedFields active start output record ∧
            (pair.2 = record.route ∨ pair.2 = LocalCounts.otherEnd record.route D.field) ∧
            (∃ hit, entranceMarkedContact active start D.field output record = some hit ∧
              hit.site ∈ Surgery.terminalSites pair.2 D.field ∧ hit.site ∈ Surgery.terminalSites pair.1 D.field) ∧
            (∃ gap, (gap, record) ∈ entranceRecords (entranceLongStubs center step output) (Finset.range 9)) ∧
            ∃ arriving, firstActiveArrival active start output = some arriving ∧
              arriving.head ∈ entranceTestSquare center step := by
  obtain ⟨m, j, a, hm, hentry, _, hj, _, hAct, hX, hY⟩ := fixed_entrance_cell_visit_passage start D.field
    center step hstep hregion depth low high hvisit hnJ hout hInactive
  let ref (p : CutStub (entranceTestSquare center step)) :=
    ((successor D.field)^[p.exitIndex D.field] p.dart).tail.toPoint
  have hprefix (k : ℕ) (hk : k < m) : ((successor D.field)^[k] start.dart).head ∈ outer ∧
      ((successor D.field)^[k] start.dart).head ∉ entranceActiveVertices D clocks ∅ :=
    ⟨start.head_before_exitIndex D.field (by omega), hInactive k (by omega)⟩
  refine ⟨m, a, hm, hentry, entranceWitnessPairs_card_ge center step cap anchors routes D clocks a
    (ref a) ref hgood, ?_⟩
  rintro ⟨b, q⟩ hpair
  obtain ⟨changed, output, record, hcard, hchanged, hfield, hrest⟩ :=
    entranceWitnessPairs_decoded_with_clearing start center step D clocks centers d hregion a hr j m
    hj (by omega) hentry hprefix (fun x hx h ↦ Finset.disjoint_left.mp hAct hx h)
    hX hY hd hTime hg hα hz hnom hmargin hpair
  refine ⟨changed, output, record, hcard, hchanged, hfield, ?_, hrest⟩
  have hcap := longCount_change_le (entranceTestSquare center step) (PackingExits.cutSquare center (8 * step))
    ((8 * (step : ℝ) + 1 / 2) / 100) changed D.field output
    (fun y hy ↦ not_ne_iff.mp (mt (hfield y).mpr hy))
  rw [entranceLongStubs_card]
  have hold := hgood.1
  omega

/-- A modified arrival in a test cell yields a shallow entrance when
the one-lattice-unit enlargement of the test cell is already in the
specified shallow core. -/
theorem reachesCore_of_firstActiveArrival_cell {outer core active : Finset Vertex}
    (start : CutStub outer) (ω : Config) (arriving : Dart) (center : Vertex) (step : ℕ)
    (hcore : core ⊆ outer) (hcell : square center (8*step+1) ⊆ core)
    (hhead : arriving.head ∈ entranceTestSquare center step)
    (harrive : firstActiveArrival active start ω = some arriving) : reachesCore start ω core active := by
  have hp : arriving.reverse.point 0 ∈ squarePoints center (8*step) := by
    change arriving.head ∈ square center (8*step) at hhead
    rw [mem_square] at hhead
    have h₁ : (center.1 : ℝ) - ((8*step : ℕ) : ℝ) ≤ arriving.head.1 := by
      simpa only [Int.cast_sub, Int.cast_natCast] using (Int.cast_le.mpr hhead.1 : (_ : ℝ) ≤ _)
    have h₂ : (arriving.head.1 : ℝ) ≤ center.1 + ((8*step : ℕ) : ℝ) := by
      simpa only [Int.cast_add, Int.cast_natCast] using (Int.cast_le.mpr hhead.2.1 : (_ : ℝ) ≤ _)
    have h₃ : (center.2 : ℝ) - ((8*step : ℕ) : ℝ) ≤ arriving.head.2 := by
      simpa only [Int.cast_sub, Int.cast_natCast] using (Int.cast_le.mpr hhead.2.2.1 : (_ : ℝ) ≤ _)
    have h₄ : (arriving.head.2 : ℝ) ≤ center.2 + ((8*step : ℕ) : ℝ) := by
      simpa only [Int.cast_add, Int.cast_natCast] using (Int.cast_le.mpr hhead.2.2.2 : (_ : ℝ) ≤ _)
    simpa [Dart.point, Dart.reverse, squarePoints, Vertex.toPoint] using And.intro h₁ (And.intro h₂ (And.intro h₃ h₄))
  have hp' : arriving.point 1 ∈ squarePoints center (8*step) := by
    rw [← Dart.point_reverse arriving 1, sub_self]
    exact hp
  have ht := mem_square_of_point_mem (e := arriving) (t := 1) (by simp) hp'
  exact reachesCore_of_firstActiveArrival_tail start ω arriving hcore (hcell ht) harrive

end Lorentz.Exposure
