module

public import Lorentz.ExposureGoodCell

@[expose] public section

namespace Lorentz.Exposure

open Function

/-- A specified first active hit determines exactly the arriving dart
returned by the switched exposure. -/
theorem firstActiveArrival_eq_of_prefix {inside active : Finset Vertex}
    (a : CutStub inside) (ω : Config) (n : ℕ)
    (hprefix : ∀ j < n, ((successor ω)^[j] a.dart).head ∈ inside ∧
      ((successor ω)^[j] a.dart).head ∉ active)
    (hhit : ((successor ω)^[n] a.dart).head ∈ inside ∧
      ((successor ω)^[n] a.dart).head ∈ active) :
    firstActiveArrival active a ω = some ((successor ω)^[n] a.dart) := by
  let start : WireEnd inside active :=
    ⟨a.dart, fun h ↦ a.tail_outside (Finset.mem_sdiff.mp h).1, Or.inr a.head_inside⟩
  have hs : start.stopIndex ω = n := by
    apply le_antisymm
    · by_contra! hn
      have h := start.head_before_stopIndex ω hn
      exact (Finset.mem_sdiff.mp h).2 hhit.2
    · by_contra! hn
      have h := hprefix _ hn
      exact start.lastDart_head_stop ω (by
        rw [start.lastDart_eq_at_stopIndex ω]
        exact Finset.mem_sdiff.mpr h)
  have hd := start.lastDart_eq_at_stopIndex ω
  rw [hs] at hd
  change (if (start.lastDart ω).head ∈ inside then some (start.lastDart ω) else none) = _
  rw [hd, ite_eq_left hhit.1]

/-- After a switch joins the incoming prefix to an anchored terminal
passage, the first active arrival is on that passage. It may precede the
particular anchor used to build the switch. -/
theorem entranceJoined_of_anchored_passage {outer region active : Finset Vertex}
    (start : CutStub outer) (joined : CutStub region) (output : Config)
    (hregion : region ⊆ outer) (m j : ℕ) (hj : j < joined.exitIndex output)
    (hstart : (successor output)^[m] start.dart = joined.dart)
    (hprefix : ∀ k < m, ((successor output)^[k] start.dart).head ∈ outer ∧
      ((successor output)^[k] start.dart).head ∉ active)
    (hanchor : ((successor output)^[j] joined.dart).head ∈ active) :
    ∃ i ≤ j, firstActiveArrival active start output =
        some ((successor output)^[i] joined.dart) ∧
      entranceJoined region active start output = some joined := by
  have hex : ∃ i, ((successor output)^[i] joined.dart).head ∈ active := ⟨j, hanchor⟩
  let n := Nat.find hex
  have hn : n ≤ j := Nat.find_min' hex hanchor
  have hnhit : ((successor output)^[n] joined.dart).head ∈ active := Nat.find_spec hex
  have hbefore (i : ℕ) (hi : i < n) : ((successor output)^[i] joined.dart).head ∉ active :=
    Nat.find_min hex hi
  have he (k : ℕ) : (successor output)^[k + m] start.dart = (successor output)^[k] joined.dart := by
    rw [iterate_add_apply, hstart]
  have hhit : ((successor output)^[n + m] start.dart).head ∈ outer ∧
      ((successor output)^[n + m] start.dart).head ∈ active := by
    rw [he]
    exact ⟨hregion (joined.head_before_exitIndex output (hn.trans_lt hj)), hnhit⟩
  have hpre (k : ℕ) (hk : k < n + m) :
      ((successor output)^[k] start.dart).head ∈ outer ∧
        ((successor output)^[k] start.dart).head ∉ active := by
    by_cases h : k < m
    · exact hprefix k h
    · have heq : k - m + m = k := by omega
      rw [← heq, he]
      exact ⟨hregion (joined.head_before_exitIndex output (by omega)), hbefore _ (by omega)⟩
  have harrival := firstActiveArrival_eq_of_prefix start output (n + m) hpre hhit
  rw [he] at harrival
  exact ⟨n, hn, harrival, entranceJoined_eq start output joined n (by omega) harrival⟩

/-- In the earlier-traversal case, a switched local passage with an active
anchor produces the original field in the genuine modified-arrival decoder. -/
theorem entranceDecodedFields_earlier_of_anchored_passage {outer region active : Finset Vertex}
    (start : CutStub outer) (leftover joined : CutStub region) (old : Config)
    (contact : Surgery.Arrival) (p : Pairing) (hp : p ≠ old contact.site)
    (hregion : region ⊆ outer) (m j : ℕ)
    (hj : j < joined.exitIndex (Surgery.switch old contact.site p))
    (hstart : (successor (Surgery.switch old contact.site p))^[m] start.dart = joined.dart)
    (hprefix : ∀ k < m, ((successor (Surgery.switch old contact.site p))^[k] start.dart).head ∈ outer ∧
      ((successor (Surgery.switch old contact.site p))^[k] start.dart).head ∉ active)
    (hanchor : ((successor (Surgery.switch old contact.site p))^[j] joined.dart).head ∈ active)
    (cert : Surgery.ContactPrefix
      (Surgery.terminalSites joined (Surgery.switch old contact.site p))
      (Surgery.indexedArrivals (leftover.trace (Surgery.switch old contact.site p)).dropLast) contact) :
    old ∈ entranceDecodedFields active start (Surgery.switch old contact.site p) (.earlier leftover) := by
  obtain ⟨i, hi, harrival, _⟩ := entranceJoined_of_anchored_passage start joined
    (Surgery.switch old contact.site p) hregion m j hj hstart hprefix hanchor
  exact entranceDecodedFields_earlier start leftover joined old contact p i hp
    (hi.trans hj.le) harrival cert

/-- In the two-switch case, the same anchored-passage argument supplies
the actual first active arrival used by the inverse record. -/
theorem entranceDecodedFields_fresh_of_anchored_passage {outer region active : Finset Vertex}
    (start : CutStub outer) (record : Surgery.TwoSwitchRecord region) (joined : CutStub region)
    (old output : Config) (hregion : region ⊆ outer) (m j : ℕ) (hj : j < joined.exitIndex output)
    (hstart : (successor output)^[m] start.dart = joined.dart)
    (hprefix : ∀ k < m, ((successor output)^[k] start.dart).head ∈ outer ∧
      ((successor output)^[k] start.dart).head ∉ active)
    (hanchor : ((successor output)^[j] joined.dart).head ∈ active)
    (cert : Surgery.TwoSwitchCertificate record old output (Surgery.terminalSites joined output) none) :
    old ∈ entranceDecodedFields active start output (.fresh record) := by
  obtain ⟨i, hi, harrival, _⟩ :=
    entranceJoined_of_anchored_passage start joined output hregion m j hj hstart hprefix hanchor
  exact entranceDecodedFields_fresh start record joined old output i (hi.trans hj.le) harrival cert

/-- A fixed absolute dart index for the first cell visit in the
last-low-to-first-high portion of the original terminal path. -/
noncomputable def firstEntranceVisit {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    (depth : Point → ℝ) (low high : ℝ) (belongs : Point → Prop) : Option ℕ := by
  classical
  exact do
    let band ← entranceBand a ω depth low high
    let top ← (a.trace ω).findIdx? (fun e ↦ decide (∃ t ∈ Set.Icc (0 : ℝ) 1, depth (e.point t) = high))
    let j ← firstBandVisit band belongs
    return top + 1 - band.length + j

theorem firstEntranceVisit_spec {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    (depth : Point → ℝ) (low high : ℝ) (belongs : Point → Prop) {n : ℕ}
    (h : firstEntranceVisit a ω depth low high belongs = some n) :
    ∃ (lo hi : ℕ) (hhi : hi < (a.trace ω).length) (hn : n < (a.trace ω).length),
      lo ≤ n ∧ n ≤ hi ∧
      (∃ t ∈ Set.Icc (0 : ℝ) 1, depth ((a.trace ω)[hi].point t) = high) ∧
      (∀ k (hk : k < hi), ¬∃ t ∈ Set.Icc (0 : ℝ) 1,
        depth (((a.trace ω)[k]'(hk.trans hhi)).point t) = high) ∧
      (∃ t ∈ Set.Icc (0 : ℝ) 1, belongs (((a.trace ω)[n]'hn).point t)) := by
  classical
  let trace := a.trace ω
  let hit (level : ℝ) (d : Dart) : Bool :=
    decide (∃ t ∈ Set.Icc (0 : ℝ) 1, depth (d.point t) = level)
  change (entranceBand a ω depth low high |>.bind fun band ↦
    (trace.findIdx? (hit high)).bind fun top ↦
      (firstBandVisit band belongs).bind fun j ↦ some (top + 1 - band.length + j)) = some n at h
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨band, hband, top, htop, j, hj, hn⟩ := h
  change ((trace.findIdx? (hit high)).bind fun highIndex ↦
    ((trace.take highIndex).reverse.findIdx? (hit low)).bind fun fromEnd ↦
      some ((trace.drop (highIndex - (fromEnd + 1))).take (fromEnd + 2))) = some band at hband
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hband
  obtain ⟨hi, hhi, r, hr, rfl⟩ := hband
  have he : top = hi := Option.some.inj (htop.symm.trans hhi)
  subst top
  obtain ⟨hhiLen, hhiFirst⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp hhi
  have hrLen := (List.findIdx?_eq_some_iff_findIdx_eq.mp hr).1
  simp only [List.length_reverse, List.length_take] at hrLen
  have hrhi : r < hi := hrLen.trans_le (Nat.min_le_left _ _)
  let lo := hi - (r + 1)
  let band := (trace.drop lo).take (r + 2)
  have hbLen : band.length = r + 2 := by
    simp only [band, List.length_take, List.length_drop]
    exact Nat.min_eq_left (by dsimp [lo]; omega)
  have hlo : lo = hi + 1 - band.length := by rw [hbLen]; dsimp [lo]; omega
  have hnj : n = lo + j := by
    rw [hlo]
    exact hn.symm
  obtain ⟨hjLen, hjhit, _⟩ := firstBandVisit_spec hj
  change j < band.length at hjLen
  have hjbound : j < r + 2 := hbLen ▸ hjLen
  have hnhi : n ≤ hi := by rw [hnj]; dsimp [lo]; omega
  refine ⟨lo, hi, hhiLen, hnhi.trans_lt hhiLen, by omega, hnhi, ?_, ?_, ?_⟩
  · exact of_decide_eq_true ((List.findIdx_eq hhiLen).mp hhiFirst).1
  · intro k hk
    have hp := ((List.findIdx_eq hhiLen).mp hhiFirst).2 k hk
    exact of_decide_eq_false hp
  · clear hn
    subst n
    simpa only [band, List.getElem_take, List.getElem_drop] using hjhit

/-- The window choice is fixed by the designated coordinates, following
the natural order of the nine allowed gaps. -/
noncomputable def admissibleEntranceGaps (avoid : Fin 6 → ℝ) : Finset (Fin 9) :=
  open Classical in Finset.univ.filter
    (fun g ↦ ∀ i, (1 : ℝ) / 25 ≤ |avoid i - entranceGapCoordinate g|)

theorem admissibleEntranceGaps_nonempty (avoid : Fin 6 → ℝ) :
    (admissibleEntranceGaps avoid).Nonempty := by
  classical
  obtain ⟨g, hg⟩ := exists_entranceGap (by decide) avoid
  exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩

noncomputable def firstAdmissibleEntranceGap (avoid : Fin 6 → ℝ) : Fin 9 :=
  (admissibleEntranceGaps avoid).min' (admissibleEntranceGaps_nonempty avoid)

theorem firstAdmissibleEntranceGap_spec (avoid : Fin 6 → ℝ) (i : Fin 6) :
    (1 : ℝ) / 25 ≤ |avoid i - entranceGapCoordinate (firstAdmissibleEntranceGap avoid)| := by
  classical
  have h := Finset.min'_mem (admissibleEntranceGaps avoid) (admissibleEntranceGaps_nonempty avoid)
  change firstAdmissibleEntranceGap avoid ∈ admissibleEntranceGaps avoid at h
  unfold admissibleEntranceGaps at h
  exact (Finset.mem_filter.mp h).2 i

/-- The four terminal endpoints and the two designated interior points
that determine the gap used by one pair of local paths. -/
noncomputable def routeAvoidCoordinates (center : Vertex) (r : ℕ) (ω : Config)
    (a b : CutStub (square center r)) (pa pb : Point) : Fin 6 → ℝ :=
  let x (p : Point) := (entranceNormalize center r p).1
  ![x (a.dart.point (1 / 2)), x ((LocalCounts.otherEnd a ω).dart.point (1 / 2)),
    x (b.dart.point (1 / 2)), x ((LocalCounts.otherEnd b ω).dart.point (1 / 2)), x pa, x pb]

theorem entranceRoute_ne_of_endpoint_margin {center : Vertex} {r : ℕ} {ω : Config}
    {g : Fin 9} {a q : CutStub (square center r)} (hq : crossesEntranceRoute center r g ω q)
    (ha : (1 : ℝ) / 25 ≤
      |(entranceNormalize center r (a.dart.point (1 / 2))).1 - entranceGapCoordinate g|) :
    q ≠ a := by
  intro h
  subst q
  rcases hq.1 with h | h
  · have he := h.1.2
    simp only [ite_true] at he
    rcases le_abs.mp ha with hh | hh <;>
      linarith only [hh, (abs_le.mp he).1, (abs_le.mp he).2]
  · have he := h.1.2
    simp only [Bool.false_eq_true, ite_false] at he
    rcases le_abs.mp ha with hh | hh <;>
      linarith only [hh, (abs_le.mp he).1, (abs_le.mp he).2]

/-- The forward choices use the actual marked physical paths and the
route paths at the deterministically selected gap of each marked path. -/
noncomputable def entranceWitnessPairs {ι : Type*} [Fintype ι] (center : Vertex) (step : ℕ)
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (a : CutStub (entranceTestSquare center step))
    (pa : Point) (pb : CutStub (entranceTestSquare center step) → Point) :
    Finset (CutStub (entranceTestSquare center step) × CutStub (entranceTestSquare center step)) :=
  open Classical in
  (markedTerminals (entranceTestSquare center step) (entranceAnchorCore center step)
    D.field D.nomination (activeAnchorMask D clocks)).biUnion fun b ↦
      {b} ×ˢ entranceRoutePaths center (8 * step)
        (firstAdmissibleEntranceGap (routeAvoidCoordinates center (8 * step) D.field a b pa (pb b)))
        D.field

theorem entranceWitnessPairs_card_ge {ι : Type*} [Fintype ι] (center : Vertex)
    (step cap anchors routes : ℕ) (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ)
    (a : CutStub (entranceTestSquare center step)) (pa : Point)
    (pb : CutStub (entranceTestSquare center step) → Point)
    (h : goodEntranceCell center step cap anchors routes D clocks) :
    anchors * routes ≤ (entranceWitnessPairs center step D clocks a pa pb).card := by
  classical
  let M := markedTerminals (entranceTestSquare center step) (entranceAnchorCore center step)
    D.field D.nomination (activeAnchorMask D clocks)
  let Q (b : CutStub (entranceTestSquare center step)) : Finset (CutStub (entranceTestSquare center step)) :=
    entranceRoutePaths center (8 * step)
    (firstAdmissibleEntranceGap (routeAvoidCoordinates center (8 * step) D.field a b pa (pb b)))
    D.field
  have hdisj : Set.PairwiseDisjoint (↑M) (fun b ↦ ({b} : Finset _) ×ˢ Q b) := by
    intro b _ b' _ hne
    exact Finset.disjoint_left.mpr fun q h₁ h₂ ↦ hne
      ((Finset.mem_singleton.mp (Finset.mem_product.mp h₁).1).symm.trans
        (Finset.mem_singleton.mp (Finset.mem_product.mp h₂).1))
  change anchors * routes ≤ (M.biUnion fun b ↦ ({b} : Finset _) ×ˢ Q b).card
  rw [Finset.card_biUnion hdisj]
  calc
    _ ≤ M.card * routes := Nat.mul_le_mul_right _ h.2.1
    _ = ∑ _b ∈ M, routes := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b _
      rw [Finset.card_product, Finset.card_singleton, one_mul]
      exact h.2.2 (firstAdmissibleEntranceGap
        (routeAvoidCoordinates center (8 * step) D.field a b pa (pb b)))

/-- Each candidate uses a route different from both local passages. The
endpoint exclusion is checked for the gap chosen for that pair. -/
theorem entranceWitnessPairs_route_distinct {ι : Type*} [Fintype ι] (center : Vertex)
    (step : ℕ) (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ)
    (a : CutStub (entranceTestSquare center step)) (pa : Point)
    (pb : CutStub (entranceTestSquare center step) → Point)
    {b q : CutStub (entranceTestSquare center step)}
    (h : (b, q) ∈ entranceWitnessPairs center step D clocks a pa pb) :
    q ≠ a ∧ q ≠ b := by
  classical
  obtain ⟨b', _, hq⟩ := Finset.mem_biUnion.mp h
  have hb := Finset.mem_singleton.mp (Finset.mem_product.mp hq).1
  change b = b' at hb
  subst b'
  let avoid := routeAvoidCoordinates center (8 * step) D.field a b pa (pb b)
  have hroute := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
  exact ⟨entranceRoute_ne_of_endpoint_margin hroute (firstAdmissibleEntranceGap_spec avoid 0),
    entranceRoute_ne_of_endpoint_margin hroute (firstAdmissibleEntranceGap_spec avoid 2)⟩

/-- The fixed gap excludes both orientations of the incoming and marked
passages. An incoming passage avoiding retained anchors is also distinct
from the marked path in either orientation, so the three bond supports
are pairwise disjoint. -/
theorem entranceWitnessPairs_bond_disjoint {ι : Type*} [Fintype ι] (center : Vertex) (step : ℕ)
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ)
    (a : CutStub (entranceTestSquare center step)) (pa : Point)
    (pb : CutStub (entranceTestSquare center step) → Point)
    {b q : CutStub (entranceTestSquare center step)}
    (h : (b, q) ∈ entranceWitnessPairs center step D clocks a pa pb)
    (havoid : ∀ i x, activeAnchorMask D clocks i = true → D.nomination i = some x →
      x ∉ entranceAnchorCore center step ∨ ¬ ArmCollisionSums.touches x (a.trace D.field)) :
    Disjoint (TraceSegment.support (a.trace D.field)) (TraceSegment.support (b.trace D.field)) ∧
    Disjoint (TraceSegment.support (q.trace D.field)) (TraceSegment.support (a.trace D.field)) ∧
    Disjoint (TraceSegment.support (q.trace D.field)) (TraceSegment.support (b.trace D.field)) := by
  classical
  obtain ⟨b', hmark, hp⟩ := Finset.mem_biUnion.mp h
  have hb := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
  change b = b' at hb
  subst b'
  obtain ⟨_, i, hkeep, x, hcore, hnom, htouch⟩ := mem_markedTerminals.mp hmark
  have hn : ¬ ArmCollisionSums.touches x (a.trace D.field) :=
    (havoid i x hkeep hnom).resolve_left (not_not_intro hcore)
  let avoid := routeAvoidCoordinates center (8 * step) D.field a b pa (pb b)
  have hroute := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
  refine ⟨Surgery.terminalSupports_disjoint D.field a b ?_ ?_,
    Surgery.terminalSupports_disjoint D.field q a ?_ ?_,
    Surgery.terminalSupports_disjoint D.field q b ?_ ?_⟩
  · intro he
    exact hn (he ▸ htouch)
  · intro he
    apply hn
    rw [he, Surgery.reverseStub_trace]
    exact (ArmCollisionSums.touches_reverse _ _).mpr htouch
  · exact entranceRoute_ne_of_endpoint_margin hroute (firstAdmissibleEntranceGap_spec avoid 0)
  · exact entranceRoute_ne_of_endpoint_margin hroute (firstAdmissibleEntranceGap_spec avoid 1)
  · exact entranceRoute_ne_of_endpoint_margin hroute (firstAdmissibleEntranceGap_spec avoid 2)
  · exact entranceRoute_ne_of_endpoint_margin hroute (firstAdmissibleEntranceGap_spec avoid 3)

/-- Extract the actual oriented local terminal passage containing a
specified dart arrival. A later dart outside the test square bounds
the exit index of that passage. -/
theorem localPassage_at_visit {outer region : Finset Vertex} (hregion : region ⊆ outer)
    (a : CutStub outer) (ω : Config) {n J : ℕ} (hnJ : n ≤ J)
    (hvisit : ((successor ω)^[n] a.dart).head ∈ region)
    (hstop : ((successor ω)^[J] a.dart).head ∉ region) :
    ∃ (m : ℕ) (localPath : CutStub region), m ≤ n ∧
      localPath.dart = (successor ω)^[m] a.dart ∧
      n - m < localPath.exitIndex ω ∧ m + localPath.exitIndex ω ≤ J ∧
      ((successor ω)^[n - m] localPath.dart) = (successor ω)^[n] a.dart := by
  classical
  let atDart (k : ℕ) := (successor ω)^[k] a.dart
  let outside := (Finset.range (n + 1)).filter
    (fun k ↦ (atDart k).tail ∉ region)
  have hnonempty : outside.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩⟩
    simpa [atDart] using fun h ↦ a.tail_outside (hregion h)
  let m := outside.max' hnonempty
  have hm : m ∈ outside := Finset.max'_mem _ _
  have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
  have hhead : (atDart m).head ∈ region := by
    by_cases he : m = n
    · rw [he]
      exact hvisit
    · by_contra! hbad
      have hs : m + 1 ∈ outside := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        simpa [atDart, iterate_succ_apply', successor_tail] using hbad
      have hh := Finset.le_max' outside (m + 1) hs
      exact (Nat.not_succ_le_self m) hh
  let localPath : CutStub region := ⟨atDart m, hhead, (Finset.mem_filter.mp hm).2⟩
  have he (i : ℕ) : (successor ω)^[i] localPath.dart = atDart (i + m) := by
    change (successor ω)^[i] ((successor ω)^[m] a.dart) = _
    rw [← iterate_add_apply]
  have hle : localPath.exitIndex ω ≤ J - m := by
    refine Nat.find_min' _ ?_
    rwa [he, Nat.sub_add_cancel (hmn.trans hnJ)]
  have hv : n - m < localPath.exitIndex ω := by
    by_contra! hlate
    have hout := localPath.head_exitIndex ω
    rw [he] at hout
    have hne : localPath.exitIndex ω + m ≠ n := by
      intro h
      rw [h] at hout
      exact hout hvisit
    have hs : localPath.exitIndex ω + m + 1 ∈ outside := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      simpa [atDart, iterate_succ_apply', successor_tail] using hout
    have hmax := Finset.le_max' outside _ hs
    omega
  exact ⟨m, localPath, hmn, rfl, hv, by omega,
    (he (n - m)).trans (by rw [Nat.sub_add_cancel hmn])⟩

/-- Apply the local extraction to the actual fixed depth-band visit rule. -/
theorem localPassage_at_fixed_visit {outer region : Finset Vertex} (hregion : region ⊆ outer)
    (a : CutStub outer) (ω : Config) (depth : Point → ℝ) (low high : ℝ)
    (belongs : Point → Prop) {n J : ℕ}
    (hvisit : firstEntranceVisit a ω depth low high belongs = some n)
    (hneighborhood : ∀ (d : Dart) (t : ℝ), 0 ≤ t → t ≤ 1 → belongs (d.point t) → d.head ∈ region)
    (hnJ : n ≤ J) (hout : ((successor ω)^[J] a.dart).head ∉ region) :
    ∃ (m : ℕ) (localPath : CutStub region), m ≤ n ∧
      localPath.dart = (successor ω)^[m] a.dart ∧
      n - m < localPath.exitIndex ω ∧ m + localPath.exitIndex ω ≤ J ∧
      ((successor ω)^[n - m] localPath.dart) = (successor ω)^[n] a.dart := by
  obtain ⟨_, _, _, hn, _, _, _, _, t, ht, hp⟩ := firstEntranceVisit_spec a ω depth low high belongs hvisit
  have hin := hneighborhood _ t ht.1 ht.2 hp
  rw [a.trace_getElem] at hin
  exact localPassage_at_visit hregion a ω hnJ hin hout

end Lorentz.Exposure
