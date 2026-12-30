import LorentzMirror.Moments.FixedDartJump

namespace LorentzMirror.Moments.CutVolume

open RouteSection LorentzMirror.Retention
open scoped Classical

variable {d B b : ℕ} {V : CutVolume d} {ω : Environment d}

private def physicalWidth (B b j : ℕ) : ℤ := (B : ℤ) * (b : ℤ)^j

private theorem width_pos (hB : 6 ≤ B) (hb : 16 * (3 ^ d + 2) ≤ b) (j : ℕ) :
    0 < physicalWidth B b j := by
  unfold physicalWidth
  have hp : 0 < 3 ^ d := by positivity
  exact mul_pos (by exact_mod_cast (show 0 < B by omega))
    (pow_pos (by exact_mod_cast (show 0 < b by omega)) _)

private noncomputable def fixedDartLeaves (anchor : Site d) (hB : 6 ≤ B)
    (hb : 16 * (3 ^ d + 2) ≤ b) (n : ℕ)
    (report : SlabRecords (PhysicalJumpReport d b) n) {e : V.Jump ω ∅}
    (sectionAtHit : V.RouteSection ω ∅ e) (hp : sectionAtHit.HasDiameter (jumpTrimDiameter B b n)) :
    SlabLeaves n → V.RouteSection ω ∅ e :=
  decodeLeafSections anchor b (physicalWidth B b) (jumpTrimDiameter B b)
    (width_pos hB hb) (fun j => (jumpTrimDiameter_scale B b d hB hb j).1)
    (fun j => (jumpTrimDiameter_scale B b d hB hb j).2.1.trans (by
      change physicalWidth B b j ≤ 3 * physicalWidth B b j
      linarith only [width_pos hB hb j]))
    (fun j => (jumpTrimDiameter_scale B b d hB hb j).2.2) n report sectionAtHit hp

/-- A mark-independent list of tiles that can contain a trimmed path.
The intersection with the box removes tiles that cannot contribute. -/
noncomputable def fixedDartNearbyTiles (V : CutVolume d)
    (anchor place : Site d) (width : ℤ) : Finset (Site d) :=
  let center := latticeCellIndex anchor width place
  (Finset.univ.image (fun f : Fin d → Fin 3 => fun i => center i + (f i : ℤ) - 1)) ∩
    V.sites.image (latticeCellIndex anchor width)

theorem fixedDartNearbyTiles_card (V : CutVolume d) (anchor place : Site d) (width : ℤ) :
    (V.fixedDartNearbyTiles anchor place width).card ≤ 3^d := by
  unfold fixedDartNearbyTiles
  refine (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_image_le.trans ?_)
  simp

/-- Visiting a nonretained tile in the trimmed prefix entails failure
on a deterministic list of at most `3^d` box tiles for this dart. -/
theorem RouteSection.fixedDart_firstHit_nearby {core : Finset (Site d)} {e : V.Jump ω core}
    (p : V.RouteSection ω core e) {a : V.ActiveDart ω}
    (ha : (V.alternating ω core).step^[p.start] e.val = a)
    (anchor : Site d) {s w : ℤ} (hs : 0 < s) (hsw : s ≤ w)
    (hit : p.ReachesDiameter s p.length) :
    (p.firstDiameterSection s hit).visitedTiles anchor w ⊆
      V.fixedDartNearbyTiles anchor (V.dartSite a.val) w := by
  intro t ht
  let q := p.firstDiameterSection s hit
  have hq := p.firstDiameterSection_diameter hs hit
  obtain ⟨j, hj, htile⟩ := (q.mem_visitedTiles _ _).mp ht
  have hstart : q.site 0 = V.dartSite a.val := by
    simp only [q, RouteSection.site, firstDiameterSection, add_zero, ha]
  let center := latticeCellIndex anchor w (V.dartSite a.val)
  have hindex (i : Fin d) : center i - 1 ≤ t i ∧ t i ≤ center i + 1 := by
    rw [← htile]
    change latticeCellIndex anchor w (V.dartSite a.val) i - 1 ≤
        latticeCellIndex anchor w (q.site j) i ∧
      latticeCellIndex anchor w (q.site j) i ≤ latticeCellIndex anchor w (V.dartSite a.val) i + 1
    rw [← hstart]
    exact latticeCellIndex_near anchor (q.site 0) (q.site j) (hs.trans_le hsw) i
      ((hq.1 j hj 0 (Nat.zero_le _) i).trans hsw)
      ((hq.1 0 (Nat.zero_le _) j hj i).trans hsw)
  let tags (i : Fin d) : Fin 3 := ⟨(t i - center i + 1).toNat, by have := hindex i; omega⟩
  have htags : (fun i => center i + (tags i : ℤ) - 1) = t := by
    funext i
    have := hindex i
    change center i + ((t i - center i + 1).toNat : ℤ) - 1 = t i
    omega
  have hsite : q.site j ∈ V.sites := by
    unfold RouteSection.site
    cases (((V.alternating ω core).step^[q.start + j] e.val)).val with
    | inl x => exact x.1.property
    | inr x => exact x.val.1.property
  exact Finset.mem_inter.mpr
    ⟨Finset.mem_image.mpr ⟨tags, Finset.mem_univ _, htags⟩,
      Finset.mem_image.mpr ⟨q.site j, hsite, htile⟩⟩

/-- Decode a binary report from a specified dart, using only the
matching and cuts. A dart that is inactive or does not reach the
prescribed diameter produces the empty candidate. -/
noncomputable def frozenFixedDartCandidates (anchor : Site d) (hB : 6 ≤ B)
    (hb : 16 * (3 ^ d + 2) ≤ b) (n : ℕ)
    (a : V.Dart) (report : SlabRecords (PhysicalJumpReport d b) n) : Finset (Site d) :=
  if ha : V.Active ω a then
    let suffix := frozenDartSuffix (⟨a, ha⟩ : V.ActiveDart ω)
    if hs : suffix.ReachesDiameter (jumpTrimDiameter B b n) suffix.length then
      frozenLeavesCandidates (fixedDartLeaves anchor hB hb n report
        (suffix.firstDiameterSection _ hs)
        (suffix.firstDiameterSection_diameter (jumpTrimDiameter_scale B b d hB hb n).1 hs))
        anchor B (B / 3)
    else ∅
  else ∅

theorem frozenFixedDartCandidates_subset (anchor : Site d) (hB : 6 ≤ B)
    (hb : 16 * (3 ^ d + 2) ≤ b) (n : ℕ)
    (a : V.Dart) (report : SlabRecords (PhysicalJumpReport d b) n) :
    frozenFixedDartCandidates (ω := ω) anchor hB hb n a report ⊆ V.sites := by
  unfold frozenFixedDartCandidates
  split
  · dsimp only
    split
    · exact frozenLeavesCandidates_subset_volume _ _ _ _
    · exact Finset.empty_subset _
  · exact Finset.empty_subset _

/-- A long exposed first hit in retained tiles supplies a successful
report of the frozen dart. The test of an entire candidate reads the
flags only after the binary record has been decoded. -/
theorem frozenFixedDartCandidates_success_retained [NeZero B]
    (anchor : Site d) (hB : 6 ≤ B) (hb : 16 * (3 ^ d + 2) ≤ b)
    (n top : ℕ) (hnt : n ≤ top) (base : Site d → Prop) (roots : Finset (Site d))
    (hroot : ∀ t ∈ roots, physicalTileGood b base top t)
    (mark : Site d → Bool) (corners : Finset (Site d))
    (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (hbottom : ∀ t ∈ physicalTileFrontier b top base roots top,
      tileLower anchor B t ∈ corners)
    {e : V.Jump ω (V.retainedCore ω mark corners hcell)}
    (p : V.RouteSection ω (V.retainedCore ω mark corners hcell) e)
    (a : V.ActiveDart ω) (ha : (V.alternating ω (V.retainedCore ω mark corners hcell)).step^[p.start]
      e.val = a)
    (hit : p.ReachesDiameter (jumpTrimDiameter B b n) p.length)
    (hret : (p.firstDiameterSection _ hit).visitedTiles anchor ((B : ℤ) * (b : ℤ)^n) ⊆
      physicalTileFrontier b top base roots (top - n))
    (transverse : Fin d → Fin d) (K M N : ℕ)
    (slice : ∀ c (hc : c ∈ corners) (L : CellLine d B),
      (Finset.univ.filter (fun k : Fin B =>
        CellLine.atOffset (transverse L.axis) (Function.update L.base L.axis k) ∉
          V.actualCompleteLines c (hcell c hc) ω)).card ≤ K)
    (hblank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hd : 0 < d) (hbudget : 2 * d * N + (2 * (M + 1)) * K ≤ B / 3 + 1)
    (hmarks : ∀ q : V.RouteSection ω _ e, q.Subsection (p.firstDiameterSection _ hit) →
      1 + B / 3 ≤ q.length →
      tileLower anchor B (latticeCellIndex anchor B (q.site 0)) ∈ corners →
      (Finset.univ.filter (fun j : Fin (B / 3) =>
        mark (q.site (1 + (j.val + 1))) = true)).card ≤ M) :
    ∃ report, N * 2^n ≤ (frozenFixedDartCandidates (ω := ω) anchor hB hb n a.val report).card ∧
      ∀ x ∈ frozenFixedDartCandidates (ω := ω) anchor hB hb n a.val report, mark x = false := by
  have hbpos : 0 < b := by
    have hp : 0 < 3 ^ d := by positivity
    omega
  let z := p.firstDiameterSection _ hit
  have hcorrect {f : V.Jump ω ∅} (q : V.RouteSection ω ∅ f)
      (hq : q.HasDiameter (jumpTrimDiameter B b n)) (entry : f = V.pathEntry ω e.val)
      (heq : entry ▸ q = z.fullSection) :
      ∃ report,
        let cand := frozenLeavesCandidates (fixedDartLeaves anchor hB hb n report q hq) anchor B (B / 3)
        N * 2^n ≤ cand.card ∧ ∀ x ∈ cand, mark x = false := by
    subst f
    change q = z.fullSection at heq
    subst q
    have hret' : z.fullSection.visitedTiles anchor (physicalWidth B b n) ⊆
        physicalTileFrontier b top base roots (top - n) := by
      intro t ht
      obtain ⟨i, hi, he⟩ := (z.fullSection.mem_visitedTiles _ _).mp ht
      exact hret ((z.mem_visitedTiles _ _).mpr ⟨i, hi, (congrArg (latticeCellIndex anchor _)
        (z.fullSection_site hi)).symm.trans he⟩)
    obtain ⟨report, hleaf, hsep⟩ := exists_correct_record_for_retained_leaves anchor b top base roots
      hbpos hroot (physicalWidth B b) (jumpTrimDiameter B b) (width_pos hB hb)
      (fun j => by simp [physicalWidth, pow_succ, mul_assoc])
      (fun j => (jumpTrimDiameter_scale B b d hB hb j).1)
      (fun j => (jumpTrimDiameter_scale B b d hB hb j).2.1)
      (fun j => (jumpTrimDiameter_scale B b d hB hb j).2.2) n hnt z.fullSection hq hret'
    let leaf := fixedDartLeaves anchor hB hb n report z.fullSection hq
    have hleaf' (j : SlabLeaves n) : (leaf j).Subsection z.fullSection ∧
        (leaf j).HasDiameter ((B / 2 : ℕ) : ℤ) ∧
        (leaf j).visitedTiles anchor B ⊆ physicalTileFrontier b top base roots top := by
      simpa only [leaf, fixedDartLeaves, jumpTrimDiameter, physicalWidth, pow_zero, mul_one] using hleaf j
    have hlen (j : SlabLeaves n) : 1 + B / 3 ≤ (leaf j).length := by
      have hh := (leaf j).base_leaf_window B hB (hleaf' j).2.1
      omega
    have hmarkLeaf (j : SlabLeaves n) :
        (Finset.univ.filter (fun k : Fin (B / 3) =>
          mark ((leaf j).site (1 + (k.val + 1))) = true)).card ≤ M := by
      obtain ⟨r, hr, he⟩ := z.pullback_fullSection (leaf j) (hleaf' j).1
      have hsite (k : Fin (B / 3)) : (leaf j).site (1 + (k.val + 1)) = r.site (1 + (k.val + 1)) := by
        rw [← he]
        apply r.fullSection_site
        have hh : 1 + B / 3 ≤ r.length := by simpa only [← he, RouteSection.fullSection] using hlen j
        have := k.isLt
        omega
      simp only [hsite]
      apply hmarks r hr (by simpa only [← he, RouteSection.fullSection] using hlen j)
      have hstart : (leaf j).site 0 = r.site 0 := by
        rw [← he]
        exact r.fullSection_site (Nat.zero_le _)
      rw [← hstart]
      exact hbottom _ ((hleaf' j).2.2 ((leaf j).mem_visitedTiles _ _ |>.mpr
        ⟨0, Nat.zero_le _, rfl⟩))
    have hretLeaf (j : SlabLeaves n) (i : ℕ) (hi : i ≤ (leaf j).length) :
        tileLower anchor B (latticeCellIndex anchor B ((leaf j).site i)) ∈ corners :=
      hbottom _ ((hleaf' j).2.2 ((leaf j).mem_visitedTiles _ _ |>.mpr ⟨i, hi, rfl⟩))
    refine ⟨report, ?_⟩
    simpa only [card_slabLeaves] using RouteSection.frozenLeavesCandidates_success mark corners hcell z leaf
      (fun j => (hleaf' j).1) hsep anchor transverse K M (B / 3) N slice hblank hd
      (by omega) hbudget hlen hmarkLeaf hretLeaf
  obtain ⟨hf, he, hsection⟩ := p.fixedDart_firstSection ha _ hit
  obtain ⟨report, hreport⟩ := hcorrect _ ((frozenDartSuffix a).firstDiameterSection_diameter
    (jumpTrimDiameter_scale B b d hB hb n).1 hf) he hsection
  refine ⟨report, ?_⟩
  simpa only [frozenFixedDartCandidates, dite_eq_left a.property, dite_eq_left hf] using hreport

/-- The fixed-dart report bound also follows from a mark cap on all
subsections of the first hit. -/
theorem frozenFixedDartCandidates_success [NeZero B]
    (anchor : Site d) (hB : 6 ≤ B) (hb : 16 * (3 ^ d + 2) ≤ b)
    (n top : ℕ) (hnt : n ≤ top) (base : Site d → Prop) (roots : Finset (Site d))
    (hroot : ∀ t ∈ roots, physicalTileGood b base top t)
    (mark : Site d → Bool) (corners : Finset (Site d))
    (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (hbottom : ∀ t ∈ physicalTileFrontier b top base roots top,
      tileLower anchor B t ∈ corners)
    {e : V.Jump ω (V.retainedCore ω mark corners hcell)}
    (p : V.RouteSection ω (V.retainedCore ω mark corners hcell) e)
    (a : V.ActiveDart ω) (ha : (V.alternating ω (V.retainedCore ω mark corners hcell)).step^[p.start]
      e.val = a)
    (hit : p.ReachesDiameter (jumpTrimDiameter B b n) p.length)
    (hret : (p.firstDiameterSection _ hit).visitedTiles anchor ((B : ℤ) * (b : ℤ)^n) ⊆
      physicalTileFrontier b top base roots (top - n))
    (transverse : Fin d → Fin d) (K M N : ℕ)
    (slice : ∀ c (hc : c ∈ corners) (L : CellLine d B),
      (Finset.univ.filter (fun k : Fin B =>
        CellLine.atOffset (transverse L.axis) (Function.update L.base L.axis k) ∉
          V.actualCompleteLines c (hcell c hc) ω)).card ≤ K)
    (hblank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hd : 0 < d) (hbudget : 2 * d * N + (2 * (M + 1)) * K ≤ B / 3 + 1)
    (hmarks : ∀ q : V.RouteSection ω _ e, q.Subsection (p.firstDiameterSection _ hit) →
      1 + B / 3 ≤ q.length →
      (Finset.univ.filter (fun j : Fin (B / 3) =>
        mark (q.site (1 + (j.val + 1))) = true)).card ≤ M) :
    ∃ report, N * 2^n ≤ (frozenFixedDartCandidates (ω := ω) anchor hB hb n a.val report).card ∧
      ∀ x ∈ frozenFixedDartCandidates (ω := ω) anchor hB hb n a.val report, mark x = false := by
  exact frozenFixedDartCandidates_success_retained anchor hB hb n top hnt base roots hroot
    mark corners hcell hbottom p a ha hit hret transverse K M N slice hblank hd hbudget
    (fun q hq hl _ => hmarks q hq hl)

end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Moments

open MeasureTheory CutVolume
open scoped ENNReal unitInterval

/-- The actual clock cuts can be averaged after the frozen report
bound. The fixed dart may depend on the cut configuration, giving
separate estimates for the two possible outgoing half-bonds. -/
theorem frozenFixedDart_report_probability {d B b : ℕ}
    (sites : Finset (Site d)) (p : ℝ) (hp : 0 < density p) (rate : I)
    (anchor : Site d) (hB : 6 ≤ B) (hb : 16 * (3 ^ d + 2) ≤ b) (n N : ℕ) (c : ℝ)
    (hcost : c + Real.log ((((3 * b) ^ d + 1) ^ (3 ^ d) : ℕ) : ℝ) ≤
      (flagLowerMass d p).toReal * N)
    (a : ∀ cuts : CutSample sites, (sampleVolume sites cuts).Dart) :
    markedFiniteLaw sites p rate {z | ∃ report,
      let candidate := CutVolume.frozenFixedDartCandidates
        (ω := extendSample sites (fun i => (z.1 i).2)) anchor hB hb n (a z.2) report
      N * 2^n ≤ candidate.card ∧ ∀ x : sites, x.val ∈ candidate → (z.1 x).1 = false} ≤
      ENNReal.ofReal (Real.exp (-c * (2 ^ n : ℕ))) := by
  classical
  let event : Set (MarkedSample sites × CutSample sites) := {z | ∃ report,
    let candidate := CutVolume.frozenFixedDartCandidates
      (ω := extendSample sites (fun i => (z.1 i).2)) anchor hB hb n (a z.2) report
    N * 2^n ≤ candidate.card ∧ ∀ x : sites, x.val ∈ candidate → (z.1 x).1 = false}
  change markedFiniteLaw sites p rate event ≤ _
  have hm : MeasurableSet event := event.toFinite.measurableSet
  rw [markedFiniteLaw, Measure.prod_apply_symm hm]
  refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp (-c * (2 ^ n : ℕ)))) ?_) ?_
  · intro cuts
    let raw (ω : FrozenSample sites) (report : SlabRecords (PhysicalJumpReport d b) n) :=
      CutVolume.frozenFixedDartCandidates (ω := extendSample sites ω) anchor hB hb n (a cuts) report
    let candidate (ω : FrozenSample sites) (report : SlabRecords (PhysicalJumpReport d b) n) :
        Finset sites := sites.attach.filter fun x => x.val ∈ raw ω report
    have hcard (ω : FrozenSample sites) (report : SlabRecords (PhysicalJumpReport d b) n) :
        (candidate ω report).card = (raw ω report).card := by
      let embed : (↑sites : Type _) ↪ Site d := ⟨Subtype.val, Subtype.val_injective⟩
      have hs : (candidate ω report).map embed = raw ω report := by
        ext x
        constructor
        · intro hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
          exact (Finset.mem_filter.mp hy).2
        · intro hx
          have hsite := CutVolume.frozenFixedDartCandidates_subset
            (ω := extendSample sites ω) anchor hB hb n (a cuts) report hx
          exact Finset.mem_map.mpr ⟨⟨x, hsite⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx⟩, rfl⟩
      rw [← hs, Finset.card_map]
    apply CutVolume.RouteSection.physicalJump_report_failure_exp sites p hp b n N c hcost candidate
    intro z hz
    change (z, cuts) ∈ event at hz
    obtain ⟨report, hcount, hblank⟩ := hz
    exact ⟨report, by rwa [hcard], fun x hx => hblank x (Finset.mem_filter.mp hx).2⟩
  · simp

end LorentzMirror.Moments
