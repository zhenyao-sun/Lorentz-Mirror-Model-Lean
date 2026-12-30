import LorentzMirror.Moments.LocalHierarchyTests
import LorentzMirror.Moments.BranchingJumpBudget

namespace LorentzMirror.Moments
open CutVolume CutVolume.RouteSection LorentzMirror.Retention MeasureTheory
open scoped Classical ENNReal unitInterval

variable {d B b top : ℕ} [NeZero B]

/-- A mark-only event has exactly its original box mass under the full
marked-and-cut experiment. This applies to the uncut witness event. -/
theorem markedFiniteLaw_uncut_event (sites : Finset (Site d)) (p : ℝ) (rate : I)
    (s : Set (MarkedSample sites)) :
    markedFiniteLaw sites p rate (Prod.fst ⁻¹' s) = markedBoxLaw sites p s := by
  have hset : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set (CutSample sites)) := by ext z; simp
  rw [hset, markedFiniteLaw, Measure.prod_prod, measure_univ, mul_one]

/-- A physical bottom cell belonging to the genuine root is wholly
inside the full box. -/
theorem cellSites_tileLower_subset_fullBox (anchor : Site d) (hb : 0 < b)
    (x : Site d) (hx : (tileParent b)^[top] x ∈ ({0} : Finset (Site d))) :
    cellSites (tileLower anchor B x) B ⊆ cellSites anchor (B*b^top) := by
  have hbound (i : Fin d) : 0 ≤ x i ∧ x i < (b : ℤ)^top := by
    have hp : 0 < (b : ℤ)^top := pow_pos (by exact_mod_cast hb) _
    have he := congrFun (Finset.mem_singleton.mp hx) i
    rw [iterate_tileParent_apply] at he
    change x i / (b : ℤ)^top = 0 at he
    have h₁ := Int.ediv_mul_le (x i) hp.ne'
    have h₂ := Int.lt_ediv_add_one_mul_self (x i) hp
    rw [he, zero_mul] at h₁
    rw [he, zero_add, one_mul] at h₂
    exact ⟨h₁,h₂⟩
  intro y hy
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hy
  let offset (i : Fin d) := x i * (B : ℤ) + (q i).val
  have hpos (i : Fin d) : 0 ≤ offset i :=
    add_nonneg (mul_nonneg (hbound i).1 (by positivity)) (by positivity)
  have hlt (i : Fin d) : offset i < ((B*b^top : ℕ) : ℤ) := by
    have hq : ((q i).val : ℤ) < B := by exact_mod_cast (q i).isLt
    have hx' : x i + 1 ≤ (b : ℤ)^top := by have hh := (hbound i).2; omega
    have hm := mul_le_mul_of_nonneg_right hx' (show (0 : ℤ) ≤ B by positivity)
    push_cast
    dsimp [offset]
    nlinarith only [hm,hq]
  let q' (i : Fin d) : Fin (B*b^top) := ⟨(offset i).toNat, by
    have h' := hlt i
    rw [← Int.toNat_of_nonneg (hpos i)] at h'
    exact_mod_cast h'⟩
  refine Finset.mem_image.mpr ⟨q',Finset.mem_univ _,funext fun i => ?_⟩
  change anchor i + ((offset i).toNat : ℤ) = (anchor i + x i * (B : ℤ)) + (q i : ℤ)
  rw [Int.toNat_of_nonneg (hpos i)]
  dsimp [offset]
  ring

/-- The actual physical local predicate, false outside full cells of the
box. The same predicate with the uncut volume fixes the old hierarchy. -/
noncomputable def momentCellBase (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
    (anchor : Site d) (B : ℕ) [NeZero B] (L K M : ℕ) (h : ℝ) (x : Site d) : Prop :=
  ∃ inside : cellSites (tileLower anchor B x) B ⊆ V.sites,
    MomentCellGood V ω mark (tileLower anchor B x) inside L K M h

theorem momentCellBase_uncut_to_sample (sites : Finset (Site d)) (cuts : CutSample sites)
    (ω : Environment d) (mark : Site d → Bool) (anchor : Site d)
    (B : ℕ) [NeZero B] (L K M : ℕ) (h : ℝ) (x : Site d) :
    momentCellBase ⟨sites,fun _ => false⟩ ω mark anchor B L K M h x →
      momentCellBase (sampleVolume sites cuts) ω mark anchor B L K M h x := by
  rintro ⟨inside, good⟩
  exact ⟨inside,momentCellGood_mono_cuts sites ω mark _ _ (by simp) _ inside L K M h good⟩

/-- Corners of all actually retained bottom cells. -/
noncomputable def frontierCorners (anchor : Site d) (B b top : ℕ)
    (base : Site d → Prop) : Finset (Site d) :=
  if physicalTileGood b base top 0 then
    (physicalTileFrontier b top base {0} top).image (tileLower anchor B)
  else ∅

theorem frontierCorners_of_good {anchor : Site d} {base : Site d → Prop} (h : physicalTileGood b base top 0) :
    frontierCorners anchor B b top base =
      (physicalTileFrontier b top base {0} top).image (tileLower anchor B) := by
  simp [frontierCorners, h]

theorem frontierCorners_inside (anchor : Site d) (hb : 0 < b) (base : Site d → Prop) :
    ∀ c ∈ frontierCorners anchor B b top base, cellSites c B ⊆ cellSites anchor (B*b^top) := by
  intro c hc
  by_cases ht : physicalTileGood b base top 0
  · rw [frontierCorners_of_good ht] at hc
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
    exact cellSites_tileLower_subset_fullBox anchor hb x
      ((mem_physicalTileFrontier_chain hb base {0} top le_rfl x).mp hx).1
  · simp [frontierCorners,ht] at hc

/-- Only the bad top can cause failure of the joint retained-corner
and jump-local test, for the actual post-cut cell predicate. -/
theorem frontierCorners_jumpLocalTests (V : CutVolume d)
    (ω : Environment d) (mark : Site d → Bool) (anchor : Site d)
    (hB : 6 ≤ B) (hb : 0 < b) (L K M : ℕ) (h : ℝ)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (transverse : Fin d → Fin d) (offAxis : ∀ i, transverse i ≠ i)
    (inside : ∀ c ∈ frontierCorners anchor B b top (momentCellBase V ω mark anchor B L K M h),
      cellSites c B ⊆ V.sites)
    (good : physicalTileGood b (momentCellBase V ω mark anchor B L K M h) top 0) :
    let base := momentCellBase V ω mark anchor B L K M h
    (∀ x ∈ physicalTileFrontier b top base {0} top,
      tileLower anchor B x ∈ frontierCorners anchor B b top base) ∧
    JumpLocalTests V ω mark anchor B (frontierCorners anchor B b top base)
      inside transverse K M := by
  intro base
  have he := frontierCorners_of_good (anchor := anchor) (B := B) good
  refine ⟨fun x hx => he ▸ Finset.mem_image_of_mem _ hx, ?_⟩
  have hc (c : Site d) (hm : c ∈ frontierCorners anchor B b top base) :
      MomentCellGood V ω mark c (inside c hm) L K M h := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (he ▸ hm)
    have ht := physicalTileFrontier_good hb base {0}
      (fun r hr => (Finset.mem_singleton.mp hr).symm ▸ good) top le_rfl x hx
    rw [Nat.sub_self] at ht
    obtain ⟨_, goodCell⟩ := ht
    exact goodCell
  refine ⟨fun c hm line => (hc c hm).slices line (transverse line.axis) (offAxis _), ?_⟩
  intro e q hlen hstart
  exact q.mark_window_le_of_triple anchor hB mark M blank hlen
    (hc _ hstart).trailCap

/-- The geometry of the full sampled box at either value of the cut flag. -/
noncomputable def sampledCellBase (sites : Finset (Site d)) (anchor : Site d)
    (B : ℕ) [NeZero B] (L K M : ℕ) (h : ℝ)
    (post : Bool) (z : MarkedSample sites × CutSample sites) : Site d → Prop :=
  momentCellBase (if post then sampleVolume sites z.2 else ⟨sites, fun _ => false⟩)
    (extendSample sites (fun i => (z.1 i).2)) (sampleMark z.1) anchor B L K M h

theorem sampledCellBase_mono (sites : Finset (Site d)) (anchor : Site d)
    (B : ℕ) [NeZero B] (L K M : ℕ) (h : ℝ)
    (z : MarkedSample sites × CutSample sites) (post : Bool) (x : Site d) :
    sampledCellBase sites anchor B L K M h false z x →
      sampledCellBase sites anchor B L K M h post z x := by
  cases post
  · exact id
  · exact momentCellBase_uncut_to_sample sites z.2 _ _ anchor B L K M h x

noncomputable def uncutCellBase (sites : Finset (Site d)) (anchor : Site d)
    (B : ℕ) [NeZero B] (L K M : ℕ) (h : ℝ) (z : MarkedSample sites) : Site d → Prop :=
  momentCellBase ⟨sites, fun _ => false⟩ (extendSample sites (fun i => (z i).2))
    (sampleMark z) anchor B L K M h

/-- Exact specified-ancestor transfer, on the original marked-and-cut
field, for either the old projection or the post-cut jump decoder. -/
theorem sampledCell_frontier_gap (sites : Finset (Site d)) (p : ℝ) (rate : I)
    (anchor : Site d) (hb : 0 < b) (L K M : ℕ) (h : ℝ) (post : Bool)
    (n : ℕ) (hn : n ≤ top) (x : Site d)
    (hx : (tileParent b)^[top-n] x ∈ ({0} : Finset (Site d)))
    {r : ℝ≥0∞} (hr : r ≤ 1/2)
    (witness : ∀ i ∈ Finset.Icc 0 (top-n), markedBoxLaw sites p
      (highestBadOnChain (b := b) (top := top) (uncutCellBase sites anchor B L K M h) n x i) ≤
        r^(2^(n+i))) :
    markedFiniteLaw sites p rate {z | x ∉ physicalTileFrontier b top
      (sampledCellBase sites anchor B L K M h post z) {0} (top-n)} ≤ 2*r^(2^n) := by
  apply measure_physicalFrontier_gap_of_uncut_witness (markedFiniteLaw sites p rate) hb
    (sampledCellBase sites anchor B L K M h false)
    (sampledCellBase sites anchor B L K M h post) (sampledCellBase_mono sites anchor B L K M h · post)
    {0} n hn x hx hr
  intro i hi
  change markedFiniteLaw sites p rate (Prod.fst ⁻¹' highestBadOnChain
    (b := b) (top := top) (uncutCellBase sites anchor B L K M h) n x i) ≤ _
  rw [markedFiniteLaw_uncut_event]
  exact witness i hi

/-- The bad post-cut top and the failure of its local tests are both
paid by the probability of the same full uncut top. -/
theorem sampledCell_top_and_local_gap (anchor : Site d) (p : ℝ) (rate : I)
    (hB : 6 ≤ B) (hb : 0 < b) (L K M : ℕ) (h : ℝ)
    (transverse : Fin d → Fin d) (offAxis : ∀ i, transverse i ≠ i) :
    let sites := cellSites anchor (B*b^top)
    let base := sampledCellBase sites anchor B L K M h true
    let corners z := frontierCorners anchor B b top (base z)
    let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
    let uncutBad := markedBoxLaw sites p
      {w | ¬physicalTileGood b (uncutCellBase sites anchor B L K M h w) top 0}
    markedFiniteLaw sites p rate {z | ¬∀ t ∈ ({0} : Finset (Site d)),
        physicalTileGood b (base z) top t} ≤ uncutBad ∧
    markedFiniteLaw sites p rate {z | ¬ ((∀ t ∈ physicalTileFrontier b top (base z) {0} top,
        tileLower anchor B t ∈ corners z) ∧
      JumpLocalTests (sampleVolume sites z.2) (extendSample sites (fun i => (z.1 i).2))
        (sampleMark z.1) anchor B (corners z) (inside z) transverse K M)} ≤ uncutBad := by
  intro sites base corners inside uncutBad
  let isBad : Set (MarkedSample sites) :=
    {w | ¬physicalTileGood b (uncutCellBase sites anchor B L K M h w) top 0}
  have hmeas := markedFiniteLaw_uncut_event sites p rate isBad
  have hm (z : MarkedSample sites × CutSample sites) :
      physicalTileGood b (uncutCellBase sites anchor B L K M h z.1) top 0 →
        physicalTileGood b (base z) top 0 :=
    goodAt_mono (L := fun _ => Site d) (fun _ => physicalChildren b)
      (sampledCellBase_mono sites anchor B L K M h z true) top 0
  constructor
  · refine le_trans ?_ hmeas.le
    apply measure_mono
    intro z hz hg
    exact hz (fun t ht => (Finset.mem_singleton.mp ht).symm ▸ hm z hg)
  · refine le_trans ?_ hmeas.le
    apply measure_mono_ae
    filter_upwards [sampleMark_blank_straight_ae sites p rate] with z hblank hz hg
    exact hz (frontierCorners_jumpLocalTests (top := top) (V := sampleVolume sites z.2) _ _ anchor hB hb
      L K M h hblank transverse offAxis (inside z) (hm z hg))

end LorentzMirror.Moments
