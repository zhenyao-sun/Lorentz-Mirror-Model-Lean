import LorentzMirror.Moments.FrozenFixedDartReport

namespace LorentzMirror.Moments.CutVolume

open RouteSection LorentzMirror.Retention
open scoped Classical

variable {d B b : ℕ} {V : CutVolume d} {ω : Environment d}

/-- The route of an actual compressed jump has a large site diameter
and includes the prescribed elementary crossing. -/
def LongJumpThrough (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
    (a : V.Dart) (diameter : ℝ) : Prop :=
  ∃ (e : V.Jump ω core) (i : Fin ((V.alternating ω core).length e)),
    V.route ω core e i = a ∧
    ∃ (j k : Fin ((V.alternating ω core).length e)) (axis : Fin d),
      diameter ≤ (V.dartSite (V.route ω core e k) axis : ℝ) - (V.dartSite (V.route ω core e j) axis : ℝ)

/-- A crossing in a finite box cannot reach its side length
in site-coordinate diameter. -/
theorem LongJumpThrough.lt_box {core : Finset (Site d)} {a : V.Dart} {diameter : ℝ}
    (h : V.LongJumpThrough ω core a diameter) {side : ℕ} (corner : Site d)
    (box : ∀ x ∈ V.sites, ∀ i, corner i ≤ x i ∧ x i < corner i + (side : ℤ)) :
    diameter < side := by
  obtain ⟨e, _, _, j, k, i, hd⟩ := h
  have hsite (x : V.Dart) : V.dartSite x ∈ V.sites := by
    cases x with
    | inl x => exact x.1.property
    | inr x => exact x.val.1.property
  have h₁ := (box _ (hsite (V.route ω core e j)) i).1
  have h₂ := (box _ (hsite (V.route ω core e k)) i).2
  exact hd.trans_lt (by exact_mod_cast (show
    V.dartSite (V.route ω core e k) i - V.dartSite (V.route ω core e j) i < (side : ℤ) by omega))

/-- The two local tests needed by the frozen report decoder. The mark
cap is tested only on the initial window of a section starting in
a retained cell. -/
structure JumpLocalTests (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
    (anchor : Site d) (B : ℕ) [NeZero B] (corners : Finset (Site d))
    (inside : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (transverse : Fin d → Fin d) (K M : ℕ) : Prop where
  slice : ∀ c (hc : c ∈ corners) (L : CellLine d B),
    (Finset.univ.filter fun k : Fin B =>
      CellLine.atOffset (transverse L.axis) (Function.update L.base L.axis k) ∉
        V.actualCompleteLines c (inside c hc) ω).card ≤ K
  marks : ∀ (e : V.Jump ω (V.retainedCore ω mark corners inside))
    (q : V.RouteSection ω _ e), 1 + B / 3 ≤ q.length →
    tileLower anchor B (latticeCellIndex anchor B (q.site 0)) ∈ corners →
    (Finset.univ.filter fun j : Fin (B / 3) => mark (q.site (1 + (j.val + 1))) = true).card ≤ M

/-- For a given dart, existence of any correctly sized blank report
is a concrete event in the finite marked and cut sample. -/
def HasFrozenReport (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
    (anchor : Site d) (hB : 6 ≤ B) (hb : 16 * (3 ^ d + 2) ≤ b)
    (n N : ℕ) (a : V.Dart) : Prop :=
  ∃ report,
    let candidate := frozenFixedDartCandidates (ω := ω) anchor hB hb n a report
    N * 2^n ≤ candidate.card ∧ ∀ x ∈ candidate, mark x = false

/-- On the precise retained neighborhood and local cell tests, a
large jump furnishes a blank report through one of the two outward
darts of its physical crossing. -/
theorem longJumpThrough_hasFrozenReport [NeZero B]
    (anchor : Site d) (hB : 6 ≤ B) (hb : 16 * (3 ^ d + 2) ≤ b)
    (top : ℕ) (u : ℝ) (hu : 4 ≤ u) (boxCorner : Site d)
    (box : ∀ x ∈ V.sites, ∀ k, boxCorner k ≤ x k ∧ x k < boxCorner k + ((B * b ^ top : ℕ) : ℤ))
    (base : Site d → Prop) (roots : Finset (Site d))
    (hroot : ∀ t ∈ roots, physicalTileGood b base top t)
    (mark : Site d → Bool) (corners : Finset (Site d))
    (inside : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (hbottom : ∀ t ∈ physicalTileFrontier b top base roots top,
      tileLower anchor B t ∈ corners)
    (transverse : Fin d → Fin d) (K M N : ℕ)
    (localTests : JumpLocalTests V ω mark anchor B corners inside transverse K M)
    (hblank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hd : 0 < d) (hbudget : 2 * d * N + (2 * (M + 1)) * K ≤ B / 3 + 1)
    (a : V.Dart)
    (nearby : ∀ dart ∈ ({a, V.cross a} : Finset V.Dart),
      V.fixedDartNearbyTiles anchor (V.dartSite dart) ((B : ℤ) * (b : ℤ)^(jumpScale B b top u)) ⊆
        physicalTileFrontier b top base roots (top - jumpScale B b top u))
    (long : V.LongJumpThrough ω (V.retainedCore ω mark corners inside) a (u * B)) :
    let n := jumpScale B b top u
    (u / (2 * b)) ^ (Real.log 2 / Real.log b) ≤ (2 : ℝ)^n ∧
      (V.HasFrozenReport ω mark anchor hB hb n N a ∨
        V.HasFrozenReport ω mark anchor hB hb n N (V.cross a)) := by
  intro n
  let core := V.retainedCore ω mark corners inside
  obtain ⟨e, i, hi, j, k, axis, hdiam⟩ := long
  have hb' : 1 < b := by
    have hp : 0 < 3 ^ d := by positivity
    omega
  obtain ⟨hnt, hpower, hbranch⟩ := fixedCrossing_scale e i B b top i.isLt hB hb' u hu boxCorner box
    ⟨j.val, j.isLt, k.val, k.isLt, axis, hdiam⟩
  refine ⟨hpower, ?_⟩
  let A := V.alternating ω core
  have hreport {f : V.Jump ω core} (p : V.RouteSection ω core f) (a' : V.Dart)
      (haa : (A.step^[p.start] f.val).val = a') (han : a' ∈ ({a,V.cross a} : Finset V.Dart))
      (hit : p.ReachesDiameter (jumpTrimDiameter B b n) p.length) :
      V.HasFrozenReport ω mark anchor hB hb n N a' := by
    let dart := A.step^[p.start] f.val
    have hscale := jumpTrimDiameter_scale B b d hB hb n
    have hret : (p.firstDiameterSection _ hit).visitedTiles anchor ((B : ℤ) * (b : ℤ)^n) ⊆
        physicalTileFrontier b top base roots (top - n) := (p.fixedDart_firstHit_nearby (a := dart) rfl anchor hscale.1 hscale.2.1 hit).trans
      (show V.fixedDartNearbyTiles anchor (V.dartSite dart.val) _ ⊆ _ from by
        change V.fixedDartNearbyTiles anchor (V.dartSite (A.step^[p.start] f.val).val) _ ⊆ _
        rw [haa]
        exact nearby a' han)
    have hsuccess := frozenFixedDartCandidates_success_retained anchor hB hb n top hnt.le base roots hroot
      mark corners inside hbottom p dart rfl hit hret transverse K M N localTests.slice hblank hd hbudget
      (fun q _ hlen hstart => localTests.marks f q hlen hstart)
    change V.HasFrozenReport ω mark anchor hB hb n N dart.val at hsuccess
    rwa [show dart.val = a' from haa] at hsuccess
  rcases hbranch with ⟨p, hstart, hhit⟩ | ⟨p, hstart, hhit⟩
  · exact Or.inl (hreport p a (by rw [hstart]; exact hi) (by simp) hhit)
  · apply Or.inr (hreport p (V.cross a) ?_ (by simp) hhit)
    rw [hstart, reverse_at_crossing e i i.isLt]
    exact congrArg V.cross hi

end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Moments

open CutVolume CutVolume.RouteSection LorentzMirror.Retention MeasureTheory
open scoped Classical ENNReal unitInterval

variable {d B b : ℕ}

/-- Extend the finite marked samples by blanks outside the box. -/
noncomputable def sampleMark {sites : Finset (Site d)} (z : MarkedSample sites) (x : Site d) : Bool :=
  if hx : x ∈ sites then (z ⟨x,hx⟩).1 else false

theorem sampleMark_blank_straight_ae (sites : Finset (Site d)) (p : ℝ) (rate : I) :
    ∀ᵐ z ∂markedFiniteLaw sites p rate, ∀ x, sampleMark z.1 x = false →
      extendSample sites (fun i => (z.1 i).2) x = Matching.straight d := by
  rw [markedFiniteLaw]
  apply (Measure.ae_prod_iff_ae_ae (Set.toFinite _ |>.measurableSet)).mpr
  filter_upwards [markedBoxLaw_ae_blank_straight sites p] with z hz
  exact Filter.Eventually.of_forall fun _ x hx => by
    by_cases hs : x ∈ sites
    · simp only [sampleMark, dite_eq_left hs] at hx
      simpa only [extendSample, dite_eq_left hs] using hz ⟨x,hs⟩ hx
    · simp only [extendSample, dite_eq_right hs]

/-- The complement of the exact good events used to decode a jump.
The two enlarged-tile lists depend on the cut crossing and the scale.
They can each be bounded by the maximum pointwise nonretention
probability on at most `3^d` tiles. -/
def jumpTailGood (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
    (anchor : Site d) (B b top n : ℕ) [NeZero B] (base : Site d → Prop) (roots : Finset (Site d))
    (corners : Finset (Site d)) (inside : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (transverse : Fin d → Fin d) (K M : ℕ) (a : V.Dart) : Prop :=
  (∀ t ∈ roots, physicalTileGood b base top t) ∧
  (∀ t ∈ physicalTileFrontier b top base roots top, tileLower anchor B t ∈ corners) ∧
  JumpLocalTests V ω mark anchor B corners inside transverse K M ∧
  ∀ dart ∈ ({a, V.cross a} : Finset V.Dart),
    V.fixedDartNearbyTiles anchor (V.dartSite dart) ((B : ℤ) * (b : ℤ)^n) ⊆
      physicalTileFrontier b top base roots (top - n)

/-- Under the actual finite marked and cut law, a large jump at a
fixed crossing costs the exact bad-event probability plus two
exponential report errors. -/
theorem markedFiniteLaw_longJumpThrough_le [NeZero B]
    (sites : Finset (Site d)) (p : ℝ) (hp : 0 < density p) (rate : I)
    (anchor boxCorner : Site d) (hB : 6 ≤ B) (hb : 16 * (3 ^ d + 2) ≤ b)
    (top : ℕ) (u : ℝ) (hu : 4 ≤ u) (hd : 0 < d)
    (box : ∀ x ∈ sites, ∀ k, boxCorner k ≤ x k ∧ x k < boxCorner k + ((B * b ^ top : ℕ) : ℤ))
    (base : MarkedSample sites × CutSample sites → Site d → Prop) (roots : Finset (Site d))
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → cellSites c B ⊆ sites)
    (transverse : Fin d → Fin d) (K M N : ℕ)
    (hbudget : 2 * d * N + (2 * (M + 1)) * K ≤ B / 3 + 1)
    (c : ℝ) (hc : 0 ≤ c)
    (hcost : c + Real.log ((((3 * b) ^ d + 1) ^ (3 ^ d) : ℕ) : ℝ) ≤
      (flagLowerMass d p).toReal * N)
    (a : ∀ cuts : CutSample sites, (sampleVolume sites cuts).Dart) :
    let n := jumpScale B b top u
    let vol := fun z : MarkedSample sites × CutSample sites => sampleVolume sites z.2
    let env := fun z : MarkedSample sites × CutSample sites => extendSample sites (fun i => (z.1 i).2)
    let good := fun z => jumpTailGood (vol z) (env z) (sampleMark z.1) anchor B b top n
      (base z) roots (corners z) (inside z) transverse K M (a z.2)
    markedFiniteLaw sites p rate {z | (vol z).LongJumpThrough (env z)
      ((vol z).retainedCore (env z) (sampleMark z.1) (corners z) (inside z)) (a z.2) (u * B)} ≤
      markedFiniteLaw sites p rate {z | ¬ good z} +
        2 * ENNReal.ofReal (Real.exp (-c * (u / (2 * b)) ^ (Real.log 2 / Real.log b))) := by
  intro n vol env good
  let μ := markedFiniteLaw sites p rate
  let cross := fun cuts => (sampleVolume sites cuts).cross (a cuts)
  let report (dart : ∀ cuts : CutSample sites, (sampleVolume sites cuts).Dart) :=
    {z : MarkedSample sites × CutSample sites |
      (vol z).HasFrozenReport (env z) (sampleMark z.1) anchor hB hb n N (dart z.2)}
  have hprob (dart : ∀ cuts : CutSample sites, (sampleVolume sites cuts).Dart) :
      μ (report dart) ≤ ENNReal.ofReal (Real.exp (-c * (2 ^ n : ℕ))) := by
    apply le_trans (measure_mono ?_) (frozenFixedDart_report_probability sites p hp rate anchor hB hb n N c hcost dart)
    intro z hz
    obtain ⟨r, hr, hf⟩ := hz
    exact ⟨r, hr, fun x hx => by simpa only [sampleMark, dite_eq_left x.property] using hf x hx⟩
  let event := {z | (vol z).LongJumpThrough (env z)
      ((vol z).retainedCore (env z) (sampleMark z.1) (corners z) (inside z)) (a z.2) (u * B)}
  have hsub : ∀ᵐ z ∂μ, z ∈ event → z ∈ {z | ¬ good z} ∪ (report a ∪ report cross) := by
    filter_upwards [sampleMark_blank_straight_ae sites p rate] with z hblank hlong
    by_cases hg : good z
    · obtain ⟨hroot,hbottom,hlocal,hnear⟩ := hg
      have hh := longJumpThrough_hasFrozenReport anchor hB hb top u hu boxCorner box
        (base z) roots hroot (sampleMark z.1) (corners z) (inside z) hbottom
        transverse K M N hlocal hblank hd hbudget (a z.2) hnear hlong
      exact Or.inr hh.2
    · exact Or.inl hg
  have hscale : μ event ≤ μ {z | ¬ good z} +
      2 * ENNReal.ofReal (Real.exp (-c * (2 ^ n : ℕ))) := calc
    μ event ≤ μ ({z | ¬ good z} ∪ (report a ∪ report cross)) := measure_mono_ae hsub
    _ ≤ μ {z | ¬ good z} + (μ (report a) + μ (report cross)) :=
      (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ _ := by rw [two_mul]; exact add_le_add le_rfl (add_le_add (hprob a) (hprob cross))
  by_cases hempty : event = ∅
  · change μ event ≤ _
    rw [hempty, measure_empty]
    positivity
  · obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨e, i, _, j, k, axis, hdiam⟩ := hz
    have hb' : 1 < b := by
      have hpos : 0 < 3 ^ d := by positivity
      omega
    have hs := (fixedCrossing_scale e i B b top i.isLt hB hb' u hu boxCorner box
      ⟨j.val, j.isLt, k.val, k.isLt, axis, hdiam⟩).2.1
    refine hscale.trans (add_le_add le_rfl (mul_le_mul_right (ENNReal.ofReal_mono (Real.exp_le_exp.mpr ?_)) _))
    have hs' : (u / (2 * b)) ^ (Real.log 2 / Real.log b) ≤ ((2 ^ n : ℕ) : ℝ) := by
      push_cast
      exact hs
    exact mul_le_mul_of_nonpos_left hs' (neg_nonpos.mpr hc)

end LorentzMirror.Moments
