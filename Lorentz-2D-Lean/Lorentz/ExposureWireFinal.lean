module

public import Lorentz.ExposureWireScales

@[expose] public section

namespace Lorentz.Exposure

open Classical MeasureTheory ArmCollisionSums
open scoped ENNReal

/-- The active vertices of the physical cut use its own short-return test. -/
noncomputable def sampledCutActive {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (D : ClockTest ι) (exterior : Config) (cut : Finset Vertex) (z : ExposureOutcome ι sites) :
    Finset Vertex :=
  entranceActiveVertices {entranceSampleTest D exterior z with inside := cut} z.2.2 ∅

theorem planeActive_disjoint_spliceInterior {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (D : ClockTest ι) (hinside : D.inside = Set.univ) (exterior : Config) (cut : Finset Vertex)
    (z : ExposureOutcome ι sites) (x : Vertex)
    (h : x ∈ spliceInterior cut (sampledCutActive D exterior cut z)) :
    x ∉ entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅ := by
  intro hx
  have hAct := (mem_entranceActiveVertices _ _ _ _).mp hx
  obtain ⟨i, hi, hactive, hnom⟩ := hAct
  have ha := (activeAnchorMask_eq_true _ _ _).mp hactive
  change SampledActive _ _ _ _ _ _ _ _ _ D.inside i at ha
  rw [hinside] at ha
  have ha' := sampledActive_mono_inside _ _ _ _ _ _ _ _ _ ha hnom (Finset.mem_sdiff.mp h).1
  apply (Finset.mem_sdiff.mp h).2
  exact (mem_entranceActiveVertices _ _ _ _).mpr ⟨i, hi,
    (activeAnchorMask_eq_true _ _ _).mpr ha', hnom⟩

/-- The physical long-wire event is measurable under the joint sample.
For a fixed filling and nomination vector, only the finite active set
can change the trace. -/
theorem measurableSet_sampled_cut_hasLongWire {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (D : ClockTest ι) (exterior : Config) (cut : Finset Vertex) (threshold : ℝ)
    (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    MeasurableSet {z : ExposureOutcome ι sites |
      ∃ (wire : WireEnd cut (sampledCutActive D exterior cut z)) (p t : ℝ),
        0 ≤ p ∧ t ≤ 1 ∧ wire.hasSpan (fill sites exterior z.1) p t threshold} := by
  let F := (sites → Pairing) × (ι → Option Vertex)
  let e : (F × (ι ⊕ ι → ℝ)) ≃ᵐ ExposureOutcome ι sites := MeasurableEquiv.prodAssoc
  let sectionAt (f : F) : Set (ι ⊕ ι → ℝ) :=
    {v | ∃ (wire : WireEnd cut (sampledCutActive D exterior cut (e (f,v)))) (p t : ℝ),
      0 ≤ p ∧ t ≤ 1 ∧ wire.hasSpan (fill sites exterior f.1) p t threshold}
  have hSec (f : F) : MeasurableSet (sectionAt f) := by
    let test : ClockTest ι :=
      { D with field := fill sites exterior f.1, nomination := f.2, inside := cut }
    let Act (v : ι ⊕ ι → ℝ) := entranceActiveVertices test v ∅
    let P (a : Finset Vertex) : Prop := ∃ (w : WireEnd cut a) (p t : ℝ),
      0 ≤ p ∧ t ≤ 1 ∧ w.hasSpan (fill sites exterior f.1) p t threshold
    have he : sectionAt f = ⋃ a : Finset Vertex, {v | Act v = a} ∩ {v | P a} := by
      ext v
      simp only [sectionAt, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      change P (Act v) ↔ ∃ a, Act v = a ∧ P a
      refine ⟨fun h ↦ ⟨Act v, rfl, h⟩, ?_⟩
      rintro ⟨a, ha, h⟩
      rw [ha]
      exact h
    rw [he]
    apply MeasurableSet.iUnion
    intro a
    have hAct : MeasurableSet {v | Act v = a} := by
      have hh : {v | Act v = a} = ⋂ x : Vertex, {v | x ∈ Act v ↔ x ∈ a} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun he x ↦ he ▸ Iff.rfl, fun hx ↦ Finset.ext hx⟩
      rw [hh]
      apply MeasurableSet.iInter
      intro x
      have hm := measurableSet_active_entrance_vertex test hTime hmono hg hα x
      by_cases hx : x ∈ a
      · simpa only [hx, iff_true] using hm
      · simp only [hx, iff_false]
        change MeasurableSet ({v | x ∈ Act v}ᶜ)
        exact hm.compl
    by_cases hp : P a
    · simpa only [hp, Set.ofPred_true, Set.inter_univ] using hAct
    · simp [hp]
  have hm : MeasurableSet (⋃ f : F, {f} ×ˢ sectionAt f) :=
    MeasurableSet.iUnion fun f ↦ (measurableSet_singleton f).prod (hSec f)
  convert e.symm.measurable hm using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
  have hh : (e.symm z).2 ∈ sectionAt (e.symm z).1 ↔
      ∃ (wire : WireEnd cut (sampledCutActive D exterior cut z)) (p t : ℝ),
        0 ≤ p ∧ t ≤ 1 ∧ wire.hasSpan (fill sites exterior z.1) p t threshold := by
    rcases z with ⟨_, _, _⟩
    rfl
  refine ⟨fun hz ↦ ⟨(e.symm z).1, rfl, hh.mpr hz⟩, ?_⟩
  rintro ⟨f, hf, hz⟩
  subst f
  exact hh.mp hz

/-- Every interpolation point on a square-cut wire is at a bounded
distance from the cut center, including on the two crossing bonds. -/
theorem square_wire_span_le {center : Vertex} {r : ℕ} {active : Finset Vertex}
    (wire : WireEnd (square center r) active) (ω : Config) {p t span : ℝ}
    (hp : 0 ≤ p) (ht : t ≤ 1) (hspan : wire.hasSpan ω p t span) :
    span ≤ 4 * ((r + 2 : ℕ) : ℝ) := by
  convert wire_span_le_of_heads_in_square wire ω center (r+1) hp ht hspan ?_ using 1
  intro i hi
  rcases hi.eq_or_lt with he | hl
  · rw [he, ← wire.lastDart_eq_at_stopIndex]
    exact wire.lastDart_head_mem_enlarged_square ω
  · exact square_mono center (Nat.le_succ _) (Finset.mem_sdiff.mp (wire.head_before_stopIndex ω hl)).1

set_option maxHeartbeats 700000 in
/-- A common finite domain contains the windows for every test in a
bounded range of depths and scales. It may extend any given base domain. -/
theorem exists_uniform_wireExposureWindows (baseSites baseGrid : Finset Vertex) (anchor origin : Vertex)
    (R b uMax nMax : ℕ) :
    ∃ sites grid, baseSites ⊆ sites ∧ baseGrid ⊆ grid ∧
      ∀ N u, N ≤ nMax → u ≤ uMax →
        WireExposureWindows sites grid anchor origin R N u b (u+11) := by
  choose sites grid hs hg hw using fun N u ↦
    exists_wireExposureWindows baseSites baseGrid anchor origin R N u b (u+11)
  let indices := (Finset.range (nMax+1)).product (Finset.range (uMax+1))
  let G := baseGrid ∪ indices.biUnion (fun p ↦ grid p.1 p.2)
  let A := indices.biUnion (fun p ↦ sites p.1 p.2)
  let B := G.biUnion (fun i ↦ square (tileCenter anchor b i) (2^(uMax+14)))
  let V := (baseSites ∪ A) ∪ B
  refine ⟨V, G, fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx),
    Finset.subset_union_left, ?_⟩
  intro N u hN hu
  have hidx : (N,u) ∈ indices := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have hG : grid N u ⊆ G := fun i hi ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(N,u), hidx, hi⟩)
  have hA : sites N u ⊆ V := fun x hx ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(N,u), hidx, hx⟩))
  have htile (i : G) (r : ℕ) (hr : r ≤ 2^(uMax+14)) :
      square (tileCenter anchor b i.val) r ⊆ V := fun x hx ↦ Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, i.property, square_mono _ hr hx⟩)
  exact ⟨fun i ↦ htile i _ (Nat.pow_le_pow_right (by decide) (by omega)),
    fun i ↦ htile i _ (Nat.pow_le_pow_right (by decide) (by omega)),
    fun v hv ↦ (hw N u).entrance v hv |>.trans hA,
    fun v hv w hwin ↦ (hw N u).packing v hv w hwin |>.trans hA,
    fun v hv cell hc ↦ (hw N u).cells v hv cell hc |>.trans hA,
    fun v hv cell hc ↦ (hw N u).coreGrid v hv cell hc |>.trans hG⟩

end Lorentz.Exposure

namespace Lorentz.ScaleParameterBudget

open Classical Filter Lorentz.Exposure MeasureTheory ArmCollisionSums
open scoped ENNReal Topology

section

variable (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
local notation "K" => packing q hq n
local notation "M" => moderate q hq n
local notation "b" => selectedMeshIndex q hq n
local notation "d" => mesh q hq n
local notation "S" => startTime q hq n
local notation "T" => endTime q hq n

/-- The plane test used to bound the cut wires at a given exposure time. -/
noncomputable def wireClockTest {grid : Finset Vertex} (anchor : Vertex) (j : ℕ) (s : ℝ) :
    ClockTest grid where
  distance x y := dist (tileCenter anchor (b j) x.val).toPoint (tileCenter anchor (b j) y.val).toPoint
  threshold := proximity q hq n j
  start := S j
  time := s
  alpha := alpha q hq n j
  nomination := fun _ ↦ none
  field := fun _ ↦ Pairing.straight
  inside := Set.univ

theorem measurableSet_wireClockTest_cut_hasLongWire {grid sites : Finset Vertex} (anchor : Vertex)
    (j : ℕ) (s : ℝ) (hs : S j ≤ s) (hm : 0 < M j) (exterior : Config) (cut : Finset Vertex)
    (threshold : ℝ) :
    let D := wireClockTest q hq n (grid := grid) anchor j s
    MeasurableSet {z : ExposureOutcome grid sites |
      ∃ (wire : WireEnd cut (sampledCutActive D exterior cut z)) (p t : ℝ),
        0 ≤ p ∧ t ≤ 1 ∧ wire.hasSpan (fill sites exterior z.1) p t threshold} := by
  dsimp only
  apply measurableSet_sampled_cut_hasLongWire _ _ _ _ hs _ _ (alpha_nonneg q hq n j)
  · intro x y hxy
    exact max_le_max le_rfl (div_le_div_of_nonneg_right
      (lambda_mono q hq n j hxy) hm.le)
  · exact (div_nonneg (by unfold Exposure.scale mesh; positivity) hm.le).trans (le_max_right _ _)

set_option maxHeartbeats 1000000 in
/-- Uniform in time, the full exposure law assigns a quadratic
exponential tail to the long-wire event in the physical cut. The finite
domains are chosen once for the whole time interval. -/
theorem exists_uniform_squareExposureLaw_wire_tail_of_radius_le
    (h : Tendsto (fun j ↦ K j / heightBudget (n j)) atTop atTop)
    (hbest : ∀ j v, v ≤ n j → κ q hq v ≤ K j) :
    ∃ (cap : ℕ → ℕ) (C η Cwire c : ℝ) (hη : 0 ≤ η) (hsmall : (4*C^2)*η ≤ 1/2),
      0 < C ∧ 0 ≤ Cwire ∧ 0 < c ∧
      ∀ᶠ j in atTop, ∃ hcap : (cap (b j) : ℝ) ≤ C * κ q hq (b j),
        ∀ (baseSites baseGrid : Finset Vertex) (anchor origin : Vertex) (radius : ℕ),
          radius ≤ 2^(n j) →
          ∃ sites grid, baseSites ⊆ sites ∧ baseGrid ⊆ grid ∧
            ∀ (exterior : Config) (s : ℝ), S j ≤ s → s ≤ T j →
              let Q (i : grid) := centredNominationSquare (tileCenter anchor (b j) i.val)
                (2^(b j-1)) (by positivity)
              let μ := squareExposureLaw sites exterior Q (fun _ ↦ cap (b j)) q hq (b j) η C
                hη (fun _ ↦ hcap) hsmall
              let D := wireClockTest q hq n (grid := grid) anchor j s
              μ {z | ∃ (wire : WireEnd (square origin radius)
                (sampledCutActive D exterior (square origin radius) z)) (p t : ℝ),
                0 ≤ p ∧ t ≤ 1 ∧ wire.hasSpan (fill sites exterior z.1) p t
                  (blockSide q hq n j s / M j)} ≤
                ENNReal.ofReal (Cwire * Real.exp (-c * (M j)^2)) := by
  obtain ⟨B, hback, _⟩ := ExactTubeParameters.backwardPackingBound_and_regularAt q hq
  have hB : 0 ≤ B := by
    have hp := zero_lt_one.trans_le (one_le_κ q hq 0)
    have hh := hback 0 0 (by decide)
    norm_num at hh
    exact zero_le_one.trans ((le_mul_iff_one_le_left hp).mp hh)
  let Cmatch := max 1 (2 * Real.sqrt (2*B))
  let U := Cmatch^2
  let Cpack := B + 740353
  let β := (Real.sqrt (40 * Cmatch))⁻¹
  let c := Real.log 2 / 32 * β / 2
  have hCmatch : 0 < Cmatch := zero_lt_one.trans_le (le_max_left _ _)
  have hβ : 0 < β := inv_pos.mpr (Real.sqrt_pos_of_pos (by positivity))
  have hc : 0 < c := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    unfold c
    positivity
  obtain ⟨cap, C, η, Kseed, Kcell, δ, τ, Cwire, Nmin, hη, hsmall, hC, hKs, hKc, hδ, hτ,
    hCwire, hTail⟩ := exists_squareExposureLaw_wire_tail q hq U Cpack β (by positivity)
      (by dsimp [Cpack]; positivity) hβ
  refine ⟨cap, C, η, Cwire, c, hη, hsmall, hC, hCwire, hc, ?_⟩
  have hParam := wireScalarBudget_eventually q hq n h hbest hB (show (0 : ℝ) ≤ 12 by norm_num)
    hback (Kseed := Kseed) (Kcell := Kcell) hδ hτ Nmin
  filter_upwards [hParam, time_order_eventually q hq n h, lastIndex_eventually q hq n h,
    (mesh_tendsto q hq n h).eventually_ge_atTop ((2 : ℝ)^10),
    packing_range_eventually q hq n h hbest hB hback,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1/4 by norm_num)).comp
      (moderate_tendsto q hq n (packing_tendsto q hq n h))).eventually_ge_atTop
        ((723 * 1446 + 1024 * B + 1) * Kseed + 1)]
    with j hj hTimes hlast hMesh hRange hSeed
  have hb : 10 ≤ b j := by
    by_contra! hlt
    exact (not_lt_of_ge hMesh) (pow_lt_pow_right₀ (by norm_num) hlt)
  have hseed : Kseed ≤ κ q hq (b j) := by
    have hiLast : selectedIndex q hq n j ≤ n j := hlast.1.le
    have hbLast : b j ≤ n j + 10 := (meshIndex_le _ _).trans (by omega)
    have hh := hSeed.trans (hRange (b j) le_rfl hbLast).1
    by_contra! hlt
    have hp := mul_le_mul_of_nonneg_left hlt.le
      (by positivity : 0 ≤ 723 * 1446 + 1024 * B + 1)
    linarith only [hh, hp]
  obtain ⟨hcap, hT⟩ := hTail (b j) hb hseed
  refine ⟨hcap, ?_⟩
  intro baseSites baseGrid anchor origin radius hradius
  let R := (2 : ℕ)^(n j)
  obtain ⟨sites, grid, hsites, hgrid, hWindows⟩ :=
    exists_uniform_wireExposureWindows baseSites baseGrid anchor origin radius (b j) (n j) R
  refine ⟨sites, grid, hsites, hgrid, ?_⟩
  intro exterior s hs ht Q μ D
  let θ := blockSide q hq n j s / M j
  let cut := square origin radius
  by_cases hθ : θ ≤ 12 * (R : ℝ)
  · obtain ⟨a, han, N, hW⟩ := hj s hs ht (by simpa only [finalSide, R, Nat.cast_pow,
      Nat.cast_ofNat] using hθ)
    let u := a-6
    have hu : u+6 = a := by dsimp [u]; have := hW.index_sep; omega
    have hN : N ≤ R := by
      have hpow : N ≤ N * (2 : ℕ)^a := Nat.le_mul_of_pos_right _ (by positivity)
      have hpow' : (N : ℝ) ≤ ((N * (2 : ℕ)^a : ℕ) : ℝ) := by exact_mod_cast hpow
      have hr : 0 ≤ (R : ℝ) := by positivity
      have hh := hW.span.trans hθ
      have hn : (N : ℝ) ≤ R := by linarith only [hpow', hh, hr]
      exact_mod_cast hn
    have hwin := hWindows N u hN (by dsimp [u]; omega)
    have hlarge : u+11 = a+5 := by omega
    have hgaps : 9 * (2 : ℕ)^a ≤ 2^(a+5) := by rw [pow_add]; omega
    have hls : b j + 10 ≤ a + 5 := by have := hW.index_sep; omega
    have hprox : D.threshold D.time ≤ ((2^a : ℕ) : ℝ) := by
      push_cast
      exact hW.proximity_le
    have hshort : D.alpha * D.threshold D.time ≤ ((2^(a+5) : ℕ) : ℝ) := by
      push_cast
      exact hW.short_le
    have hcover : (((2 * ((radius + 1) / (N * 2^a / 8 + 1) + 1) + 1)^2 : ℕ) : ℝ) ≤
        Real.exp ((Real.log 2 / 32) * β * (M j)^2 / 4) := by
      refine le_trans ?_ hW.cover_size
      apply Nat.cast_le.mpr
      gcongr
    have hres := hT sites grid exterior anchor origin radius N u (u+11) D (M j) θ
    simp only [hu, hlarge] at hres
    exact hres (by have := hW.index_sep; omega) hW.scale_sep hls hgaps hW.cellPacking
      hW.cellPacking_upper hW.coverDepth hW.coverDepth_lower (by simpa only [hu, hlarge] using hwin)
      hW.span hW.moderate_pos hW.start_nonneg hW.time_order hW.alpha_bounds (fun _ _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ _ _ _ ↦ Set.subset_univ _) hprox hW.anchor_margin hshort
      hW.intensity_lower hW.intensity_upper hW.reciprocal hW.crowding hcover
      (sampledCutActive D exterior cut)
      (fun z x hx ↦ planeActive_disjoint_spliceInterior D rfl exterior cut z x hx)
  · have hEmpty : {z | ∃ (wire : WireEnd cut (sampledCutActive D exterior cut z)) (p t : ℝ),
        0 ≤ p ∧ t ≤ 1 ∧ wire.hasSpan (fill sites exterior z.1) p t θ} =
        (∅ : Set (ExposureOutcome grid sites)) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨wire,p,t,hp,ht,hw⟩
      have hh := square_wire_span_le wire _ hp ht hw
      push_cast at hh
      have hR : (1 : ℝ) ≤ R := by
        have hRnat : 1 ≤ R := Nat.succ_le_iff.mpr (by dsimp [R]; positivity)
        exact_mod_cast hRnat
      have hradius' : (radius : ℝ) ≤ R := by exact_mod_cast hradius
      exact hθ (by linarith only [hh, hR, hradius'])
    change μ _ ≤ _
    rw [hEmpty, measure_empty]
    exact bot_le

/-- The nominal dyadic radius is a particular case of the uniform
physical wire tail for smaller cuts. -/
theorem exists_uniform_squareExposureLaw_wire_tail
    (h : Tendsto (fun j ↦ K j / heightBudget (n j)) atTop atTop)
    (hbest : ∀ j v, v ≤ n j → κ q hq v ≤ K j) :
    ∃ (cap : ℕ → ℕ) (C η Cwire c : ℝ) (hη : 0 ≤ η) (hsmall : (4*C^2)*η ≤ 1/2),
      0 < C ∧ 0 ≤ Cwire ∧ 0 < c ∧
      ∀ᶠ j in atTop, ∃ hcap : (cap (b j) : ℝ) ≤ C * κ q hq (b j),
        ∀ (baseSites baseGrid : Finset Vertex) (anchor origin : Vertex),
          ∃ sites grid, baseSites ⊆ sites ∧ baseGrid ⊆ grid ∧
            ∀ (exterior : Config) (s : ℝ), S j ≤ s → s ≤ T j →
              let Q (i : grid) := centredNominationSquare (tileCenter anchor (b j) i.val)
                (2^(b j-1)) (by positivity)
              let μ := squareExposureLaw sites exterior Q (fun _ ↦ cap (b j)) q hq (b j) η C
                hη (fun _ ↦ hcap) hsmall
              let D := wireClockTest q hq n (grid := grid) anchor j s
              μ {z | ∃ (wire : WireEnd (square origin (2^(n j)))
                (sampledCutActive D exterior (square origin (2^(n j))) z)) (p t : ℝ),
                0 ≤ p ∧ t ≤ 1 ∧ wire.hasSpan (fill sites exterior z.1) p t
                  (blockSide q hq n j s / M j)} ≤
                ENNReal.ofReal (Cwire * Real.exp (-c * (M j)^2)) := by
  obtain ⟨cap,C,η,Cwire,c,hη,hsmall,hC,hwire,hc,hTail⟩ :=
    exists_uniform_squareExposureLaw_wire_tail_of_radius_le q hq n h hbest
  refine ⟨cap,C,η,Cwire,c,hη,hsmall,hC,hwire,hc,?_⟩
  filter_upwards [hTail] with j hj
  obtain ⟨hcap,hj⟩ := hj
  exact ⟨hcap, fun baseSites baseGrid anchor origin ↦
    hj baseSites baseGrid anchor origin (2^(n j)) le_rfl⟩

end
end Lorentz.ScaleParameterBudget
