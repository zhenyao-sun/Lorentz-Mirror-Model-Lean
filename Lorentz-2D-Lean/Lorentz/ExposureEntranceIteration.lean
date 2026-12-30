module

public import Lorentz.ExposureFiniteMoment
public import Lorentz.ExposureEntranceRates
public import Lorentz.ExposureGoodCellLocal

@[expose] public section

namespace Lorentz.Exposure

open MeasureTheory
open scoped ENNReal

/-- The real form of the mean entrance count in the measured recurrence. -/
noncomputable def sampleEntranceMean {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (μ : Measure (ExposureOutcome ι sites)) (D : ClockTest ι) (exterior : Config)
    (origin : Vertex) (R depth : ℕ) : ℝ :=
  ∫ z, (depthEntranceCount origin R depth (fill sites exterior z.1)
    (entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅) : ℝ) ∂μ

theorem sampleEntranceMean_nonneg {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (μ : Measure (ExposureOutcome ι sites)) (D : ClockTest ι) (exterior : Config)
    (origin : Vertex) (R depth : ℕ) : 0 ≤ sampleEntranceMean μ D exterior origin R depth :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

theorem lintegral_sampleDepthEntranceCount {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (μ : Measure (ExposureOutcome ι sites)) [IsFiniteMeasure μ] (D : ClockTest ι) (exterior : Config)
    (origin : Vertex) (R depth : ℕ) (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    (∫⁻ z, (depthEntranceCount origin R depth (fill sites exterior z.1)
      (entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅) : ℝ≥0∞) ∂μ) =
      ENNReal.ofReal (sampleEntranceMean μ D exterior origin R depth) := by
  have hI := (memLp_sampleDepthEntranceCount μ D exterior origin R depth hTime hmono hg hα).integrable
    (by norm_num)
  simpa only [sampleEntranceMean, ENNReal.ofReal_natCast] using
    (ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).symm

theorem sampleEntranceMean_antitone {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (μ : Measure (ExposureOutcome ι sites)) [IsFiniteMeasure μ] (D : ClockTest ι) (exterior : Config)
    (origin : Vertex) (R : ℕ) (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    Antitone (sampleEntranceMean μ D exterior origin R) := by
  intro low high hle
  have hi (depth : ℕ) :=
    (memLp_sampleDepthEntranceCount μ D exterior origin R depth hTime hmono hg hα).integrable
      (by norm_num)
  exact integral_mono (hi high) (hi low) fun z ↦ by
    exact Nat.cast_le.mpr (depthEntranceCount_antitone origin R (fill sites exterior z.1)
      (entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅) hle)

private theorem entrance_step_divide {a : ℕ} (ha : 0 < a) (b : ℝ≥0∞) (hb : b ≠ ∞)
    {shallow deep e : ℝ} (hs : 0 ≤ shallow)
    (hd : 0 ≤ deep) (he : 0 ≤ e)
    (h : (a : ℝ≥0∞) * ENNReal.ofReal deep ≤
      b * ENNReal.ofReal shallow + (a : ℝ≥0∞) * ENNReal.ofReal e) :
    deep ≤ b.toReal / (a : ℝ) * shallow + e := by
  have ht := ENNReal.toReal_mono (by finiteness : b * ENNReal.ofReal shallow + (a : ℝ≥0∞) * ENNReal.ofReal e ≠ ∞) h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at ht
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hs,
    ENNReal.toReal_ofReal hd, ENNReal.toReal_ofReal he] at ht
  have hap : 0 < (a : ℝ) := by exact_mod_cast ha
  apply (mul_le_mul_iff_right₀ hap).mp
  calc
    _ ≤ b.toReal * shallow + (a : ℝ) * e := ht
    _ = _ := by field_simp [hap.ne']

private theorem entranceMoment_cover_card (origin : Vertex) (N u : ℕ) :
    (wireCoverCenters origin (N * 2^u) (8 * (2^u - 1))).card ≤ (2 * N + 5)^2 := by
  let step := (2 : ℕ)^u
  have hs : 0 < step := by dsimp [step]; positivity
  have hr : 8 * (step - 1) / 8 + 1 = step := by omega
  have hdiv : (N * step + 1) / step ≤ N + 1 := by
    exact Nat.le_of_lt_succ (by
      apply (Nat.div_lt_iff_lt_mul hs).2
      change N * step + 1 < (N + 2) * step
      rw [Nat.add_mul]
      omega)
  refine (card_wireCoverCenters_le origin _ _).trans ?_
  change (2 * ((N * step + 1) / (8 * (step - 1) / 8 + 1) + 1) + 1)^2 ≤ _
  rw [hr]
  exact Nat.pow_le_pow_left (by omega) _

/-- The entrance mean at half depth on the actual evolving exposure, with
the one-cell geometric probability and finite-window margins explicit. -/
theorem exists_finiteExposureLaw_halfDepth_bound (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (origin : Vertex) (N u cap anchors routes : ℕ)
      (_ : 5298^2 ≤ N) (_ : 50 ≤ 8 * 2^u) (D : ClockTest ι)
      (sites : Finset Vertex) (exterior : Config) (Q : ι → NominationSquare) (capNom : ι → ℕ)
      (b : ℕ) (η C d : ℝ),
      1 ≤ d → D.start ≤ D.time → 0 ≤ D.threshold D.time → D.threshold D.time ≤ 2^u →
      (0 ≤ D.alpha ∧ D.alpha ≤ 1/4) → Monotone D.threshold →
      (∀ i j, D.distance i j = dist (Q i).center (Q j).center) →
      (∀ i, (Q i).size / 2 ≤ 2*d + 2) → (∀ i, (Q i).size / 2 ≤ min d (2^u)) →
      (∀ i j, i ≠ j → 20*d ≤ dist (Q i).center (Q j).center) →
      3*d + 2 + D.alpha * D.threshold D.time < (((8 * 2^u : ℕ) : ℝ) + 1/2) / 2 →
      0 ≤ η → (∀ i, (capNom i : ℝ) ≤ C * κ q hq b) →
      ((4*C^2)*η ≤ 1/2) →
      let step := 2^u
      let R := N * step
      let w := Nat.sqrt N + 1
      let tiles (i : ι) := (Q i).nominationTile (capNom i)
      let c := nominationConstant q hq b η
      ∀ (hcap : ∀ (x : sites → Pairing) i,
          (∑ y ∈ (tiles i).sites, (tiles i).siteMass q c (fill sites exterior x) y) ≤ 1),
      let μ := finiteExposureLaw sites exterior tiles q hq c hcap
      let A := w * anchors * routes / 6
      let B : ℝ≥0∞ := 124848 * (2 * ((cap : ℝ≥0∞) + 4))^2 * finiteEnergy q^2
      0 < A → B.toReal / (A : ℝ) ≤ 1/2 → square origin R ⊆ sites →
      (∀ i, (Q i).rectangle.vertices ⊆ sites) →
      (∀ j ∈ wireCoverCenters origin R (8 * (step - 1)), square j (8 * step + 1) ⊆ sites) →
      (∀ cell ∈ entranceBandCellDomain R step, square (entranceCellCenter origin step cell) (10 * step) ⊆ sites) →
      (∀ cell ∈ entranceBandCellDomain R step,
        μ (entranceSampleBadCell D exterior origin step cap anchors routes cell) ≤ ((324 : ℝ≥0∞)⁻¹)^882) →
      sampleEntranceMean μ D exterior origin R ((N / 2) * step) ≤
        K * (N : ℝ)^3 * κ q hq u * (1/2 : ℝ)^(w / 16) := by
  obtain ⟨M, hM, hMoment⟩ := exists_finiteExposureLaw_depthEntranceCount_second_moment q hq
  let Cbad : ℝ := Real.sqrt (2 * 162^882)
  let K := 49 * Real.sqrt M * (1 + 10 * Cbad)
  have hCbad : 0 ≤ Cbad := Real.sqrt_nonneg _
  refine ⟨K, by positivity, ?_⟩
  intro ι _ _ origin N u cap anchors routes hN hu D sites exterior Q capNom b η C d
    hd hTime hg hgsmall hα hmono hdist hsize hnomSize hspace hmargin hη hscale hsmall
  dsimp only
  intro hcap hA hcontract hsite htiles hcover hcell hfail
  let step := (2 : ℕ)^u
  let R := N * step
  let w := Nat.sqrt N + 1
  let m := w / 6
  let tiles (i : ι) := (Q i).nominationTile (capNom i)
  let c := nominationConstant q hq b η
  let μ := finiteExposureLaw sites exterior tiles q hq c hcap
  let A := w * anchors * routes / 6
  let B : ℝ≥0∞ := 124848 * (2 * ((cap : ℝ≥0∞) + 4))^2 * finiteEnergy q^2
  let bad := entranceSampleBadCell (sites := sites) D exterior origin step cap anchors routes
  let exception := ⋃ n : ℕ, badConnectedCellEvent bad (entranceBandCellDomain R step) (882 + m + n)
  let active (z : ExposureOutcome ι sites) : Set Vertex :=
    entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅
  let mean (l : ℕ) := sampleEntranceMean μ D exterior origin R (l * step)
  let Qbound := Real.sqrt M * (2 * (N : ℝ) + 5)^2 * κ q hq u
  let decay := (1/2 : ℝ)^(w / 16)
  let err := Qbound * ((2 * (N : ℝ) + 3) * Cbad * decay)
  have hw := (entrance_band_parameters N hN).1
  have hstep : 0 < step := by dsimp [step]; positivity
  have hstep' : 4 ≤ step := by change 50 ≤ 8 * step at hu; omega
  have hκ := (one_le_κ q hq u).trans' (by norm_num : (0 : ℝ) ≤ 1)
  have hB : B ≠ ∞ := by
    have hFE : finiteEnergy q ≠ ∞ := by simpa [finiteEnergy] using And.intro hq.2 hq.1
    dsimp [B]
    finiteness
  have hμex : MeasurableSet exception := MeasurableSet.iUnion fun n ↦
    measurableSet_badConnectedCellEvent bad
      (fun v ↦ measurableSet_entranceSampleBadCell D exterior origin step cap anchors routes v hTime hmono hg hα.1)
      _ _
  have hp := finiteExposureLaw_entranceSampleBadCell_tail sites exterior Q capNom q hq c hcap
    D origin step cap anchors routes m (entranceBandCellDomain R step) hstep hcell htiles (funext fun i ↦
      funext (hdist i)) (fun i ↦ by simpa [step] using (hnomSize i).trans (min_le_right _ _))
    hTime hmono hg (by simpa [step] using hgsmall) hα.1
    (hα.2.trans (by norm_num)) hfail
  have hpReal : μ.real exception ≤ ((entranceBandCellDomain R step).card : ℝ) *
      162^882 * (1/2 : ℝ)^m * 2 := by
    rw [measureReal_def]
    have hh := ENNReal.toReal_mono (by finiteness) hp
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat, one_div] using hh
  have hpRoot : Real.sqrt (μ.real exception) ≤ (2 * (N : ℝ) + 3) * Cbad * decay :=
    entrance_exception_sqrt_le N step hstep hN _ hpReal
  have hmean₀ (l : ℕ) : 0 ≤ mean l := sampleEntranceMean_nonneg μ D exterior origin R (l * step)
  have hmeanAnti : Antitone mean :=
    (sampleEntranceMean_antitone μ D exterior origin R hTime hmono hg hα.1).comp_monotone
      (fun _ _ h ↦ Nat.mul_le_mul_right step h)
  have hroot (l : ℕ) (hl : 4 ≤ l) (hlN : l ≤ N) :
      Real.sqrt (∫ z, (depthEntranceCount origin R (l * step)
        (fill sites exterior z.1) (active z) : ℝ)^2 ∂μ) ≤ Qbound := by
    have hh := hMoment sites exterior tiles c hcap active origin (Nat.mul_le_mul_right step hlN)
      u (Nat.mul_le_mul_right step hl) hcover
    have hc : ((wireCoverCenters origin R (8 * (step - 1))).card : ℝ) ≤ (2 * (N : ℝ) + 5)^2 := by
      exact_mod_cast entranceMoment_cover_card origin N u
    have hs := Real.sqrt_le_sqrt hh
    rw [mul_assoc, Real.sqrt_mul hM, ← mul_pow, Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hκ)] at hs
    refine hs.trans ?_
    simpa only [Qbound, mul_assoc] using
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hκ) (Real.sqrt_nonneg M)
  have hstart : mean 10 ≤ Qbound := by
    have hh := sampleDepthEntranceCount_exception_le μ D exterior origin R (10 * step) hTime hmono hg hα.1
      Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ, probReal_univ, Real.sqrt_one] at hh
    dsimp only at hh
    rw [mul_one] at hh
    simp only [ENNReal.ofReal_natCast] at hh
    rw [lintegral_sampleDepthEntranceCount μ D exterior origin R (10 * step) hTime hmono hg hα.1] at hh
    exact ((ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hh).trans (hroot 10 (by norm_num) (by omega))
  have hiter (l : ℕ) (hl : 10 ≤ l) (hlw : l + w ≤ N / 2) :
      mean (l + w) ≤ (1/2 : ℝ) * mean l + err := by
    have hdepth : (l + w) * step ≤ R := Nat.mul_le_mul_right step (by omega)
    have h := finiteExposureLaw_depthEntrance_step origin R step l w cap anchors routes m hstep' hu hw
      hdepth D sites hsite exterior q hq Q capNom b η C d hd hTime hg hα hmono hdist hsize
      (fun i ↦ (hnomSize i).trans (min_le_left _ _)) hspace hmargin hη hscale hsmall
    change (A : ℝ≥0∞) * (∫⁻ z, (depthEntranceCount origin R ((l + w) * step) (fill sites exterior z.1)
        (active z) : ℝ≥0∞) ∂μ) ≤
      B * (∫⁻ z, (depthEntranceCount origin R (l * step) (fill sites exterior z.1) (active z) : ℝ≥0∞) ∂μ) +
      (A : ℝ≥0∞) * (∫⁻ z in exception, (depthEntranceCount origin R ((l + w) * step)
        (fill sites exterior z.1) (active z) : ℝ≥0∞) ∂μ) at h
    have hex := sampleDepthEntranceCount_exception_le μ D exterior origin R ((l + w) * step)
      hTime hmono hg hα.1 exception hμex
    have he : (∫⁻ z in exception, (depthEntranceCount origin R ((l + w) * step)
        (fill sites exterior z.1) (active z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal err := by
      refine (by simpa only [ENNReal.ofReal_natCast] using hex : _ ≤ _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul (hroot _ (by omega) (by omega)) hpRoot
          (Real.sqrt_nonneg _) (by dsimp [Qbound]; positivity)))
    have hreal : (A : ℝ≥0∞) * ENNReal.ofReal (mean (l + w)) ≤
        B * ENNReal.ofReal (mean l) + (A : ℝ≥0∞) * ENNReal.ofReal err := by
      rw [← lintegral_sampleDepthEntranceCount μ D exterior origin R ((l + w) * step) hTime hmono hg hα.1,
        ← lintegral_sampleDepthEntranceCount μ D exterior origin R (l * step) hTime hmono hg hα.1]
      exact h.trans (by gcongr)
    have hreal' := entrance_step_divide hA B hB (hmean₀ l) (hmean₀ (l + w))
      (by dsimp [err, Qbound, decay]; positivity) hreal
    exact hreal'.trans (add_le_add_left (mul_le_mul_of_nonneg_right hcontract (hmean₀ l)) _)
  have hfinal := entrance_iteration_sqrt mean err N hN hmeanAnti hmean₀
    (by dsimp [err, Qbound, decay]; positivity) hiter
  change mean (N / 2) ≤ K * (N : ℝ)^3 * κ q hq u * decay
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hdecay : 0 ≤ decay := by dsimp [decay]; positivity
  calc
    _ ≤ decay * Qbound + 2 * err := hfinal.trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hstart hdecay) _)
    _ = Real.sqrt M * κ q hq u * decay *
        ((2 * (N : ℝ) + 5)^2 * (1 + 2 * (2 * (N : ℝ) + 3) * Cbad)) := by
      dsimp [Qbound, err]; ring
    _ ≤ Real.sqrt M * κ q hq u * decay *
        ((7 * (N : ℝ))^2 * ((1 + 10 * Cbad) * (N : ℝ))) := by
      gcongr
      · linarith only [hN']
      · have h := mul_le_mul_of_nonneg_right (show 2 * (2 * (N : ℝ) + 3) ≤ 10 * N by linarith only [hN']) hCbad
        nlinarith only [h, hN']
    _ = _ := by dsimp [K]; ring

/-- The actual square-cut wires are bounded by the half-depth plane
entrance means on their endpoint cover. -/
theorem measure_square_has_longWire_le_sampleEntranceMean {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (μ : Measure (ExposureOutcome ι sites)) [IsFiniteMeasure μ] (D : ClockTest ι) (exterior : Config)
    (origin : Vertex) (R N step : ℕ) (hsmall : 4 ≤ N * step) (threshold : ℝ)
    (hthreshold : 20 * ((N * step : ℕ) : ℝ) ≤ threshold)
    (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time)
    (hα : 0 ≤ D.alpha) (cutActive : ExposureOutcome ι sites → Finset Vertex)
    (hcut : ∀ z, ∀ x ∈ spliceInterior (square origin R) (cutActive z),
      x ∉ entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅)
    (bound : ℝ) (hmean : ∀ v ∈ wireCoverCenters origin R (N * step),
      sampleEntranceMean μ D exterior v (N * step) ((N / 2) * step) ≤ bound) :
    μ {z | ∃ (a : WireEnd (square origin R) (cutActive z)) (u v : ℝ),
      0 ≤ u ∧ v ≤ 1 ∧ a.hasSpan (fill sites exterior z.1) u v threshold} ≤
      (((2 * ((R + 1) / (N * step / 8 + 1) + 1) + 1)^2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal bound := by
  classical
  let r := N * step
  let active (z : ExposureOutcome ι sites) : Set Vertex :=
    entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅
  have hd : (N / 2) * step ≤ r - r / 2 := by
    have hh := Nat.mul_le_mul_right step (Nat.div_mul_le_self N 2)
    have hh' : ((N / 2) * step) * 2 ≤ r := by
      simpa only [r, mul_assoc, mul_comm 2 step] using hh
    have ht := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hh'
    omega
  have hco (v : Vertex) (z : ExposureOutcome ι sites) :
      (coreEntranceStarts (square v r) (fill sites exterior z.1) (square v (r / 2)) (active z)).card ≤
        depthEntranceCount v r ((N / 2) * step) (fill sites exterior z.1) (active z) := by
    apply Finset.card_le_card
    intro start ha
    obtain ⟨i, hi, hp⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, square_mono v (by omega) hi, hp⟩
  apply measure_square_has_longWire_le_mean_entrances μ origin R cutActive
    (fun z ↦ fill sites exterior z.1) active hsmall hthreshold hcut (ENNReal.ofReal bound)
  · intro v hv
    refine (lintegral_mono (fun z ↦ Nat.cast_le.mpr (hco v z))).trans ?_
    rw [lintegral_sampleDepthEntranceCount μ D exterior v r ((N / 2) * step) hTime hmono hg hα]
    exact ENNReal.ofReal_le_ofReal (hmean v hv)
  · intro v _
    have he :
        {z : ExposureOutcome ι sites | (coreEntranceStarts (square v r) (fill sites exterior z.1)
          (square v (r / 2)) (active z)).Nonempty} =
        ⋃ a : CutStub (square v r), {z | reachesCore a (fill sites exterior z.1)
          (square v (r / 2)) (active z)} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.nonempty_def, coreEntranceStarts,
        Finset.mem_filter, Finset.mem_univ, true_and]
    rw [he]
    exact MeasurableSet.iUnion fun a ↦
      measurableSet_sample_reachesCore D exterior a (square v (r / 2)) hTime hmono hg hα

/-- Apply the quadratic exponential decay to the actual wire event.
The entrance means on the endpoint cover are the only probability input. -/
theorem measure_square_has_longWire_quadratic_decay {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (μ : Measure (ExposureOutcome ι sites)) [IsFiniteMeasure μ] (D : ClockTest ι) (exterior : Config)
    (origin : Vertex) (R N step : ℕ) (hsmall : 4 ≤ N * step) (threshold : ℝ)
    (hthreshold : 20 * ((N * step : ℕ) : ℝ) ≤ threshold)
    (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time)
    (hα : 0 ≤ D.alpha) (cutActive : ExposureOutcome ι sites → Finset Vertex)
    (hcut : ∀ z, ∀ x ∈ spliceInterior (square origin R) (cutActive z),
      x ∉ entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅)
    (M β C k K : ℝ) (hβ : 0 < β) (hN : β^2 * M^4 ≤ N)
    (hC : 0 ≤ C) (hk : 0 ≤ k) (hK : 0 ≤ K) (hkM : k ≤ C * M^2)
    (hcount : (((2 * ((R + 1) / (N * step / 8 + 1) + 1) + 1)^2 : ℕ) : ℝ) ≤
      Real.exp ((Real.log 2 / 32) * β * M^2 / 4))
    (hmean : ∀ v ∈ wireCoverCenters origin R (N * step),
      sampleEntranceMean μ D exterior v (N * step) ((N / 2) * step) ≤
        K * (N : ℝ)^3 * k * (1/2 : ℝ)^((Nat.sqrt N + 1) / 16)) :
    let c := Real.log 2 / 32
    μ {z | ∃ (a : WireEnd (square origin R) (cutActive z)) (u v : ℝ),
      0 ≤ u ∧ v ≤ 1 ∧ a.hasSpan (fill sites exterior z.1) u v threshold} ≤
      ENNReal.ofReal (K * ((1440 / c^6) * (4 * C / (c * β))) * Real.exp (-(c * β / 2) * M^2)) := by
  let c := Real.log 2 / 32
  let cover := (2 * ((R + 1) / (N * step / 8 + 1) + 1) + 1)^2
  let mean : ℝ := K * (N : ℝ)^3 * k * (1/2 : ℝ)^((Nat.sqrt N + 1) / 16)
  have hw := measure_square_has_longWire_le_sampleEntranceMean μ D exterior origin R N step
    hsmall threshold hthreshold hTime hmono hg hα cutActive hcut mean hmean
  refine hw.trans ?_
  change (cover : ℝ≥0∞) * ENNReal.ofReal mean ≤ _
  rw [← ENNReal.ofReal_natCast cover, ← ENNReal.ofReal_mul (Nat.cast_nonneg cover)]
  apply ENNReal.ofReal_le_ofReal
  have hr := mul_le_mul_of_nonneg_left (wire_cover_quadratic_decay N hβ hN hC hk hkM hcount) hK
  calc
    _ = K * ((cover : ℝ) * k * (N : ℝ)^3 * (1/2 : ℝ)^((Nat.sqrt N + 1) / 16)) := by dsimp [mean]; ring
    _ ≤ K * ((1440 / c^6) * (4 * C / (c * β)) * Real.exp (-(c * β / 2) * M^2)) := hr
    _ = _ := by ring

end Lorentz.Exposure
