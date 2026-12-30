module

public import Lorentz.ExposureMeasuredStep
public import Lorentz.ExposureEntranceMoment

@[expose] public section

namespace Lorentz.Exposure

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-- The field and nominations as used by the clock test on the actual
joint exposure sample. -/
def entranceSampleTest {ι : Type*} {sites : Finset Vertex}
    (D : ClockTest ι) (exterior : Config) (a : ExposureOutcome ι sites) : ClockTest ι :=
  { D with field := fill sites exterior a.1, nomination := a.2.1 }

/-- A failed good-cell test on the actual exposure sample. -/
def entranceSampleBadCell {ι : Type*} [Fintype ι] {sites : Finset Vertex} (D : ClockTest ι)
    (exterior : Config) (origin : Vertex) (step cap anchors routes : ℕ) (cell : Vertex) :
    Set (ExposureOutcome ι sites) :=
  {a | ¬ goodEntranceCell (entranceCellCenter origin step cell) step cap anchors routes
    (entranceSampleTest D exterior a) a.2.2}

private theorem measurableSet_exposureClockSections {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (P : (sites → Pairing) × (ι → Option Vertex) → Set (ι ⊕ ι → ℝ)) (hP : ∀ z, MeasurableSet (P z)) :
    MeasurableSet {a : ExposureOutcome ι sites | a.2.2 ∈ P (a.1, a.2.1)} := by
  classical
  let A := (sites → Pairing) × (ι → Option Vertex)
  let e : (A × (ι ⊕ ι → ℝ)) ≃ᵐ ExposureOutcome ι sites := MeasurableEquiv.prodAssoc
  have h : MeasurableSet (⋃ z : A, {z} ×ˢ P z) :=
    MeasurableSet.iUnion fun z ↦ (measurableSet_singleton z).prod (hP z)
  convert e.symm.measurable h using 1
  ext a
  simp [e]
  rfl

theorem measurableSet_entranceSampleBadCell {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (D : ClockTest ι) (exterior : Config) (origin : Vertex) (step cap anchors routes : ℕ) (cell : Vertex)
    (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time)
    (hα : 0 ≤ D.alpha) :
    MeasurableSet (entranceSampleBadCell (sites := sites) D exterior origin step cap anchors routes cell) :=
  measurableSet_exposureClockSections
    (fun z ↦ {t | ¬ goodEntranceCell (entranceCellCenter origin step cell) step cap anchors routes
      ({D with field := fill sites exterior z.1, nomination := z.2} : ClockTest ι) t})
    (fun z ↦ (measurableSet_goodEntranceCell (entranceCellCenter origin step cell) step cap anchors routes
      ({D with field := fill sites exterior z.1, nomination := z.2} : ClockTest ι)
      hTime hmono hg hα).compl)

theorem measurableSet_sample_reachesCore {ι : Type*} [Fintype ι]
    {sites outer : Finset Vertex} (D : ClockTest ι) (exterior : Config)
    (start : CutStub outer) (core : Finset Vertex) (hTime : D.start ≤ D.time)
    (hmono : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    MeasurableSet {a : ExposureOutcome ι sites | reachesCore start (fill sites exterior a.1)
      core (entranceActiveVertices (entranceSampleTest D exterior a) a.2.2 ∅)} := by
  apply measurableSet_exposureClockSections (fun z ↦ {t | reachesCore start (fill sites exterior z.1)
    core (entranceActiveVertices ({D with field := fill sites exterior z.1, nomination := z.2} :
      ClockTest ι) t ∅)})
  intro z
  exact measurableSet_reachesCore start (fun _ ↦ fill sites exterior z.1) measurable_const core _
    (measurableSet_active_entrance_vertex _ hTime hmono hg hα)

theorem depthEntranceCount_eq_sum {origin : Vertex} {R depth : ℕ}
    (ω : Config) (active : Set Vertex) :
    (depthEntranceCount origin R depth ω active : ℝ≥0∞) =
      ∑ start : CutStub (square origin R),
        if reachesCore start ω (square origin (R - depth)) active then 1 else 0 := by
  classical
  unfold depthEntranceCount coreEntranceStarts
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro start _
  split <;> simp_all

/-- The actual mean entrance count obeys the one-step inequality with the
explicit exceptional contribution. Both sides use the original sampled
field and activity, since integrating out ineligible nominations
preserves those observations. -/
theorem finiteExposureLaw_depthEntrance_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (origin : Vertex) (R step l w cap anchors routes m : ℕ)
    (hstep : 4 ≤ step) (hr : 50 ≤ 8 * step) (hw : 3 * (882 + m) ≤ w)
    (hdepth : (l + w) * step ≤ R) (D : ClockTest ι)
    (sites : Finset Vertex) (hsite : square origin R ⊆ sites) (exterior : Config)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (Q : ι → NominationSquare) (capNom : ι → ℕ)
    (b : ℕ) (η C d : ℝ)
    (hd : 1 ≤ d) (hTime : D.start ≤ D.time) (hg : 0 ≤ D.threshold D.time)
    (hα : 0 ≤ D.alpha ∧ D.alpha ≤ 1/4) (hmono : Monotone D.threshold)
    (hdist : ∀ i j, D.distance i j = dist (Q i).center (Q j).center)
    (hsize : ∀ i, (Q i).size / 2 ≤ 2*d + 2)
    (hnomSize : ∀ i, (Q i).size / 2 ≤ d)
    (hspace : ∀ i j, i ≠ j → 20*d ≤ dist (Q i).center (Q j).center)
    (hmargin : 3*d + 2 + D.alpha * D.threshold D.time < (((8*step : ℕ) : ℝ) + 1/2) / 2)
    (hη : 0 ≤ η) (hscale : ∀ i, (capNom i : ℝ) ≤ C * κ q hq b) (hsmall : (4*C^2)*η ≤ 1/2) :
    let tiles (i : ι) := (Q i).nominationTile (capNom i)
    let c := nominationConstant q hq b η
    let hcap (x : sites → Pairing) (i : ι) : (∑ y ∈ (tiles i).sites,
      (tiles i).siteMass q c (fill sites exterior x) y) ≤ 1 :=
        ((Q i).nomination_mass_cap (capNom i) q hq b η C (fill sites exterior x) hη (hscale i) hsmall).trans
          (by norm_num)
    let μ := finiteExposureLaw sites exterior tiles q hq c hcap
    let bad := entranceSampleBadCell (sites := sites) D exterior origin step cap anchors routes
    let exception := ⋃ n : ℕ, badConnectedCellEvent bad (entranceBandCellDomain R step) (882 + m + n)
    let count (depth : ℕ) (a : ExposureOutcome ι sites) : ℝ≥0∞ :=
      depthEntranceCount origin R depth (fill sites exterior a.1)
        (entranceActiveVertices (entranceSampleTest D exterior a) a.2.2 ∅)
    let A : ℝ≥0∞ := ((w * anchors * routes / 6 : ℕ) : ℝ≥0∞)
    let B : ℝ≥0∞ := 124848 * (2 * ((cap : ℝ≥0∞) + 4))^2 * finiteEnergy q^2
    A * (∫⁻ a, count ((l + w) * step) a ∂μ) ≤
      B * (∫⁻ a, count (l * step) a ∂μ) + A * (∫⁻ a in exception, count ((l + w) * step) a ∂μ) := by
  classical
  let Atom := Config × (ι → Option Vertex)
  let tiles (i : ι) := (Q i).nominationTile (capNom i)
  let c := nominationConstant q hq b η
  let hcap (x : sites → Pairing) (i : ι) : (∑ y ∈ (tiles i).sites,
      (tiles i).siteMass q c (fill sites exterior x) y) ≤ 1 :=
        ((Q i).nomination_mass_cap (capNom i) q hq b η C (fill sites exterior x) hη (hscale i) hsmall).trans
          (by norm_num)
  let μ := finiteExposureLaw sites exterior tiles q hq c hcap
  let bad := entranceSampleBadCell (sites := sites) D exterior origin step cap anchors routes
  let exception := ⋃ n : ℕ, badConnectedCellEvent bad (entranceBandCellDomain R step) (882 + m + n)
  let count (depth : ℕ) (a : ExposureOutcome ι sites) : ℝ≥0∞ :=
    depthEntranceCount origin R depth (fill sites exterior a.1)
      (entranceActiveVertices (entranceSampleTest D exterior a) a.2.2 ∅)
  let A : ℝ≥0∞ := ((w * anchors * routes / 6 : ℕ) : ℝ≥0∞)
  let B : ℝ≥0∞ := 124848 * (2 * ((cap : ℝ≥0∞) + 4))^2 * finiteEnergy q^2
  let enters (start : CutStub (square origin R)) (depth : ℕ) : Set (ExposureOutcome ι sites) :=
    {a | reachesCore start (fill sites exterior a.1) (square origin (R - depth))
      (entranceActiveVertices (entranceSampleTest D exterior a) a.2.2 ∅)}
  let test (a : Atom) := ({D with field := a.1, nomination := a.2} : ClockTest ι)
  let P (start : CutStub (square origin R)) (a : Atom) (t : ι ⊕ ι → ℝ) (depth : ℕ) :=
    reachesCore start a.1 (square origin (R - depth)) (entranceActiveVertices (test a) t ∅)
  let badAt (t : ι ⊕ ι → ℝ) (cell : Vertex) : Set Atom :=
    {a | ¬ goodEntranceCell (entranceCellCenter origin step cell) step cap anchors routes (test a) t}
  let deep (start : CutStub (square origin R)) (a : Atom) : Set (ι ⊕ ι → ℝ) :=
    {t | a ∉ ⋃ n : ℕ, badConnectedCellEvent (badAt t) (entranceBandCellDomain R step) (882 + m + n) ∧
      P start a t ((l + w) * step)}
  let shallow (start : CutStub (square origin R)) (a : Atom) : Set (ι ⊕ ι → ℝ) :=
    {t | P start a t (l * step)}
  change A * (∫⁻ a, count ((l + w) * step) a ∂μ) ≤
    B * (∫⁻ a, count (l * step) a ∂μ) + A * (∫⁻ a in exception, count ((l + w) * step) a ∂μ)
  have henter (start : CutStub (square origin R)) (depth : ℕ) : MeasurableSet (enters start depth) :=
    measurableSet_sample_reachesCore D exterior start (square origin (R - depth)) hTime hmono hg hα.1
  have hmex : MeasurableSet exception := MeasurableSet.iUnion fun n ↦
    measurableSet_badConnectedCellEvent bad
      (fun v ↦ measurableSet_entranceSampleBadCell D exterior origin step cap anchors routes v hTime hmono hg hα.1)
      _ _
  let project (a : ExposureOutcome ι sites) :=
    projectEntranceAtom sites exterior (entranceEligibleCenters D a.2.2) (a.1, a.2.1)
  have hproject (a : ExposureOutcome ι sites) :
      test (project a) = eligibleEntranceClockTest (entranceSampleTest D exterior a) a.2.2 := by
    have he : entranceEligibleCenters (entranceSampleTest D exterior a) a.2.2 =
        entranceEligibleCenters D a.2.2 := rfl
    unfold eligibleEntranceClockTest
    rw [he]
    simp only [test, project, projectEntranceAtom, entranceSampleTest]
    congr 1
    funext i
    by_cases hi : i ∈ entranceEligibleCenters D a.2.2
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, ite_eq_right hi]
  have hcore (start : CutStub (square origin R)) (depth : ℕ) (a : ExposureOutcome ι sites) :
      P start (project a) a.2.2 depth ↔ a ∈ enters start depth := by
    change reachesCore start (fill sites exterior a.1) (square origin (R - depth))
      (entranceActiveVertices (test (project a)) a.2.2 ∅) ↔ _
    rw [hproject, entranceActiveVertices_erase_ineligible (entranceSampleTest D exterior a) a.2.2]
    rfl
  have hbad (a : ExposureOutcome ι sites) (v : Vertex) :
      project a ∈ badAt a.2.2 v ↔ a ∈ bad v := by
    change (¬ goodEntranceCell (entranceCellCenter origin step v) step cap anchors routes (test (project a)) a.2.2) ↔ _
    rw [hproject]
    exact not_congr (goodEntranceCell_erase_ineligible (entranceSampleTest D exterior a)
      a.2.2 (entranceCellCenter origin step v) step cap anchors routes)
  have hbadEvent (a : ExposureOutcome ι sites) :
      project a ∈ (⋃ n : ℕ, badConnectedCellEvent (badAt a.2.2) (entranceBandCellDomain R step) (882 + m + n)) ↔
        a ∈ exception := by
    simp only [exception, badConnectedCellEvent, Set.mem_iUnion, Set.mem_iInter, hbad]
  have hstepEach (start : CutStub (square origin R)) :
      A * μ ((enters start ((l + w) * step)) \ exception) ≤ B * μ (enters start (l * step)) := by
    have haDeep := finiteExposureLaw_ae_projectedEntranceEvent_iff sites exterior Q capNom q hq c hcap
      D hTime hmono (deep start)
    have haShallow := finiteExposureLaw_ae_projectedEntranceEvent_iff sites exterior Q capNom q hq c hcap
      D hTime hmono (shallow start)
    have hdEq : μ (projectedEntranceEvent sites exterior Q D (deep start)) =
        μ ((enters start ((l + w) * step)) \ exception) := by
      apply measure_congr
      filter_upwards [haDeep] with a ha
      apply propext
      apply ha.trans
      change (project a ∉ ⋃ n : ℕ, badConnectedCellEvent (badAt a.2.2) (entranceBandCellDomain R step)
        (882 + m + n) ∧ P start (project a) a.2.2 ((l + w) * step)) ↔ _
      exact ((hbadEvent a).not.and (hcore start ((l + w) * step) a)).trans and_comm
    have hsEq : μ (projectedEntranceEvent sites exterior Q D (shallow start)) =
        μ (enters start (l * step)) := by
      apply measure_congr
      filter_upwards [haShallow] with a ha
      exact propext (ha.trans (hcore start (l * step) a))
    rw [← hdEq, ← hsEq]
    simpa only [A,B, μ, deep, shallow, P, test, badAt, c, tiles] using
      finiteExposureLaw_good_depth_step origin R step l w cap anchors routes m hstep hr hw hdepth
        start D sites hsite exterior q hq Q capNom b η C d hd hTime hg hα hmono hdist hsize
        hnomSize hspace hmargin hη hscale hsmall
  have hcount (depth : ℕ) (F : Set (ExposureOutcome ι sites)) (hF : MeasurableSet F) :
      (∫⁻ a in F, count depth a ∂μ) = ∑ start : CutStub (square origin R), μ (enters start depth ∩ F) := by
    have he : count depth = fun a ↦ ∑ start : CutStub (square origin R),
        (enters start depth).indicator (1 : ExposureOutcome ι sites → ℝ≥0∞) a := by
      funext a
      simp only [count, depthEntranceCount_eq_sum, enters, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    rw [he]
    have hf (start : CutStub (square origin R)) :
        Measurable ((enters start depth).indicator (1 : ExposureOutcome ι sites → ℝ≥0∞)) :=
      measurable_const.indicator (henter start depth)
    rw [lintegral_finsetSum _ (fun start _ ↦ hf start)]
    apply Finset.sum_congr rfl
    intro start _
    rw [lintegral_indicator_one (henter start depth), Measure.restrict_apply (henter start depth)]
  have hsplit := lintegral_add_compl (μ := μ) (f := count ((l + w) * step)) hmex
  have hgStep : A * (∫⁻ a in exceptionᶜ, count ((l + w) * step) a ∂μ) ≤
      B * ∫⁻ a, count (l * step) a ∂μ := by
    rw [hcount _ _ hmex.compl, ← Measure.restrict_univ (μ := μ), hcount _ _ MeasurableSet.univ,
      Measure.restrict_univ, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro start _
    simpa only [Set.sdiff_eq, Set.inter_univ] using hstepEach start
  rw [← hsplit, mul_add, add_comm]
  exact add_le_add hgStep le_rfl

end Lorentz.Exposure
