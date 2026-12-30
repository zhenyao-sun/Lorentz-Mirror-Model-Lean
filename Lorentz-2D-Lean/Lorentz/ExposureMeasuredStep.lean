module

public import Lorentz.ExposureAtomAveraging
public import Lorentz.ExposureEntranceMeasurable

@[expose] public section

namespace Lorentz.Exposure

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

theorem clockLaw_ae_nonnegative {ι : Type*} [Fintype ι] :
    ∀ᵐ t ∂clockLaw ι, ∀ i : ι ⊕ ι, 0 ≤ t i := by
  rw [Filter.eventually_all]
  intro i
  let _ (j : ι ⊕ ι) : IsProbabilityMeasure (expMeasure (exposureClockRate j)) :=
    isProbabilityMeasure_expMeasure (by cases j <;> norm_num [exposureClockRate])
  have hbase : ∀ᵐ x ∂expMeasure (exposureClockRate i), 0 ≤ x := by
    rw [ae_iff]
    simp only [not_le]
    change expMeasure (exposureClockRate i) (Set.Iio 0) = 0
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  exact (Measure.tendsto_eval_ae_ae (μ := fun j : ι ⊕ ι ↦ expMeasure (exposureClockRate j))).eventually hbase

theorem measurableSet_active_entrance_vertex {ι : Type*} [Fintype ι]
    (D : ClockTest ι) (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) (x : Vertex) :
    MeasurableSet {t : ι ⊕ ι → ℝ | x ∈ entranceActiveVertices D t ∅} := by
  have he : {t : ι ⊕ ι → ℝ | x ∈ entranceActiveVertices D t ∅} =
      ⋃ i : ι, {t : ι ⊕ ι → ℝ | D.active (fun j ↦ t (.inl j)) (fun j ↦ t (.inr j)) i ∧
        D.nomination i = some x} := by
    ext t
    simp [mem_entranceActiveVertices, activeAnchorMask_eq_true]
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  by_cases hi : D.nomination i = some x
  · simp only [hi, and_true]
    have hsplit : Measurable (fun t : ι ⊕ ι → ℝ ↦
      ((fun j : ι ↦ t (.inl j)), (fun j : ι ↦ t (.inr j)))) :=
      (Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inl j : ι ⊕ ι)).prodMk
        (Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inr j : ι ⊕ ι))
    exact hsplit (D.measurableSet_active hTime hmono hg hα i)
  · simp [hi]

theorem measurableSet_badConnectedCellEvent {Ω : Type*} [MeasurableSpace Ω]
    (bad : Vertex → Set Ω) (hbad : ∀ v, MeasurableSet (bad v)) (domain : Finset Vertex) (j : ℕ) :
    MeasurableSet (badConnectedCellEvent bad domain j) := by
  unfold badConnectedCellEvent
  exact (connectedEntranceCells domain j).measurableSet_biUnion fun _a _ ↦
    (Finset.filter _ _).measurableSet_biUnion fun _b _ ↦ Finset.measurableSet_biInter _ fun _c _ ↦ hbad _

/-- Averaging the proved finite weighted step over the actual independent
clock law bounds a deep entrance on the good part by a shallow entrance.
The events read precisely the eligible nominations of the true sample. -/
theorem finiteExposureLaw_good_depth_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (origin : Vertex) (R step l w cap anchors routes m : ℕ)
    (hstep : 4 ≤ step) (hr : 50 ≤ 8 * step) (hw : 3 * (882 + m) ≤ w)
    (hdepth : (l + w) * step ≤ R) (start : CutStub (square origin R))
    (D : ClockTest ι)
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
    let test (a : Config × (ι → Option Vertex)) := ({D with field := a.1, nomination := a.2} : ClockTest ι)
    let P (a : Config × (ι → Option Vertex)) (t : ι ⊕ ι → ℝ) (depth : ℕ) :=
      reachesCore start a.1 (square origin (R - depth)) (entranceActiveVertices (test a) t ∅)
    let bad (t : ι ⊕ ι → ℝ) (cell : Vertex) :=
      {a | ¬ goodEntranceCell (entranceCellCenter origin step cell) step cap anchors routes (test a) t}
    let deep (a : Config × (ι → Option Vertex)) :=
      {t | a ∉ ⋃ n : ℕ, badConnectedCellEvent (bad t) (entranceBandCellDomain R step) (882 + m + n) ∧
        P a t ((l + w) * step)}
    let shallow (a : Config × (ι → Option Vertex)) := {t | P a t (l * step)}
    ((w * anchors * routes / 6 : ℕ) : ℝ≥0∞) * μ (projectedEntranceEvent sites exterior Q D deep) ≤
      124848 * (2 * ((cap : ℝ≥0∞) + 4))^2 * finiteEnergy q^2 *
        μ (projectedEntranceEvent sites exterior Q D shallow) := by
  classical
  let Atom := Config × (ι → Option Vertex)
  let tiles (i : ι) := (Q i).nominationTile (capNom i)
  let c := nominationConstant q hq b η
  let hcap (x : sites → Pairing) (i : ι) : (∑ y ∈ (tiles i).sites,
      (tiles i).siteMass q c (fill sites exterior x) y) ≤ 1 :=
        ((Q i).nomination_mass_cap (capNom i) q hq b η C (fill sites exterior x) hη (hscale i) hsmall).trans
          (by norm_num)
  let μ := finiteExposureLaw sites exterior tiles q hq c hcap
  let test (a : Atom) := ({D with field := a.1, nomination := a.2} : ClockTest ι)
  let P (a : Atom) (t : ι ⊕ ι → ℝ) (depth : ℕ) :=
    reachesCore start a.1 (square origin (R - depth)) (entranceActiveVertices (test a) t ∅)
  let bad (t : ι ⊕ ι → ℝ) (cell : Vertex) : Set Atom :=
    {a | ¬ goodEntranceCell (entranceCellCenter origin step cell) step cap anchors routes (test a) t}
  let deep (a : Atom) : Set (ι ⊕ ι → ℝ) :=
    {t | a ∉ ⋃ n : ℕ, badConnectedCellEvent (bad t) (entranceBandCellDomain R step) (882 + m + n) ∧
      P a t ((l + w) * step)}
  let shallow (a : Atom) : Set (ι ⊕ ι → ℝ) := {t | P a t (l * step)}
  let A : ℝ≥0∞ := ((w * anchors * routes / 6 : ℕ) : ℝ≥0∞)
  let B : ℝ≥0∞ := 124848 * (2 * ((cap : ℝ≥0∞) + 4))^2 * finiteEnergy q^2
  change A * μ (projectedEntranceEvent sites exterior Q D deep) ≤
    B * μ (projectedEntranceEvent sites exterior Q D shallow)
  have hP (a : Atom) (depth : ℕ) : MeasurableSet {t | P a t depth} := by
    exact measurableSet_reachesCore start (fun _ ↦ a.1) measurable_const
      (square origin (R - depth)) (fun t ↦ entranceActiveVertices (test a) t ∅)
      (measurableSet_active_entrance_vertex (test a) hTime hmono hg hα.1)
  have hdeep (a : Atom) : MeasurableSet (deep a) := by
    let failure (v : Vertex) : Set (ι ⊕ ι → ℝ) := {t | a ∈ bad t v}
    have hm (v : Vertex) : MeasurableSet (failure v) :=
      (measurableSet_goodEntranceCell (entranceCellCenter origin step v) step cap anchors routes
        (test a) hTime hmono hg hα.1).compl
    have hset : {t | a ∈ ⋃ n : ℕ, badConnectedCellEvent (bad t) (entranceBandCellDomain R step)
        (882 + m + n)} =
        ⋃ n : ℕ, badConnectedCellEvent failure (entranceBandCellDomain R step) (882 + m + n) := by
      ext t
      simp only [badConnectedCellEvent, Set.mem_iUnion, Set.mem_iInter, failure, Set.mem_ofPred_eq]
    exact ((hset ▸ (MeasurableSet.iUnion fun n ↦
      measurableSet_badConnectedCellEvent failure hm (entranceBandCellDomain R step) (882 + m + n))).compl).inter
      (hP a ((l + w) * step))
  have hB : B ≠ ∞ := by
    have hF : finiteEnergy q ≠ ∞ := by
      simpa [finiteEnergy] using And.intro hq.2 hq.1
    dsimp only [B]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨by simp, by norm_num⟩))))
        (ENNReal.pow_ne_top hF)
  rw [show μ = finiteExposureLaw sites exterior (fun i ↦ (Q i).nominationTile (capNom i)) q hq c hcap from rfl,
    finiteExposureLaw_projectedEntranceEvent sites exterior Q capNom q hq c hcap D hTime hmono deep hdeep,
    finiteExposureLaw_projectedEntranceEvent sites exterior Q capNom q hq c hcap D hTime hmono shallow
      (fun a ↦ hP a (l * step)),
    ← lintegral_const_mul' A _ (by simp [A]), ← lintegral_const_mul' B _ hB]
  apply lintegral_mono_ae
  filter_upwards [clockLaw_ae_nonnegative (ι := ι)] with t ht
  simpa only [A, B, deep, shallow, P, Set.mem_ofPred_eq] using
    entrance_projected_finite_step origin R step l w cap anchors routes m hstep hr hw hdepth start D t
    sites hsite exterior q hq Q capNom b η C d hd hTime hg hα (fun i ↦ ht (.inr i))
    hdist hsize hnomSize hspace hmargin hη hscale hsmall

end Lorentz.Exposure
