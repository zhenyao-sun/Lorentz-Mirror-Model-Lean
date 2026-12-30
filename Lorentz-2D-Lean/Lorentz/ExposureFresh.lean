module

public import Lorentz.ExposureDisintegration
public import Mathlib.Probability.UniformOn

@[expose] public section

namespace Lorentz.Exposure

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- A visible physical record and a realized mask of the lifetime and mark
tests. The reference field can carry any completion of the hidden sites. -/
structure FreshExposureRecord (ι : Type*) [Fintype ι] where
  nominal : NominationRecord ι
  exterior : Config
  reference : nominal.sites → Pairing
  test : ClockTest ι
  test_field : test.field = fill nominal.sites exterior reference
  test_nomination : test.nomination = nominal.nominated
  observation : ClockObservation test
  center : ι → Point
  radius : ℝ
  test_distance : test.distance = fun i j ↦ dist (center i) (center j)
  radius_ge_one : 1 ≤ radius
  spacing : ∀ i j, i ≠ j → 20 * radius ≤ dist (center i) (center j)
  near : ∀ i x, nominal.nominated i = some x → dist (center i) x.toPoint ≤ radius
  start_le_time : test.start ≤ test.time
  threshold_mono : Monotone test.threshold
  threshold_nonneg : 0 ≤ test.threshold test.time
  alpha_nonneg : 0 ≤ test.alpha
  alpha_le : test.alpha ≤ 1 / 4
  choice : ∀ i x, nominal.nominated i = some x → x ∈ (nominal.tile i).choices test.field
  hidden_active : ∀ x ∈ nominal.hidden, ∃ i ∈ observation.active, nominal.nominated i = some x

namespace FreshExposureRecord

variable {ι : Type*} [Fintype ι] (R : FreshExposureRecord ι)

abbrev Filling := (R.nominal.hidden → Pairing)

theorem hidden_subset : R.nominal.hidden ⊆ R.nominal.sites := by
  classical
  intro x hx
  obtain ⟨i, _, hi⟩ := R.hidden_active x hx
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, (R.nominal.tile i).choices_subset _ (R.choice i x hi)⟩)

theorem hidden_disjoint_exterior : Disjoint R.nominal.hidden R.nominal.exterior := by
  rw [Finset.disjoint_left]
  intro x hx he
  obtain ⟨i, _, hi⟩ := R.hidden_active x hx
  exact Finset.disjoint_left.mp (R.nominal.exterior_disjoint i) he
    ((R.nominal.tile i).choices_subset _ (R.choice i x hi))

theorem hidden_nomination (i : ι) (x : Vertex) (hx : x ∈ R.nominal.hidden)
    (hti : x ∈ (R.nominal.tile i).sites) : R.nominal.nominated i = some x := by
  obtain ⟨j, _, hj⟩ := R.hidden_active x hx
  have htj := (R.nominal.tile j).choices_subset _ (R.choice j x hj)
  by_cases he : i = j
  · simpa [he] using hj
  · exact (Finset.disjoint_left.mp (R.nominal.pairwise_disjoint he) hti htj).elim

/-- The full physical filling with the visible coordinates kept fixed. -/
def complete (p : R.Filling) : R.nominal.sites → Pairing :=
  fun x ↦ fill R.nominal.hidden R.test.field p x

theorem field_completed (p : R.Filling) :
    fill R.nominal.sites R.exterior (R.complete p) = fill R.nominal.hidden R.test.field p := by
  funext x
  by_cases hx : x ∈ R.nominal.sites
  · simp [fill, hx, complete]
  · rw [fill_visible _ _ _ hx, fill_visible _ _ _ (fun hh ↦ hx (R.hidden_subset hh)),
      R.test_field, fill_visible _ _ _ hx]

/-- Read the hidden coordinates of a full physical filling. -/
def readHidden (x : R.nominal.sites → Pairing) : R.Filling :=
  fun i ↦ x ⟨i, R.hidden_subset i.property⟩

@[simp] theorem readHidden_complete (p : R.Filling) : R.readHidden (R.complete p) = p := by
  funext x
  simp [readHidden, complete, fill, x.property]

theorem complete_injective : Function.Injective R.complete :=
  Function.LeftInverse.injective R.readHidden_complete

theorem complete_visible_iff (x : R.nominal.sites → Pairing) :
    x ∈ Set.range R.complete ↔
      ∀ i : R.nominal.sites, i.val ∉ R.nominal.hidden → x i = R.reference i := by
  constructor
  · rintro ⟨p, rfl⟩ i hi
    rw [complete, fill_visible _ _ _ hi, R.test_field]
    simp [fill, i.property]
  · intro h
    refine ⟨R.readHidden x, ?_⟩
    funext i
    by_cases hi : i.val ∈ R.nominal.hidden
    · simp [complete, readHidden, fill, hi]
    · rw [complete, fill_visible _ _ _ hi, R.test_field]
      simpa [fill, i.property] using (h i hi).symm

/-- At a fixed observed alive mask, every hidden nominee is potential.
The actual activity test therefore has the same mask event on every
hidden completion, including where the clock observation has zero mass. -/
theorem maskEvent_completed (p : R.Filling) :
    ({R.test with field := fill R.nominal.hidden R.test.field p} : ClockTest ι).maskEvent
        R.observation.alive R.observation.active =
      R.test.maskEvent R.observation.alive R.observation.active := by
  ext v
  change ((∀ i, Potential (fun j ↦ v (.inl j)) R.test.time i ↔ i ∈ R.observation.alive) ∧ _) ↔
    ((∀ i, Potential (fun j ↦ v (.inl j)) R.test.time i ↔ i ∈ R.observation.alive) ∧ _)
  apply and_congr_right
  intro halive
  have hh : ∀ x ∈ R.nominal.hidden, ∃ i, Potential (fun j ↦ v (.inl j)) R.test.time i ∧
      R.test.nomination i = some x := by
    intro x hx
    obtain ⟨i, hi, hnom⟩ := R.hidden_active x hx
    have hp := ((R.observation.active_iff i).mp hi).1.1
    exact ⟨i, (halive i).mpr ((R.observation.alive_iff i).mpr hp), by simpa [R.test_nomination]⟩
  apply forall_congr'
  intro i
  apply iff_congr _ Iff.rfl
  change SampledActive _ R.test.distance _ _ _ _ _ _ _ _ i ↔
    SampledActive _ R.test.distance _ _ _ _ _ _ _ _ i
  rw [R.test_distance]
  exact sampledActive_fill_iff_of_spacing R.center (fun j ↦ v (.inl j)) R.test.threshold
    (fun j ↦ v (.inr j)) R.start_le_time R.radius_ge_one R.alpha_le R.threshold_nonneg
    R.test.nomination R.test.field R.test.inside R.nominal.hidden p i R.spacing
    (by simpa [R.test_nomination] using R.near) hh

/-- The actual record event fixes visible pairings, the sampled nominations
and the two masks, allowing every revealed clock vector on that branch. -/
def event : Set (ExposureOutcome ι R.nominal.sites) :=
  {a | a.1 ∈ Set.range R.complete ∧ a.2.1 = R.nominal.nominated ∧
    a.2.2 ∈ ({R.test with field := fill R.nominal.sites R.exterior a.1} : ClockTest ι).maskEvent
      R.observation.alive R.observation.active}

theorem event_eq_union_atoms :
    R.event = ⋃ p : R.Filling, {R.complete p} ×ˢ ({R.nominal.nominated} ×ˢ
      R.test.maskEvent R.observation.alive R.observation.active) := by
  ext a
  rcases a with ⟨x, nom, v⟩
  constructor
  · rintro ⟨⟨p, rfl⟩, rfl, hm⟩
    have h : v ∈ ({ R.test with
        field := fill R.nominal.hidden R.test.field p } : ClockTest ι).maskEvent
          R.observation.alive R.observation.active := by
      simpa only [R.field_completed] using hm
    rw [R.maskEvent_completed p] at h
    exact Set.mem_iUnion.mpr ⟨p, rfl, rfl, h⟩
  · intro h
    obtain ⟨p, hp, hn, hm⟩ := Set.mem_iUnion.mp h
    change x = R.complete p at hp
    change nom = R.nominal.nominated at hn
    subst x
    subst nom
    refine ⟨⟨p, rfl⟩, rfl, ?_⟩
    rw [← R.maskEvent_completed p] at hm
    simpa only [R.field_completed] using hm

theorem measurableSet_event : MeasurableSet R.event := by
  rw [R.event_eq_union_atoms]
  exact MeasurableSet.iUnion fun p ↦ (measurableSet_singleton _).prod
    ((measurableSet_singleton _).prod
      (R.test.measurableSet_maskEvent _ _ R.start_le_time R.threshold_mono
        R.threshold_nonneg R.alpha_nonneg))

/-- The three equally weighted values at each hidden site, jointly. -/
noncomputable def uniformFilling : Measure R.Filling := uniformOn Set.univ

instance : Nonempty R.Filling := ⟨fun _ ↦ .straight⟩

instance : IsProbabilityMeasure R.uniformFilling :=
  instIsProbabilityMeasure_uniformOn_univ

theorem uniformFilling_singleton (p : R.Filling) :
    R.uniformFilling {p} = (3 : ℝ≥0∞)⁻¹ ^ R.nominal.hidden.card := by
  rw [uniformFilling, uniformOn_univ, Measure.count_singleton, Fintype.card_fun, Fintype.card_coe,
    show Fintype.card Pairing = 3 by decide, Nat.cast_pow, Nat.cast_ofNat,
    one_div, ENNReal.inv_pow]

/-- Forget the visible field and sampled nominations, retaining the hidden
pairings and the original clock vector. -/
def hiddenAndClock (a : ExposureOutcome ι R.nominal.sites) : R.Filling × (ι ⊕ ι → ℝ) :=
  (R.readHidden a.1, a.2.2)

theorem measurable_hiddenAndClock : Measurable R.hiddenAndClock :=
  ((measurable_of_finite R.readHidden).comp measurable_fst).prodMk
    (measurable_snd.comp measurable_snd)

theorem hiddenAndClock_preimage_atom (p : R.Filling) (B : Set (ι ⊕ ι → ℝ)) :
    (R.hiddenAndClock ⁻¹' ({p} ×ˢ B)) ∩ R.event =
      {R.complete p} ×ˢ ({R.nominal.nominated} ×ˢ
        (B ∩ R.test.maskEvent R.observation.alive R.observation.active)) := by
  rw [R.event_eq_union_atoms]
  ext a
  rcases a with ⟨x, nom, t⟩
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
    Set.mem_iUnion, hiddenAndClock]
  constructor
  · rintro ⟨⟨hp, ht⟩, b, rfl, rfl, ht'⟩
    rw [R.readHidden_complete] at hp
    exact ⟨congrArg R.complete hp, rfl, ht, ht'⟩
  · rintro ⟨rfl, rfl, ht, ht'⟩
    exact ⟨⟨R.readHidden_complete p, ht⟩, p, rfl, rfl, ht'⟩

section Law

variable (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
variable (hcap : ∀ (x : R.nominal.sites → Pairing) i,
  (∑ y ∈ (R.nominal.tile i).sites,
    (R.nominal.tile i).siteMass q c (fill R.nominal.sites R.exterior x) y) ≤ 1)

noncomputable def law : Measure (ExposureOutcome ι R.nominal.sites) :=
  finiteExposureLaw R.nominal.sites R.exterior R.nominal.tile q hq c hcap

instance : IsProbabilityMeasure (R.law q hq c hcap) := by
  constructor
  rw [law, finiteExposureLaw, Measure.bind_apply MeasurableSet.univ
    (measurable_of_finite _).aemeasurable]
  simp

noncomputable def jointLaw : Measure (R.Filling × (ι ⊕ ι → ℝ)) :=
  ((R.law q hq c hcap).restrict R.event).map R.hiddenAndClock

noncomputable def clockBranch : Measure (ι ⊕ ι → ℝ) :=
  (clockLaw ι).restrict (R.test.maskEvent R.observation.alive R.observation.active)

instance : IsFiniteMeasure R.clockBranch := by
  unfold clockBranch
  infer_instance

noncomputable def visibleWeight : ℝ≥0∞ :=
  (Fintype.card R.Filling : ℝ≥0∞) * R.nominal.mass q c R.test.field

theorem jointLaw_atom_clock (p : R.Filling) (B : Set (ι ⊕ ι → ℝ))
    (hB : MeasurableSet B) :
    R.jointLaw q hq c hcap ({p} ×ˢ B) =
      R.nominal.mass q c R.test.field * R.clockBranch B := by
  have hmask := R.test.measurableSet_maskEvent R.observation.alive R.observation.active
    R.start_le_time R.threshold_mono
    R.threshold_nonneg R.alpha_nonneg
  rw [jointLaw, Measure.map_apply R.measurable_hiddenAndClock
      ((measurableSet_singleton p).prod hB),
    Measure.restrict_apply (R.measurable_hiddenAndClock ((measurableSet_singleton p).prod hB)),
    R.hiddenAndClock_preimage_atom, law, finiteExposureLaw_atom_clock _ _ _ _ _ _ _ _ _ _
      (hB.inter hmask), R.field_completed, ← R.nominal.mass_eq_cylinder_mul q hq,
    clockBranch, Measure.restrict_apply hB]
  congr 1
  exact (R.nominal.mass_congr_of_agree_visible q hq c R.hidden_disjoint_exterior
    R.hidden_nomination R.choice (fun x hx ↦ (fill_visible _ _ _ hx).symm)).symm

include hq hcap in
theorem visibleWeight_ne_top : R.visibleWeight q c ≠ ⊤ := by
  have ha := finiteExposureLaw_atom_clock R.nominal.sites R.exterior R.nominal.tile q hq c hcap
    R.reference R.nominal.nominated Set.univ MeasurableSet.univ
  rw [← R.test_field, ← R.nominal.mass_eq_cylinder_mul q hq c,
    measure_univ, mul_one] at ha
  refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_
  exact ha ▸ measure_ne_top (R.law q hq c hcap) _

/-- The physical and clock observations have a product law on every
actual fixed record. The clock component is the original clock law
restricted to its random mask, with the observed record's mass. -/
theorem jointLaw_eq_product :
    R.jointLaw q hq c hcap =
      R.uniformFilling.prod (R.visibleWeight q c • R.clockBranch) := by
  classical
  let μ := R.jointLaw q hq c hcap
  have hμ : IsFiniteMeasure μ := by
    unfold μ jointLaw
    infer_instance
  change μ = _
  apply Measure.ext_prod
  intro P B hP hB
  let J := P.toFinite.toFinset
  have hJ : (↑J : Set R.Filling) = P := P.toFinite.coe_toFinset
  have hU : P ×ˢ B = ⋃ p ∈ J, {p} ×ˢ B := by rw [← hJ]; aesop
  have hd : Set.PairwiseDisjoint (↑J : Set R.Filling) (fun p ↦ {p} ×ˢ B) := by
    intro p _ b _ hne
    exact Set.disjoint_left.mpr fun x h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  have hcard : (Fintype.card R.Filling : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let : IsFiniteMeasure (R.visibleWeight q c • R.clockBranch) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (R.visibleWeight_ne_top q hq c hcap))
      (measure_lt_top _ _)
  rw [hU, measure_biUnion_finset hd (fun p _ ↦ (measurableSet_singleton p).prod hB)]
  simp only [μ, R.jointLaw_atom_clock q hq c hcap _ _ hB, Finset.sum_const, nsmul_eq_mul]
  rw [← hU, Measure.prod_prod, uniformFilling, uniformOn_univ, ← hJ,
    Measure.count_apply_finset' (hJ ▸ hP), Measure.smul_apply, smul_eq_mul, visibleWeight,
    ENNReal.div_eq_inv_mul]
  calc
    _ = (J.card : ℝ≥0∞) * (R.nominal.mass q c R.test.field * R.clockBranch B) := rfl
    _ = _ := by
      rw [show ((Fintype.card R.Filling : ℝ≥0∞)⁻¹ * (J.card : ℝ≥0∞)) *
          (((Fintype.card R.Filling : ℝ≥0∞) * R.nominal.mass q c R.test.field) *
            R.clockBranch B) =
          ((Fintype.card R.Filling : ℝ≥0∞)⁻¹ * (Fintype.card R.Filling : ℝ≥0∞)) *
            ((J.card : ℝ≥0∞) * (R.nominal.mass q c R.test.field * R.clockBranch B)) by ac_rfl,
        ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _), one_mul]

/-- Uniformity is coordinatewise over the actual three pairings. -/
theorem uniformFilling_eq_pi :
    R.uniformFilling = Measure.pi (fun _ : R.nominal.hidden ↦
      (uniformOn Set.univ : Measure Pairing)) := by
  classical
  apply Measure.ext_of_singleton
  intro p
  rw [R.uniformFilling_singleton, Measure.pi_singleton]
  simp [uniformOn_univ, show Fintype.card Pairing = 3 by decide]

/-- Reveal exactly the coordinates specified by the realized masks. -/
noncomputable def revealedLaw : Measure R.observation.Revealed :=
  (R.jointLaw q hq c hcap).map (fun a ↦ (R.observation.split a.2).1)

theorem revealedLaw_eq :
    R.revealedLaw q hq c hcap =
      R.visibleWeight q c • (R.clockBranch.map R.observation.split).map Prod.fst := by
  unfold revealedLaw
  have h₁ : Measurable (fun a : R.Filling × (ι ⊕ ι → ℝ) ↦ a.2) := measurable_snd
  have h₂ := R.observation.split.measurable
  have h₃ : Measurable (fun a : R.observation.Revealed × (R.observation.Coordinate → ℝ) ↦ a.1) :=
    measurable_fst
  change (R.jointLaw q hq c hcap).map (Prod.fst ∘ (R.observation.split ∘ Prod.snd)) = _
  rw [← Measure.map_map h₃ (h₂.comp h₁), ← Measure.map_map h₂ h₁,
    R.jointLaw_eq_product q hq c hcap, Measure.map_snd_prod, measure_univ, one_smul,
    Measure.map_smul _ h₂.aemeasurable, Measure.map_smul _ h₃.aemeasurable]

/-- The conditional joint law of hidden pairings and the remaining clocks
at the observed record. Its clock factor uses the measurable section of
the actual mask test. -/
noncomputable def freshKernel (y : R.observation.Revealed) :
    Measure (R.Filling × (R.observation.Coordinate → ℝ)) :=
  R.uniformFilling.prod (R.observation.sectionKernel y)

instance (y : R.observation.Revealed) : IsFiniteMeasure (R.observation.sectionKernel y) := by
  unfold ClockObservation.sectionKernel
  by_cases h : R.observation.prior (revealSection R.observation.chartEvent y) = 0
  · rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr h, smul_zero]
    infer_instance
  · let := ProbabilityTheory.cond_isProbabilityMeasure h
    infer_instance

theorem freshKernel_apply (y : R.observation.Revealed)
    (S : Set (R.Filling × (R.observation.Coordinate → ℝ))) (hS : MeasurableSet S) :
    R.freshKernel y S = ∑ p : R.Filling,
      (R.observation.sectionKernel y) (Prod.mk p ⁻¹' S) * R.uniformFilling {p} := by
  rw [freshKernel, Measure.prod_apply hS, lintegral_fintype]

theorem measurable_freshKernel : Measurable R.freshKernel := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hm := R.observation.measurable_sectionKernel R.start_le_time R.threshold_mono
    R.threshold_nonneg R.alpha_nonneg
  simp_rw [R.freshKernel_apply _ S hS]
  exact Finset.univ.measurable_sum fun p _ ↦
    ((Measure.measurable_coe (measurable_prodMk_left hS)).comp hm).mul measurable_const

/-- Conditional joint disintegration on the rectangular determining class.
The outer marginal is the actual law of the continuously revealed clocks
in this record, including the weight of its physical and nomination data. -/
theorem freshKernel_disintegration
    (P : Set R.Filling) (B : Set (ι ⊕ ι → ℝ)) (hB : MeasurableSet B) :
    R.jointLaw q hq c hcap (P ×ˢ B) =
      ∫⁻ y, R.freshKernel y
        (P ×ˢ revealSection (R.observation.split.symm ⁻¹' B) y)
          ∂R.revealedLaw q hq c hcap := by
  let : IsFiniteMeasure (R.visibleWeight q c • R.clockBranch) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (R.visibleWeight_ne_top q hq c hcap))
      (measure_lt_top _ _)
  rw [R.jointLaw_eq_product q hq c hcap, Measure.prod_prod,
    R.revealedLaw_eq q hq c hcap, lintegral_smul_measure, smul_eq_mul,
    Measure.smul_apply, smul_eq_mul]
  simp_rw [freshKernel, Measure.prod_prod]
  rw [lintegral_const_mul' _ _ (measure_ne_top R.uniformFilling P)]
  have h := R.observation.sectionKernel_disintegration R.start_le_time R.threshold_mono
    R.threshold_nonneg R.alpha_nonneg B hB
  change R.clockBranch B =
    ∫⁻ y, R.observation.sectionKernel y (revealSection (R.observation.split.symm ⁻¹' B) y)
      ∂(R.clockBranch.map R.observation.split).map Prod.fst at h
  rw [← h]
  ac_rfl

/-- Reinsert a revealed vector into a test on the joint physical and clock
sample. The remaining variables are the hidden filling and free clocks. -/
def eventSection (T : Set (R.Filling × (ι ⊕ ι → ℝ))) (y : R.observation.Revealed) :
    Set (R.Filling × (R.observation.Coordinate → ℝ)) :=
  (fun a ↦ (a.1, R.observation.split.symm (y, a.2))) ⁻¹' T

theorem measurableSet_eventSection (T : Set (R.Filling × (ι ⊕ ι → ℝ)))
    (hT : MeasurableSet T) (y : R.observation.Revealed) :
    MeasurableSet (R.eventSection T y) :=
  (measurable_fst.prodMk
    (R.observation.split.symm.measurable.comp (measurable_const.prodMk measurable_snd))) hT

/-- Disintegration against any joint Borel test of the hidden physical
fillings and clocks, under the actual fixed-record restriction. -/
theorem freshKernel_disintegration_joint
    (T : Set (R.Filling × (ι ⊕ ι → ℝ))) (hT : MeasurableSet T) :
    R.jointLaw q hq c hcap T =
      ∫⁻ y, R.freshKernel y (R.eventSection T y) ∂R.revealedLaw q hq c hcap := by
  classical
  let O := R.observation
  let B (p : R.Filling) := Prod.mk p ⁻¹' T
  let C (p : R.Filling) := O.split.symm ⁻¹' B p
  have hB (p : R.Filling) : MeasurableSet (B p) := measurable_prodMk_left hT
  have hC (p : R.Filling) : MeasurableSet (C p) := O.split.symm.measurable (hB p)
  have hE : MeasurableSet O.chartEvent := O.measurableSet_chartEvent R.start_le_time
    R.threshold_mono R.threshold_nonneg R.alpha_nonneg
  let f (p : R.Filling) (y : O.Revealed) :=
    O.sectionKernel y (revealSection (C p) y) * R.uniformFilling {p}
  have hf (p : R.Filling) : Measurable (f p) := by
    have h₁ : Measurable (fun y ↦ O.prior (revealSection O.chartEvent y)) :=
      measurable_measure_prodMk_left hE
    have h₂ : Measurable (fun y ↦ O.prior (revealSection (O.chartEvent ∩ C p) y)) :=
      measurable_measure_prodMk_left (hE.inter (hC p))
    have hcond : Measurable (fun y ↦ O.sectionKernel y (revealSection (C p) y)) := by
      convert h₁.inv.mul h₂ using 1
      funext y
      exact ProbabilityTheory.cond_apply' (measurable_prodMk_left (hC p)) O.prior
    exact hcond.mul measurable_const
  have hunion : T = ⋃ p : R.Filling, {p} ×ˢ B p := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨a.1, rfl, h⟩, fun ⟨p, hp, h⟩ ↦ by subst p; exact h⟩
  have hd : Pairwise (fun p b : R.Filling ↦ Disjoint ({p} ×ˢ B p) ({b} ×ˢ B b)) := by
    intro p b hne
    exact Set.disjoint_left.mpr fun x h hp ↦ hne (h.1.symm.trans hp.1)
  have ht (p : R.Filling) :
      R.jointLaw q hq c hcap ({p} ×ˢ B p) =
        ∫⁻ y, f p y ∂R.revealedLaw q hq c hcap := by
    rw [R.freshKernel_disintegration q hq c hcap {p} (B p) (hB p)]
    apply lintegral_congr
    intro y
    rw [freshKernel, Measure.prod_prod]
    exact mul_comm _ _
  calc
    _ = ∑ p : R.Filling, R.jointLaw q hq c hcap ({p} ×ˢ B p) := by
      rw [hunion, measure_iUnion hd (fun p ↦ (measurableSet_singleton _).prod (hB p)),
        tsum_fintype]
    _ = ∑ p : R.Filling, ∫⁻ y, f p y ∂R.revealedLaw q hq c hcap :=
      Finset.sum_congr rfl fun p _ ↦ ht p
    _ = ∫⁻ y, ∑ p : R.Filling, f p y ∂R.revealedLaw q hq c hcap :=
      (lintegral_finsetSum _ (fun p _ ↦ hf p)).symm
    _ = _ := by
      apply lintegral_congr
      intro y
      rw [R.freshKernel_apply y _ (R.measurableSet_eventSection T hT y)]
      rfl

theorem freshKernel_at_record :
    R.freshKernel R.observation.revealedVector =
      (Measure.pi (fun _ : R.nominal.hidden ↦ (uniformOn Set.univ : Measure Pairing))).prod
        R.observation.posterior := by
  rw [freshKernel, R.observation.sectionKernel_revealedVector, R.uniformFilling_eq_pi]

/-- For any hidden head, its three pairing choices each have mass one
third under the conditional clock kernel. -/
theorem freshKernel_head_clock (y : R.observation.Revealed) (i : R.nominal.hidden)
    (p : Pairing) (B : Set (R.observation.Coordinate → ℝ)) :
    R.freshKernel y (((fun z : R.Filling ↦ z i) ⁻¹' ({p} : Set Pairing)) ×ˢ B) =
      (3 : ℝ≥0∞)⁻¹ * R.observation.sectionKernel y B := by
  classical
  have hmeas : Measurable (fun z : R.Filling ↦ z i) := measurable_pi_apply i
  have hm : R.uniformFilling.map (fun z : R.Filling ↦ z i) =
      (uniformOn Set.univ : Measure Pairing) := by
    change R.uniformFilling.map (Function.eval i) = _
    rw [R.uniformFilling_eq_pi, Measure.pi_map_eval]
    let : Nonempty Pairing := ⟨.straight⟩
    have hu : (uniformOn (Set.univ : Set Pairing)) Set.univ = 1 := measure_univ
    simp only [hu, Finset.prod_const_one, one_smul]
  rw [freshKernel, Measure.prod_prod, ← Measure.map_apply hmeas
    (measurableSet_singleton p), hm, uniformOn_univ, Measure.count_singleton,
    show Fintype.card Pairing = 3 by decide, Nat.cast_ofNat, one_div]

end Law

/-- The hidden vertex set obtained from the actual active mask. -/
noncomputable def _root_.Lorentz.Exposure.ClockObservation.activeNominees
    {D : ClockTest ι} (O : ClockObservation D) : Finset Vertex :=
  O.active.biUnion fun i ↦ (D.nomination i).toFinset

omit [Fintype ι] in
theorem mem_activeNominees {D : ClockTest ι} (O : ClockObservation D) (x : Vertex) :
    x ∈ O.activeNominees ↔ ∃ i ∈ O.active, D.nomination i = some x := by
  simp [ClockObservation.activeNominees]

/-- Compute the fixed record from a sample of the finite exposure law.
The sample supplies the nominations, the visible pairings and the actual
masks obtained by running the clock test. -/
noncomputable def ofSample (layout : NominationRecord ι) (exterior : Config)
    (a : ExposureOutcome ι layout.sites) (D : ClockTest ι)
    (hfield : D.field = fill layout.sites exterior a.1) (hnom : D.nomination = a.2.1)
    (center : ι → Point) (d : ℝ) (hdist : D.distance = fun i j ↦ dist (center i) (center j))
    (hd : 1 ≤ d) (hspacing : ∀ i j, i ≠ j → 20 * d ≤ dist (center i) (center j))
    (hnear : ∀ i x, a.2.1 i = some x → dist (center i) x.toPoint ≤ d)
    (hs : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) (hα' : D.alpha ≤ 1 / 4)
    (hc : ∀ i x, a.2.1 i = some x → x ∈ (layout.tile i).choices D.field) :
    FreshExposureRecord ι where
  nominal := {layout with nominated := a.2.1, hidden := (D.observe a.2.2).activeNominees}
  exterior := exterior
  reference := a.1
  test := D
  test_field := hfield
  test_nomination := hnom
  observation := D.observe a.2.2
  center := center
  radius := d
  test_distance := hdist
  radius_ge_one := hd
  spacing := hspacing
  near := hnear
  start_le_time := hs
  threshold_mono := hmono
  threshold_nonneg := hg
  alpha_nonneg := hα
  alpha_le := hα'
  choice := hc
  hidden_active := by
    intro x hx
    simpa only [hnom] using (mem_activeNominees (D.observe a.2.2) x).mp hx

/-- The reference sample lies in the selected record whenever its masks
are the observed ones. In particular this applies to `ofSample`. -/
theorem reference_mem_event (v : ι ⊕ ι → ℝ)
    (hv : v ∈ R.test.maskEvent R.observation.alive R.observation.active) :
    (R.reference, R.nominal.nominated, v) ∈ R.event := by
  exact ⟨(R.complete_visible_iff R.reference).mpr (fun _ _ ↦ rfl), rfl,
    by simpa only [← R.test_field] using hv⟩

end FreshExposureRecord
end Lorentz.Exposure
