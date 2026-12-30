module

public import Lorentz.ExposureLaw

@[expose] public section

namespace Lorentz.Exposure

open MeasureTheory
open scoped ENNReal

section Product

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]

/-- A section at a revealed vector of a Borel observation event. -/
def revealSection (E : Set (Y × X)) (y : Y) : Set X :=
  Prod.mk y ⁻¹' E

/-- This is a measurable measure-valued kernel, also on revealed values
whose observation event has zero sectional mass. -/
theorem measurable_cond_revealSection (ν : Measure X) [IsFiniteMeasure ν]
    {E : Set (Y × X)} (hE : MeasurableSet E) :
    Measurable (fun y ↦ ProbabilityTheory.cond ν (revealSection E y)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hv : Measurable (fun y ↦ ν (revealSection E y)) :=
    measurable_measure_prodMk_left hE
  have hprod : MeasurableSet (E ∩ Prod.snd ⁻¹' s) :=
    hE.inter (measurable_snd hs)
  simp_rw [ProbabilityTheory.cond_apply' hs]
  exact hv.inv.mul (measurable_measure_prodMk_left hprod)

/-- The true marginal of the revealed vector on the specified mask event. -/
theorem revealSection_visible_marginal (μ : Measure Y) (ν : Measure X) [IsFiniteMeasure ν]
    {E : Set (Y × X)} (hE : MeasurableSet E) :
    ((μ.prod ν).restrict E).map Prod.fst =
      μ.withDensity (fun y ↦ ν (revealSection E y)) := by
  classical
  ext s hs
  rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
    Measure.prod_apply ((measurable_fst hs).inter hE), withDensity_apply _ hs,
    ← lintegral_indicator hs]
  apply lintegral_congr
  intro y
  have he : (Prod.mk y : X → Y × X) ⁻¹' Prod.fst ⁻¹' s =
      if y ∈ s then Set.univ else ∅ := by
    ext x
    by_cases hy : y ∈ s <;> simp [hy]
  by_cases hy : y ∈ s <;> simp [revealSection, Set.indicator, hy, Set.preimage_inter, he]

/-- Disintegration identity for arbitrary Borel tests, with the observed
vector integrated against its true restricted marginal. No conditioning
on singleton revealed values is used. -/
theorem revealSection_disintegration (μ : Measure Y) (ν : Measure X) [IsFiniteMeasure ν]
    {E B : Set (Y × X)} (hE : MeasurableSet E) (hB : MeasurableSet B) :
    (μ.prod ν).restrict E B =
      ∫⁻ y, ProbabilityTheory.cond ν (revealSection E y) (revealSection B y)
        ∂((μ.prod ν).restrict E).map Prod.fst := by
  have hEB := hE.inter hB
  have hν : Measurable (fun y ↦ ν (revealSection E y)) :=
    measurable_measure_prodMk_left hE
  have hνB : Measurable (fun y ↦ ν (revealSection (E ∩ B) y)) :=
    measurable_measure_prodMk_left hEB
  have hcond : Measurable (fun y ↦ ProbabilityTheory.cond ν (revealSection E y) (revealSection B y)) := by
    convert hν.inv.mul hνB using 1
    funext y
    exact ProbabilityTheory.cond_apply' (measurable_prodMk_left hB) ν
  rw [revealSection_visible_marginal μ ν hE,
    lintegral_withDensity_eq_lintegral_mul _ hν hcond,
    Measure.restrict_apply hB, Set.inter_comm B E, Measure.prod_apply hEB]
  apply lintegral_congr
  intro y
  change ν (revealSection (E ∩ B) y) =
    ν (revealSection E y) * ProbabilityTheory.cond ν (revealSection E y) (revealSection B y)
  have hb : MeasurableSet (revealSection B y) := measurable_prodMk_left hB
  rw [ProbabilityTheory.cond_apply' (s := revealSection E y) hb ν]
  have he : revealSection (E ∩ B) y = revealSection E y ∩ revealSection B y := rfl
  rw [he, ← mul_assoc]
  by_cases hz : ν (revealSection E y) = 0
  · have hz' : ν (revealSection E y ∩ revealSection B y) = 0 :=
      le_antisymm ((measure_mono Set.inter_subset_left).trans_eq hz) bot_le
    simp [hz, hz']
  · rw [ENNReal.mul_inv_cancel hz (measure_ne_top ν _), one_mul]

end Product

/-- A monotone proximity threshold can be tested at rational times and the
current endpoint. Strict failure at a still-potential peer persists up to a
rational time before the peer's lifetime ends. -/
theorem eligible_iff_rat {ι : Type*} (lifetime : ι → ℝ) (distance : ι → ι → ℝ)
    (z : ι → ℝ) (threshold : ℝ → ℝ) {S s : ℝ} (hSs : S ≤ s)
    (hmono : Monotone threshold) (i : ι) :
    Eligible lifetime distance threshold z S s i ↔
      Potential lifetime s i ∧
      (∀ j, j ≠ i → Potential lifetime s j → threshold s * Real.exp (-z i) < distance i j) ∧
      ∀ t : ℚ, (t : ℝ) ∈ Set.Icc S s → ∀ j, j ≠ i →
        Potential lifetime (t : ℝ) j → threshold t * Real.exp (-z i) < distance i j := by
  constructor
  · intro h
    exact ⟨h.1, h.2 s ⟨hSs, le_rfl⟩, fun t ht ↦ h.2 t ht⟩
  · rintro ⟨hi, hs, hrat⟩
    refine ⟨hi, fun t ht j hji hp ↦ ?_⟩
    by_cases hts : t = s
    · subst t
      exact hs j hji hp
    · have ht' : t < min s (lifetime j) := lt_min (lt_of_le_of_ne ht.2 hts) hp
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn ht'
      have hp' : Potential lifetime (r : ℝ) j := hr'.trans_le (min_le_right _ _)
      have hrmem : (r : ℝ) ∈ Set.Icc S s :=
        ⟨ht.1.trans hr.le, hr'.le.trans (min_le_left _ _)⟩
      exact (mul_le_mul_of_nonneg_right (hmono hr.le) (Real.exp_pos _).le).trans_lt
        (hrat r hrmem j hji hp')

theorem ClockTest.measurableSet_active {ι : Type*} [Finite ι] (D : ClockTest ι)
    (hstart : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) (i : ι) :
    MeasurableSet {v : (ι → ℝ) × (ι → ℝ) | D.active v.1 v.2 i} := by
  have hcoord₁ (j : ι) : Measurable (fun v : (ι → ℝ) × (ι → ℝ) ↦ v.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hcoord₂ : Measurable (fun v : (ι → ℝ) × (ι → ℝ) ↦ v.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hpotential (t : ℝ) (j : ι) :
      MeasurableSet {v : (ι → ℝ) × (ι → ℝ) | Potential v.1 t j} :=
    measurableSet_lt measurable_const (hcoord₁ j)
  have htest (t : ℝ) :
      MeasurableSet {v : (ι → ℝ) × (ι → ℝ) | ∀ j, j ≠ i → Potential v.1 t j →
        D.threshold t * Real.exp (-v.2 i) < D.distance i j} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases hji : j = i
    · simp [hji]
    · rw [show {v : (ι → ℝ) × (ι → ℝ) | j ≠ i → Potential v.1 t j →
          D.threshold t * Real.exp (-v.2 i) < D.distance i j} =
          {v | Potential v.1 t j}ᶜ ∪ {v | D.threshold t * Real.exp (-v.2 i) < D.distance i j} by
            ext v; simp [hji, imp_iff_not_or]]
      exact (hpotential t j).compl.union (measurableSet_lt
        (measurable_const.mul (Real.measurable_exp.comp hcoord₂.neg)) measurable_const)
  let markPass : Set ℝ := {z | ∃ x ∈ D.inside, D.nomination i = some x ∧
    ¬ ReturnWithin D.field x D.inside (diameterAtMost (D.alpha * (D.threshold D.time * Real.exp (-z))))}
  have hmark : MeasurableSet markPass := by
    apply Set.OrdConnected.measurableSet
    refine ⟨fun a ha b _ c hc ↦ ?_⟩
    obtain ⟨x, hx, hn, hna⟩ := ha
    refine ⟨x, hx, hn, fun h ↦ hna (h.mono (fun _ hy ↦ hy) ?_)⟩
    intro l hl e he f hf u hu v hv
    exact (hl e he f hf u hu v hv).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hc.1)) hg) hα)
  have hrat : MeasurableSet {v : (ι → ℝ) × (ι → ℝ) | ∀ t : ℚ,
      (t : ℝ) ∈ Set.Icc D.start D.time → ∀ j, j ≠ i → Potential v.1 t j →
        D.threshold t * Real.exp (-v.2 i) < D.distance i j} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro t
    by_cases ht : (t : ℝ) ∈ Set.Icc D.start D.time
    · simpa [ht] using htest t
    · simp [ht]
  have heq : {v : (ι → ℝ) × (ι → ℝ) | D.active v.1 v.2 i} =
      ({v | Potential v.1 D.time i} ∩
        ({v | ∀ j, j ≠ i → Potential v.1 D.time j →
          D.threshold D.time * Real.exp (-v.2 i) < D.distance i j} ∩
        {v | ∀ t : ℚ, (t : ℝ) ∈ Set.Icc D.start D.time → ∀ j, j ≠ i →
          Potential v.1 t j → D.threshold t * Real.exp (-v.2 i) < D.distance i j})) ∩
          (fun v : (ι → ℝ) × (ι → ℝ) ↦ v.2 i) ⁻¹' markPass := by
    ext v
    change (Eligible v.1 D.distance D.threshold v.2 D.start D.time i ∧ v.2 i ∈ markPass) ↔ _
    rw [eligible_iff_rat v.1 D.distance v.2 D.threshold hstart hmono i]
    rfl
  rw [heq]
  exact ((hpotential _ _).inter ((htest _).inter hrat)).inter (hcoord₂ hmark)

section ClockMasks

variable {ι : Type*}

def ClockTest.maskEvent (D : ClockTest ι) (alive active : Finset ι) : Set (ι ⊕ ι → ℝ) :=
  {v | (∀ i, Potential (fun j ↦ v (.inl j)) D.time i ↔ i ∈ alive) ∧
    (∀ i, D.active (fun j ↦ v (.inl j)) (fun j ↦ v (.inr j)) i ↔ i ∈ active)}

theorem ClockTest.measurableSet_maskEvent [Finite ι] (D : ClockTest ι) (alive active : Finset ι)
    (hstart : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    MeasurableSet (D.maskEvent alive active) := by
  have hpair : Measurable (fun v : (ι ⊕ ι → ℝ) ↦
      ((fun i : ι ↦ v (.inl i)), (fun i : ι ↦ v (.inr i)))) :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i : ι ⊕ ι)).prodMk
      (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inr i : ι ⊕ ι))
  unfold maskEvent
  rw [Set.ofPred_and]
  apply MeasurableSet.inter <;> rw [Set.ofPred_forall] <;> apply MeasurableSet.iInter <;> intro i
  · have hm : MeasurableSet {v : ι ⊕ ι → ℝ | D.time < v (.inl i)} :=
      measurableSet_lt measurable_const (measurable_pi_apply _)
    by_cases hi : i ∈ alive
    · simpa [hi, Potential] using hm
    · simp only [hi, iff_false]
      exact hm.compl
  · have hm := hpair (D.measurableSet_active hstart hmono hg hα i)
    by_cases hi : i ∈ active
    · simpa [hi] using hm
    · simp only [hi, iff_false]
      exact hm.compl

abbrev ClockObservation.Revealed {D : ClockTest ι} (O : ClockObservation D) :=
  {k : ι ⊕ ι // ¬O.free k} → ℝ

open Classical in
noncomputable def ClockObservation.revealedLaw [Fintype ι] {D : ClockTest ι}
    (O : ClockObservation D) : Measure O.Revealed :=
  Measure.pi fun k ↦ ProbabilityTheory.expMeasure (exposureClockRate k.val)

instance [Fintype ι] {D : ClockTest ι} (O : ClockObservation D) :
    IsProbabilityMeasure O.revealedLaw := by
  classical
  unfold ClockObservation.revealedLaw
  let _ : ∀ k : {k : ι ⊕ ι // ¬O.free k},
    IsProbabilityMeasure (ProbabilityTheory.expMeasure (exposureClockRate k.val)) :=
    fun k ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure
      (by rcases k with ⟨k, _⟩; cases k <;> norm_num [exposureClockRate])
  infer_instance

open Classical in
noncomputable def ClockObservation.split {D : ClockTest ι} (O : ClockObservation D) :
    (ι ⊕ ι → ℝ) ≃ᵐ (O.Revealed × (O.Coordinate → ℝ)) :=
  ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ⊕ ι ↦ ℝ) O.free).trans
    MeasurableEquiv.prodComm).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl O.Revealed)
        (MeasurableEquiv.piCongrLeft (fun _ : O.Coordinate ↦ ℝ) O.freeEquiv))

theorem ClockObservation.split_preserves [Fintype ι] {D : ClockTest ι} (O : ClockObservation D) :
    MeasurePreserving O.split (clockLaw ι) (O.revealedLaw.prod O.prior) := by
  classical
  let μ := Measure.pi fun i : {k : ι ⊕ ι // O.free k} ↦
    ProbabilityTheory.expMeasure (exposureClockRate i.val)
  let _ : ∀ i : {k : ι ⊕ ι // O.free k},
    IsProbabilityMeasure (ProbabilityTheory.expMeasure (exposureClockRate i.val)) :=
    fun i ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure
      (by rcases i with ⟨i, _⟩; cases i <;> norm_num [exposureClockRate])
  have hp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : O.Coordinate ↦ ℝ) O.freeEquiv) μ O.prior :=
    ⟨MeasurableEquiv.measurable _, O.prior_eq_reindexed⟩
  have hs : MeasurePreserving
      (Prod.swap : ( {k : ι ⊕ ι // O.free k} → ℝ) × O.Revealed → _)
      (μ.prod O.revealedLaw) (O.revealedLaw.prod μ) := Measure.measurePreserving_swap
  have hsp : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : ι ⊕ ι ↦ ℝ) O.free) (clockLaw ι) (μ.prod O.revealedLaw) := by
    convert clockLaw_split O.free using 2
    · dsimp only [μ]
      congr
      apply Subsingleton.elim
    · unfold ClockObservation.revealedLaw
      congr
  exact ((MeasurePreserving.id O.revealedLaw).prod hp).comp (hs.comp hsp)

/-- The mask event expressed in revealed/free product coordinates. -/
def ClockObservation.chartEvent {D : ClockTest ι} (O : ClockObservation D) :
    Set (O.Revealed × (O.Coordinate → ℝ)) :=
  O.split.symm ⁻¹' D.maskEvent O.alive O.active

theorem ClockObservation.measurableSet_chartEvent [Finite ι] {D : ClockTest ι}
    (O : ClockObservation D) (hstart : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    MeasurableSet O.chartEvent :=
  O.split.symm.measurable (D.measurableSet_maskEvent O.alive O.active hstart hmono hg hα)

def ClockObservation.revealedVector {D : ClockTest ι} (O : ClockObservation D) : O.Revealed :=
  fun k ↦ match k.val with
    | .inl i => O.lifetime i
    | .inr i => O.mark i

theorem ClockObservation.split_completed {D : ClockTest ι} (O : ClockObservation D)
    (v : O.Coordinate → ℝ) :
    O.split (fun k ↦ match k with
      | .inl i => O.fillLifetime v i
      | .inr i => O.fillMark v i) = (O.revealedVector, v) := by
  classical
  apply Prod.ext
  · funext k
    rcases k with ⟨k, hk⟩
    cases k with
    | inl i =>
      change O.fillLifetime v i = O.lifetime i
      exact dite_eq_right hk
    | inr i =>
      change O.fillMark v i = O.mark i
      exact dite_eq_right hk
  · funext k
    cases k with
    | inl i =>
      change O.fillLifetime v i = v (.inl i)
      exact dite_eq_left i.property
    | inr i =>
      change O.fillMark v i = v (.inr i)
      exact dite_eq_left i.property

/-- The section at a realized revealed vector is exactly the rectangle used
for the evolving clock proof. -/
theorem ClockObservation.chartSection_eq {D : ClockTest ι} (O : ClockObservation D) :
    revealSection O.chartEvent O.revealedVector = Set.pi Set.univ O.allowed := by
  ext v
  have hr := congrArg O.split.symm (O.split_completed v)
  rw [MeasurableEquiv.symm_apply_apply] at hr
  change O.split.symm (O.revealedVector, v) ∈ D.maskEvent O.alive O.active ↔ _
  rw [← hr, O.mem_rectangle_iff]
  change ((∀ i, Potential (O.fillLifetime v) D.time i ↔ i ∈ O.alive) ∧
      (∀ i, D.active (O.fillLifetime v) (O.fillMark v) i ↔ i ∈ O.active)) ↔ _
  constructor
  · rintro ⟨ha, hm⟩
    have hl (i : O.alive) : D.time < v (.inl i) := by
      have h := (ha i).mpr i.property
      simpa [Potential, ClockObservation.fillLifetime, i.property] using h
    exact ⟨fun _ ht i ↦ O.same_history v hl ht i, hm⟩
  · rintro ⟨hist, hm⟩
    exact ⟨fun i ↦ (hist _ le_rfl i).trans (O.alive_iff i).symm, hm⟩

/-- The actual clock product, restricted to a mask branch, has the same
law in split coordinates as the restricted revealed/free product. -/
theorem ClockObservation.chart_law [Fintype ι] {D : ClockTest ι} (O : ClockObservation D)
    (hstart : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    ((clockLaw ι).restrict (D.maskEvent O.alive O.active)).map O.split =
      (O.revealedLaw.prod O.prior).restrict O.chartEvent := by
  ext s hs
  rw [Measure.map_apply O.split.measurable hs, Measure.restrict_apply (O.split.measurable hs),
    ← O.split_preserves.map_eq, Measure.restrict_apply hs,
    Measure.map_apply O.split.measurable (hs.inter (O.measurableSet_chartEvent hstart hmono hg hα))]
  congr 1
  ext v
  simp [chartEvent]

/-- A realized mask and revealed clocks computed from the unconditioned
clock sample. The coordinates that are not revealed are used here only
to define the two finite masks. -/
noncomputable def ClockTest.observe [Fintype ι] (D : ClockTest ι)
    (v : ι ⊕ ι → ℝ) : ClockObservation D := by
  classical
  exact ⟨(fun i ↦ v (.inl i)), (fun i ↦ v (.inr i)),
    Finset.univ.filter (Potential (fun i ↦ v (.inl i)) D.time),
    Finset.univ.filter (D.active (fun i ↦ v (.inl i)) (fun i ↦ v (.inr i))),
    fun i ↦ by simp, fun i ↦ by simp⟩

theorem ClockTest.mem_maskEvent_iff_observe [Fintype ι] (D : ClockTest ι)
    (v : ι ⊕ ι → ℝ) (alive active : Finset ι) :
    v ∈ D.maskEvent alive active ↔
      (D.observe v).alive = alive ∧ (D.observe v).active = active := by
  simp only [maskEvent, Set.mem_ofPred_eq, Finset.ext_iff,
    (D.observe v).alive_iff, (D.observe v).active_iff]
  rfl

/-- The measurable kernel used on a branch of the random mask. It is a
probability measure almost surely for the law of the revealed vector
on that branch. -/
noncomputable def ClockObservation.sectionKernel {D : ClockTest ι} (O : ClockObservation D)
    (y : O.Revealed) : Measure (O.Coordinate → ℝ) :=
  ProbabilityTheory.cond O.prior (revealSection O.chartEvent y)

instance {D : ClockTest ι} (O : ClockObservation D) : IsProbabilityMeasure O.prior := by
  let _ : ∀ k : O.Coordinate,
    IsProbabilityMeasure (ProbabilityTheory.expMeasure (O.rate k)) :=
    fun k ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure
      (by cases k <;> norm_num [ClockObservation.rate])
  unfold ClockObservation.prior
  infer_instance

theorem ClockObservation.measurable_sectionKernel [Finite ι] {D : ClockTest ι}
    (O : ClockObservation D) (hstart : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) : Measurable O.sectionKernel :=
  measurable_cond_revealSection O.prior (O.measurableSet_chartEvent hstart hmono hg hα)

theorem ClockObservation.sectionKernel_revealedVector {D : ClockTest ι} (O : ClockObservation D) :
    O.sectionKernel O.revealedVector = O.posterior := by
  rw [sectionKernel, chartSection_eq, ClockObservation.posterior]

theorem ClockObservation.sectionKernel_probability_ae [Fintype ι] {D : ClockTest ι}
    (O : ClockObservation D) (hstart : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    ∀ᵐ y ∂(((clockLaw ι).restrict (D.maskEvent O.alive O.active)).map O.split).map Prod.fst,
      IsProbabilityMeasure (O.sectionKernel y) := by
  have hE := O.measurableSet_chartEvent hstart hmono hg hα
  rw [O.chart_law hstart hmono hg hα, revealSection_visible_marginal _ _ hE,
    ae_withDensity_iff (μ := O.revealedLaw)
      (f := fun y ↦ O.prior (revealSection O.chartEvent y))
      (measurable_measure_prodMk_left hE)]
  exact Filter.Eventually.of_forall fun y hy ↦ ProbabilityTheory.cond_isProbabilityMeasure hy

/-- The conditional law for the clock observation tested against every
measurable event of the sampled clocks. This identity is unnormalized
across a random-mask branch. The marginal is that of the actual prior
restricted to that mask, and the revealed values can have a continuous law. -/
theorem ClockObservation.sectionKernel_disintegration [Fintype ι] {D : ClockTest ι}
    (O : ClockObservation D) (hstart : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (B : Set (ι ⊕ ι → ℝ)) (hB : MeasurableSet B) :
    (clockLaw ι).restrict (D.maskEvent O.alive O.active) B =
      ∫⁻ y, O.sectionKernel y (revealSection (O.split.symm ⁻¹' B) y)
        ∂(((clockLaw ι).restrict (D.maskEvent O.alive O.active)).map O.split).map Prod.fst := by
  have hB' := O.split.symm.measurable hB
  have hE := O.measurableSet_chartEvent hstart hmono hg hα
  have hm := O.chart_law hstart hmono hg hα
  have hleft :
      ((clockLaw ι).restrict (D.maskEvent O.alive O.active)).map O.split (O.split.symm ⁻¹' B) =
        (clockLaw ι).restrict (D.maskEvent O.alive O.active) B := by
    rw [Measure.map_apply O.split.measurable hB', Set.preimage_preimage]
    simp
  rw [← hleft, hm]
  exact revealSection_disintegration _ _ hE hB'

/-- The mask charts exhaust the original law, with no conditioning on a
preselected mask. Thus the chartwise integral identities assemble by a
finite sum for any measurable test of the full sample. -/
theorem ClockTest.sum_mask_laws [Fintype ι] [DecidableEq ι] (D : ClockTest ι)
    (hstart : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (B : Set (ι ⊕ ι → ℝ)) (hB : MeasurableSet B) :
    clockLaw ι B = ∑ m : Finset ι × Finset ι, (clockLaw ι).restrict (D.maskEvent m.1 m.2) B := by
  classical
  let E (m : Finset ι × Finset ι) := B ∩ D.maskEvent m.1 m.2
  have hunion : (⋃ m, E m) = B := by
    ext v
    simp only [Set.mem_iUnion, E, Set.mem_inter_iff]
    constructor
    · rintro ⟨_, hv, _⟩
      exact hv
    · intro hv
      exact ⟨((D.observe v).alive, (D.observe v).active), hv,
        (D.mem_maskEvent_iff_observe v _ _).mpr ⟨rfl, rfl⟩⟩
  have hdisj : Pairwise (fun a b ↦ Disjoint (E a) (E b)) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun v hA hB ↦ hab ?_
    exact Prod.ext
      (((D.mem_maskEvent_iff_observe v _ _).mp hA.2).1.symm.trans
        ((D.mem_maskEvent_iff_observe v _ _).mp hB.2).1)
      (((D.mem_maskEvent_iff_observe v _ _).mp hA.2).2.symm.trans
        ((D.mem_maskEvent_iff_observe v _ _).mp hB.2).2)
  simp_rw [Measure.restrict_apply hB]
  change clockLaw ι B = ∑ m, clockLaw ι (E m)
  rw [← hunion, measure_iUnion hdisj
    (fun m ↦ hB.inter (D.measurableSet_maskEvent m.1 m.2 hstart hmono hg hα)), tsum_fintype]

/-- The same observed-clock disintegration on any physical and nomination
atom of the actual finite exposure law. This retains its sampled iid and
conditional nomination mass in front of the clock integral. -/
theorem finiteExposureLaw_clock_disintegration [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (x : sites → Pairing) (nom : ι → Option Vertex) {D : ClockTest ι}
    (O : ClockObservation D)
    (hstart : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (B : Set (ι ⊕ ι → ℝ)) (hB : MeasurableSet B) :
    finiteExposureLaw sites exterior tile q hq c hcap
        ({x} ×ˢ ({nom} ×ˢ (B ∩ D.maskEvent O.alive O.active))) =
      iidLaw q hq (patternCylinder sites (fill sites exterior x)) *
        (∏ i, (tile i).mass q c (fill sites exterior x) (nom i)) *
        (∫⁻ y, O.sectionKernel y (revealSection (O.split.symm ⁻¹' B) y)
          ∂(((clockLaw ι).restrict (D.maskEvent O.alive O.active)).map O.split).map Prod.fst) := by
  rw [finiteExposureLaw_atom_clock _ _ _ _ _ _ _ _ _ _
    (hB.inter (D.measurableSet_maskEvent O.alive O.active hstart hmono hg hα)),
    ← Measure.restrict_apply hB,
    O.sectionKernel_disintegration hstart hmono hg hα B hB]

end ClockMasks
end Lorentz.Exposure

