module

public import Lorentz.Exposure
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

namespace Lorentz.Exposure

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Conditioning a finite product on a measurable rectangle commutes with
taking the product of coordinatewise conditioned laws. -/
theorem cond_pi_rectangle {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (s : ι → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    ProbabilityTheory.cond (Measure.pi μ) (Set.pi Set.univ s) = Measure.pi (fun i ↦ ProbabilityTheory.cond (μ i) (s i)) := by
  apply Eq.symm
  apply Measure.pi_eq
  intro t ht
  rw [cond_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib, Measure.pi_pi,
    Measure.pi_pi]
  simp_rw [cond_apply (hs _)]
  rw [Finset.prod_mul_distrib, ENNReal.prod_inv_distrib]
  intro i _ j _ _
  exact Or.inr (measure_ne_top _ _)

/-- Fixed physical input to the exposure test, with the two clocks supplied
separately. -/
structure ClockTest (ι : Type*) where
  distance : ι → ι → ℝ
  threshold : ℝ → ℝ
  start : ℝ
  time : ℝ
  alpha : ℝ
  nomination : ι → Option Vertex
  field : Config
  inside : Set Vertex

def ClockTest.active {ι : Type*} (D : ClockTest ι) (lifetime mark : ι → ℝ) (i : ι) : Prop :=
  SampledActive lifetime D.distance D.threshold mark D.start D.time D.alpha
    D.nomination D.field D.inside i

/-- The observation stores the past of the lifetime clocks and the auxiliary
clocks that have already been revealed. A representative lifetime for an
alive site can be any value exceeding the observation time. -/
structure ClockObservation {ι : Type*} (D : ClockTest ι) where
  lifetime : ι → ℝ
  mark : ι → ℝ
  alive : Finset ι
  active : Finset ι
  alive_iff : ∀ i, i ∈ alive ↔ Potential lifetime D.time i
  active_iff : ∀ i, i ∈ active ↔ D.active lifetime mark i

abbrev ClockObservation.Coordinate {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) := O.alive ⊕ O.active

def exposureClockRate {ι : Type*} : ι ⊕ ι → ℝ
  | .inl _ => 1
  | .inr _ => 4000

/-- Rates depend only on which of the two clocks the coordinate represents. -/
def ClockObservation.rate {ι : Type*} {D : ClockTest ι} (O : ClockObservation D) :
    O.Coordinate → ℝ
  | .inl _ => 1
  | .inr _ => 4000

open Classical in
noncomputable def ClockObservation.fillLifetime {ι : Type*} {D : ClockTest ι} (O : ClockObservation D)
    (v : O.Coordinate → ℝ) (i : ι) : ℝ :=
  if h : i ∈ O.alive then v (.inl ⟨i, h⟩) else O.lifetime i

open Classical in
noncomputable def ClockObservation.fillMark {ι : Type*} {D : ClockTest ι} (O : ClockObservation D)
    (v : O.Coordinate → ℝ) (i : ι) : ℝ :=
  if h : i ∈ O.active then v (.inr ⟨i, h⟩) else O.mark i

theorem ClockTest.active_congr_history {ι : Type*} (D : ClockTest ι)
    {lifetime lifetime' mark mark' : ι → ℝ} {i : ι}
    (h : ∀ t ≤ D.time, ∀ j, Potential lifetime t j ↔ Potential lifetime' t j)
    (hz : mark i = mark' i) :
    D.active lifetime mark i ↔ D.active lifetime' mark' i := by
  have he : Eligible lifetime D.distance D.threshold mark D.start D.time i ↔
      Eligible lifetime' D.distance D.threshold mark' D.start D.time i := by
    unfold Eligible
    constructor <;> intro hA
    · exact ⟨(h D.time le_rfl _).mp hA.1, fun t ht j hj hp ↦ by
        rw [← hz]
        exact hA.2 t ht j hj ((h t ht.2 j).mpr hp)⟩
    · exact ⟨(h D.time le_rfl _).mpr hA.1, fun t ht j hj hp ↦ by
        rw [hz]
        exact hA.2 t ht j hj ((h t ht.2 j).mp hp)⟩
  unfold active SampledActive
  rw [he, hz]

theorem ClockObservation.same_history {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (v : O.Coordinate → ℝ)
    (h : ∀ i : O.alive, D.time < v (.inl i))
    {t : ℝ} (ht : t ≤ D.time) (i : ι) :
    Potential (O.fillLifetime v) t i ↔ Potential O.lifetime t i := by
  unfold Potential fillLifetime
  by_cases hi : i ∈ O.alive
  · rw [dite_eq_left hi]
    exact iff_of_true (ht.trans_lt (h ⟨i, hi⟩)) (ht.trans_lt ((O.alive_iff i).mp hi))
  · simp [hi]

/-- The allowed values at a free coordinate. An alive lifetime must exceed
the observation time. An unrevealed auxiliary clock must pass the entire
separation history and the short-return test at its own nominee. -/
def ClockObservation.allowed {ι : Type*} {D : ClockTest ι} (O : ClockObservation D) :
    O.Coordinate → Set ℝ
  | .inl _ => Set.Ioi D.time
  | .inr i => {z | D.active O.lifetime (fun _ ↦ z) i}

/-- With the revealed clocks fixed, preserving the observed history and
active set is exactly a product event on the unrevealed coordinates. -/
theorem ClockObservation.mem_rectangle_iff {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (v : O.Coordinate → ℝ) :
    v ∈ Set.pi Set.univ O.allowed ↔
      (∀ t ≤ D.time, ∀ i, Potential (O.fillLifetime v) t i ↔ Potential O.lifetime t i) ∧
      (∀ i, D.active (O.fillLifetime v) (O.fillMark v) i ↔ i ∈ O.active) := by
  have local_iff (hl : ∀ i : O.alive, D.time < v (.inl i)) (i : O.active) :
      D.active (O.fillLifetime v) (O.fillMark v) i ↔
        D.active O.lifetime (fun _ ↦ v (.inr i)) i :=
    D.active_congr_history (fun _ ht j ↦ O.same_history v hl ht j)
      (by simp [fillMark, i.property])
  constructor
  · intro hr
    have hl : ∀ i : O.alive, D.time < v (.inl i) := fun i ↦ hr (.inl i) (Set.mem_univ _)
    refine ⟨fun _ ht i ↦ O.same_history v hl ht i, fun i ↦ ?_⟩
    by_cases hi : i ∈ O.active
    · exact iff_of_true ((local_iff hl ⟨i, hi⟩).mpr (hr (.inr ⟨i, hi⟩) (Set.mem_univ _))) hi
    · rw [D.active_congr_history (fun _ ht j ↦ O.same_history v hl ht j)
        (show O.fillMark v i = O.mark i by simp [fillMark, hi]), ← O.active_iff]
  · rintro ⟨hist, act⟩ x _
    have hl (i : O.alive) : D.time < v (.inl i) := by
      have h := (hist D.time le_rfl i).mpr ((O.alive_iff i).mp i.property)
      simpa [Potential, fillLifetime, i.property] using h
    cases x with
    | inl i => exact hl i
    | inr i => exact (local_iff hl i).mp ((act i).mpr i.property)

theorem ClockTest.active_mono_mark {ι : Type*} (D : ClockTest ι)
    (lifetime : ι → ℝ) (i : ι) {z z' : ℝ} (hz : z ≤ z')
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t)
    (hgNow : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (hactive : D.active lifetime (fun _ ↦ z) i) :
    D.active lifetime (fun _ ↦ z') i := by
  have he : Real.exp (-z') ≤ Real.exp (-z) := Real.exp_le_exp.mpr (neg_le_neg hz)
  obtain ⟨⟨hl, hsep⟩, x, hx, hn, hr⟩ := hactive
  refine ⟨⟨hl, fun t ht j hj hp ↦ ?_⟩, x, hx, hn, fun h ↦ hr ?_⟩
  · exact (mul_le_mul_of_nonneg_left he (hg t ht)).trans_lt (hsep t ht j hj hp)
  · apply h.mono (fun _ hy ↦ hy)
    intro trace ht e hE f hF u hu v hv
    exact (ht e hE f hF u hu v hv).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hgNow) hα)

theorem ClockObservation.measurableSet_allowed {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t)
    (hgNow : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) (k : O.Coordinate) :
    MeasurableSet (O.allowed k) := by
  cases k with
  | inl _ => exact measurableSet_Ioi
  | inr i =>
    apply Set.OrdConnected.measurableSet
    refine ⟨fun a ha b _ c hc ↦ ?_⟩
    exact D.active_mono_mark O.lifetime i hc.1 hg hgNow hα ha

noncomputable def ClockObservation.prior {ι : Type*} {D : ClockTest ι} (O : ClockObservation D) :
    Measure (O.Coordinate → ℝ) :=
  Measure.pi fun k ↦ expMeasure (O.rate k)

/-- Conditional clock law on the actual active-set and lifetime-history
fiber, with revealed coordinates fixed. -/
theorem ClockObservation.conditional_product {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t)
    (hgNow : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    ProbabilityTheory.cond O.prior {v |
      (∀ t ≤ D.time, ∀ i, Potential (O.fillLifetime v) t i ↔ Potential O.lifetime t i) ∧
      (∀ i, D.active (O.fillLifetime v) (O.fillMark v) i ↔ i ∈ O.active)} =
      Measure.pi (fun k ↦ ProbabilityTheory.cond (expMeasure (O.rate k)) (O.allowed k)) := by
  have hs : {v | (∀ t ≤ D.time, ∀ i, Potential (O.fillLifetime v) t i ↔
      Potential O.lifetime t i) ∧
      (∀ i, D.active (O.fillLifetime v) (O.fillMark v) i ↔ i ∈ O.active)} =
      Set.pi Set.univ O.allowed := Set.ext fun v ↦ (O.mem_rectangle_iff v).symm
  rw [hs, prior]
  let _ : ∀ i, IsProbabilityMeasure (expMeasure (O.rate i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (by cases i <;> norm_num [rate])
  exact cond_pi_rectangle _ _ (O.measurableSet_allowed hg hgNow hα)

/-- The lower endpoint of the allowed auxiliary values on the support of
the exponential clock. The history may or may not include this endpoint. -/
noncomputable def ClockObservation.auxLower {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (i : O.active) : ℝ :=
  sInf (O.allowed (.inr i) ∩ Set.Ici (0 : ℝ))

theorem ClockObservation.aux_exists {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (i : O.active)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t)
    (hgNow : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    (O.allowed (.inr i) ∩ Set.Ici (0 : ℝ)).Nonempty := by
  have ha := (O.active_iff i).mp i.property
  have h : D.active O.lifetime (fun _ ↦ O.mark i) i :=
    (D.active_congr_history (fun _ _ _ ↦ Iff.rfl) rfl).mp ha
  exact ⟨max 0 (O.mark i), D.active_mono_mark O.lifetime i (le_max_right _ _) hg hgNow hα h,
    le_max_left _ _⟩

theorem ClockObservation.auxLower_nonneg {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (i : O.active)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t)
    (hgNow : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    0 ≤ O.auxLower i :=
  le_csInf (O.aux_exists i hg hgNow hα) fun _ hy ↦ hy.2

theorem ClockObservation.allowed_of_auxLower_lt {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (i : O.active) {z : ℝ}
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t)
    (hgNow : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (hz : O.auxLower i < z) : z ∈ O.allowed (.inr i) := by
  obtain ⟨y, hy, hyz⟩ := exists_lt_of_csInf_lt (O.aux_exists i hg hgNow hα) hz
  exact D.active_mono_mark O.lifetime i hyz.le hg hgNow hα hy.1

private theorem expMeasure_ae_nonneg (r : ℝ) : ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
  rw [ae_iff]
  simp only [not_le]
  change expMeasure r (Set.Iio 0) = 0
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

private theorem expMeasure_ae_ne (r b : ℝ) : ∀ᵐ x ∂expMeasure r, x ≠ b := by
  rw [ae_iff]
  simp [expMeasure, gammaMeasure, withDensity_apply _ (measurableSet_singleton b)]

theorem ClockObservation.allowed_ae_eq_Ioi {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (i : O.active)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t)
    (hgNow : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    O.allowed (.inr i) =ᵐ[expMeasure 4000] Set.Ioi (O.auxLower i) := by
  filter_upwards [expMeasure_ae_nonneg 4000, expMeasure_ae_ne 4000 (O.auxLower i)]
    with z hz hn
  change (z ∈ O.allowed (.inr i)) = (O.auxLower i < z)
  apply propext
  refine ⟨fun h ↦ lt_of_le_of_ne (csInf_le ?_ ⟨h, hz⟩) hn.symm,
    O.allowed_of_auxLower_lt i hg hgNow hα⟩
  exact ⟨0, fun _ hy ↦ hy.2⟩

def ClockTest.atTime {ι : Type*} (D : ClockTest ι) (t : ℝ) : ClockTest ι :=
  {D with time := t}

/-- With a remaining margin of h/2, neither the separation test nor
the return test can reject by time s+h. Competitors still present at a
later test time were already present at s. -/
theorem ClockTest.active_delay {ι : Type*} (D : ClockTest ι)
    (lifetime mark : ι → ℝ) (i : ι) {h : ℝ} (hh : 0 ≤ h) (hStart : D.start ≤ D.time)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t)
    (hα : 0 ≤ D.alpha)
    (hgrowth : ∀ t ∈ Set.Icc D.time (D.time + h), D.threshold t ≤
      D.threshold D.time * Real.exp ((t - D.time) / 2))
    (hnow : D.active lifetime (fun _ ↦ mark i - h / 2) i)
    (hlife : D.time + h < lifetime i) :
    (D.atTime (D.time + h)).active lifetime mark i := by
  have hgNow := hg D.time ⟨hStart, le_rfl⟩
  have hscale (t : ℝ) (ht : t ∈ Set.Icc D.time (D.time + h)) :
      D.threshold t * Real.exp (-(mark i)) ≤
        D.threshold D.time * Real.exp (-(mark i - h / 2)) := by
    calc
      _ ≤ (D.threshold D.time * Real.exp ((t - D.time) / 2)) * Real.exp (-(mark i)) :=
        mul_le_mul_of_nonneg_right (hgrowth t ht) (Real.exp_nonneg _)
      _ = D.threshold D.time * Real.exp ((t - D.time) / 2 - mark i) := by
        simp only [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) hgNow
  obtain ⟨⟨_, hsep⟩, x, hx, hnom, hret⟩ := hnow
  refine ⟨⟨hlife, fun t ht j hj hp ↦ ?_⟩, x, hx, hnom, fun hr ↦ hret ?_⟩
  · by_cases hts : t ≤ D.time
    · have hmem : t ∈ Set.Icc D.start D.time := ⟨ht.1, hts⟩
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (hg t hmem)).trans_lt
        (hsep t hmem j hj hp)
    · have hts' : D.time ≤ t := le_of_not_ge hts
      exact (hscale t ⟨hts', ht.2⟩).trans_lt
        (hsep D.time ⟨hStart, le_rfl⟩ j hj (hts'.trans_lt hp))
  · apply hr.mono (fun _ hy ↦ hy)
    intro a ha e he f hf u hu v hv
    exact (ha e he f hf u hu v hv).trans
      (mul_le_mul_of_nonneg_left (hscale (D.time + h) ⟨by linarith, le_rfl⟩) hα)

theorem ClockObservation.removal_dominated {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (v : O.Coordinate → ℝ) (i : O.active)
    (halive : ∀ j : O.alive, D.time < v (.inl j))
    {h : ℝ} (hh : 0 ≤ h) (hStart : D.start ≤ D.time)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t) (hα : 0 ≤ D.alpha)
    (hgrowth : ∀ t ∈ Set.Icc D.time (D.time + h), D.threshold t ≤
      D.threshold D.time * Real.exp ((t - D.time) / 2))
    (hremove : ¬(D.atTime (D.time + h)).active (O.fillLifetime v) (O.fillMark v) i) :
    O.fillLifetime v i ≤ D.time + h ∨ v (.inr i) ≤ O.auxLower i + h / 2 := by
  by_contra! hnone
  apply hremove
  apply D.active_delay _ _ _ hh hStart hg hα hgrowth _ hnone.1
  apply (D.active_congr_history (fun _ ht j ↦ (O.same_history v halive ht j).symm) rfl).mp
  have hm : O.fillMark v i = v (.inr i) := by simp [fillMark, i.property]
  rw [hm]
  exact O.allowed_of_auxLower_lt i hg (hg _ ⟨hStart, le_rfl⟩) hα (by linarith [hnone.2])

noncomputable def ClockObservation.lower {ι : Type*} {D : ClockTest ι} (O : ClockObservation D) :
    O.Coordinate → ℝ
  | .inl _ => D.time
  | .inr i => O.auxLower i

noncomputable def ClockObservation.posterior {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) : Measure (O.Coordinate → ℝ) :=
  ProbabilityTheory.cond O.prior (Set.pi Set.univ O.allowed)

instance {ι : Type*} {D : ClockTest ι} (O : ClockObservation D) :
    IsFiniteMeasure O.posterior := by
  unfold ClockObservation.posterior
  infer_instance

theorem ClockObservation.posterior_eq_truncated {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t)
    (hgNow : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    O.posterior = Measure.pi (fun k ↦ ProbabilityTheory.cond (expMeasure (O.rate k)) (Set.Ioi (O.lower k))) := by
  let _ : ∀ i, IsProbabilityMeasure (expMeasure (O.rate i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (by cases i <;> norm_num [rate])
  rw [posterior, prior, cond_pi_rectangle _ _ (O.measurableSet_allowed hg hgNow hα)]
  congr 1
  funext k
  cases k with
  | inl _ => rfl
  | inr i =>
    have ha := O.allowed_ae_eq_Ioi i hg hgNow hα
    unfold ProbabilityTheory.cond
    change ((expMeasure 4000) (O.allowed (.inr i)))⁻¹ •
        (expMeasure 4000).restrict (O.allowed (.inr i)) =
      ((expMeasure 4000) (Set.Ioi (O.auxLower i)))⁻¹ •
        (expMeasure 4000).restrict (Set.Ioi (O.auxLower i))
    rw [measure_congr ha, Measure.restrict_congr_set ha]

private theorem expMeasure_cond_Ioi_probability {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) :
    IsProbabilityMeasure (ProbabilityTheory.cond (expMeasure r) (Set.Ioi b)) := by
  let _ := isProbabilityMeasure_expMeasure hr
  apply cond_isProbabilityMeasure
  intro h
  have hzero : (expMeasure r).real (Set.Ioi b) = 0 := by simp [Measure.real, h]
  rw [expMeasure_tail hr hb] at hzero
  exact Real.exp_ne_zero _ hzero

theorem expMeasure_cond_Ioc_real {r b h : ℝ} (hr : 0 < r) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    (ProbabilityTheory.cond (expMeasure r) (Set.Ioi b)).real (Set.Ioc b (b + h)) = 1 - Real.exp (-(r * h)) := by
  rw [Measure.real, cond_apply' measurableSet_Ioc,
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simpa only [Measure.real, div_eq_inv_mul] using expMeasure_conditional_ring hr hb hh

/-- Any selected combination of near-ring events on the unrevealed clocks
has the product of its one-coordinate probabilities. -/
theorem ClockObservation.posterior_ring_product {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (hTime : 0 ≤ D.time)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t)
    (hgNow : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (coords : Finset O.Coordinate) (window : O.Coordinate → ℝ) (hw : ∀ k, 0 ≤ window k) :
    O.posterior.real ((↑coords : Set O.Coordinate).pi
      (fun k ↦ Set.Ioc (O.lower k) (O.lower k + window k))) =
      ∏ k ∈ coords, (1 - Real.exp (-(O.rate k * window k))) := by
  have hr (k : O.Coordinate) : 0 < O.rate k := by cases k <;> norm_num [rate]
  have hb (k : O.Coordinate) : 0 ≤ O.lower k := by
    cases k with
    | inl _ => exact hTime
    | inr i => exact O.auxLower_nonneg i hg hgNow hα
  let _ : ∀ k, IsProbabilityMeasure (ProbabilityTheory.cond (expMeasure (O.rate k)) (Set.Ioi (O.lower k))) :=
    fun k ↦ expMeasure_cond_Ioi_probability (hr k) (hb k)
  rw [O.posterior_eq_truncated hg hgNow hα, Measure.real, Measure.pi_pi_finset, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ expMeasure_cond_Ioc_real (hr k) (hb k) (hw k)

theorem ClockObservation.posterior_ae_above {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t)
    (hgNow : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    ∀ᵐ v ∂O.posterior, ∀ k, O.lower k < v k := by
  let _ : ∀ i, IsProbabilityMeasure (expMeasure (O.rate i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (by cases i <;> norm_num [rate])
  rw [O.posterior_eq_truncated hg hgNow hα,
    ← cond_pi_rectangle _ _ (fun _ ↦ measurableSet_Ioi)]
  exact ae_cond_of_forall_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
    (fun _ hv k ↦ hv k (Set.mem_univ k))

/-- Each active center is alive at observation time. -/
def ClockObservation.activeToAlive {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (i : O.active) : O.alive :=
  ⟨i, (O.alive_iff i).mpr ((O.active_iff i).mp i.property).1.1⟩

def ClockObservation.lifeCoordinate {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (i : O.active) : O.Coordinate := .inl (O.activeToAlive i)

def ClockObservation.auxCoordinate {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (i : O.active) : O.Coordinate := .inr i

noncomputable def ClockObservation.removalWindows {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (h : ℝ) : O.Coordinate → ℝ
  | .inl _ => h
  | .inr _ => h / 2

def ClockObservation.nearRing {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (h : ℝ) (k : O.Coordinate) : Set (O.Coordinate → ℝ) :=
  {v | v k ∈ Set.Ioc (O.lower k) (O.lower k + O.removalWindows h k)}

def ClockObservation.removed {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (h : ℝ) (i : O.active) : Set (O.Coordinate → ℝ) :=
  {v | ¬(D.atTime (D.time + h)).active (O.fillLifetime v) (O.fillMark v) i}

theorem ClockObservation.removed_ae_subset {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (i : O.active)
    {h : ℝ} (hh : 0 ≤ h) (hStart : D.start ≤ D.time)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t) (hα : 0 ≤ D.alpha)
    (hgrowth : ∀ t ∈ Set.Icc D.time (D.time + h), D.threshold t ≤
      D.threshold D.time * Real.exp ((t - D.time) / 2)) :
    O.removed h i ≤ᵐ[O.posterior]
      O.nearRing h (O.lifeCoordinate i) ∪ O.nearRing h (O.auxCoordinate i) := by
  filter_upwards [O.posterior_ae_above hg (hg _ ⟨hStart, le_rfl⟩) hα] with v hv hremove
  have hl : ∀ j : O.alive, D.time < v (.inl j) := fun j ↦ hv (.inl j)
  have h := O.removal_dominated v i hl hh hStart hg hα hgrowth hremove
  rcases h with h | h
  · left
    have hi : (i : ι) ∈ O.alive := (O.activeToAlive i).property
    rw [fillLifetime, dite_eq_left hi] at h
    exact ⟨hv (O.lifeCoordinate i), h⟩
  · exact Or.inr ⟨hv (O.auxCoordinate i), h⟩

noncomputable def ClockObservation.ringMass {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (h : ℝ) (k : O.Coordinate) : ℝ :=
  1 - Real.exp (-(O.rate k * O.removalWindows h k))

theorem ClockObservation.nearRing_real {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (hTime : 0 ≤ D.time)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t)
    (hgNow : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    {h : ℝ} (hh : 0 ≤ h) (k : O.Coordinate) :
    O.posterior.real (O.nearRing h k) = O.ringMass h k := by
  classical
  have hs : O.nearRing h k = (↑({k} : Finset O.Coordinate) : Set O.Coordinate).pi
      (fun j ↦ Set.Ioc (O.lower j) (O.lower j + O.removalWindows h j)) := by
    ext v
    simp [nearRing]
  rw [hs, O.posterior_ring_product hTime hg hgNow hα _ _]
  · rw [Finset.prod_singleton, ringMass]
  · intro j
    cases j <;> simp [removalWindows, hh, div_nonneg hh]

theorem ClockObservation.nearRing_inter_real {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (hTime : 0 ≤ D.time)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t)
    (hgNow : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    {h : ℝ} (hh : 0 ≤ h) {k l : O.Coordinate} (hkl : k ≠ l) :
    O.posterior.real (O.nearRing h k ∩ O.nearRing h l) =
      O.ringMass h k * O.ringMass h l := by
  classical
  have hs : O.nearRing h k ∩ O.nearRing h l =
      (↑({k, l} : Finset O.Coordinate) : Set O.Coordinate).pi
        (fun j ↦ Set.Ioc (O.lower j) (O.lower j + O.removalWindows h j)) := by
    ext v
    simp only [nearRing, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hv j hj ↦ hj.elim (fun h ↦ h ▸ hv.1) (fun h ↦ h ▸ hv.2),
      fun hv ↦ ⟨hv k (Or.inl rfl), hv l (Or.inr rfl)⟩⟩
  rw [hs, O.posterior_ring_product hTime hg hgNow hα _ _]
  · simp [ringMass, hkl]
  · intro j
    cases j <;> simp [removalWindows, hh, div_nonneg hh]

theorem ClockObservation.removal_probability_le {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (i : O.active)
    {h : ℝ} (hh : 0 ≤ h) (hTime : 0 ≤ D.time) (hStart : D.start ≤ D.time)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t) (hα : 0 ≤ D.alpha)
    (hgrowth : ∀ t ∈ Set.Icc D.time (D.time + h), D.threshold t ≤
      D.threshold D.time * Real.exp ((t - D.time) / 2)) :
    O.posterior.real (O.removed h i) ≤ 2001 * h := by
  let hgNow := hg D.time ⟨hStart, le_rfl⟩
  have hsub := O.removed_ae_subset i hh hStart hg hα hgrowth
  calc
    _ ≤ O.posterior.real (O.nearRing h (O.lifeCoordinate i) ∪ O.nearRing h (O.auxCoordinate i)) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ O.posterior.real (O.nearRing h (O.lifeCoordinate i)) +
        O.posterior.real (O.nearRing h (O.auxCoordinate i)) := measureReal_union_le _ _
    _ ≤ _ := by
      rw [O.nearRing_real hTime hg hgNow hα hh, O.nearRing_real hTime hg hgNow hα hh]
      simpa [ringMass, rate, lifeCoordinate, auxCoordinate, removalWindows] using
        removal_probability_bound h

theorem ClockObservation.double_removal_probability_le {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) {i j : O.active} (hij : i ≠ j)
    {h : ℝ} (hh : 0 ≤ h) (hTime : 0 ≤ D.time) (hStart : D.start ≤ D.time)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t) (hα : 0 ≤ D.alpha)
    (hgrowth : ∀ t ∈ Set.Icc D.time (D.time + h), D.threshold t ≤
      D.threshold D.time * Real.exp ((t - D.time) / 2)) :
    O.posterior.real (O.removed h i ∩ O.removed h j) ≤ (2001 * h) ^ 2 := by
  let a := O.lifeCoordinate i
  let b := O.auxCoordinate i
  let c := O.lifeCoordinate j
  let d := O.auxCoordinate j
  let μ := O.posterior
  let _ : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure O.posterior)
  let E := O.nearRing h
  let p := O.ringMass h
  have hac : a ≠ c := by
    intro e
    have he : O.activeToAlive i = O.activeToAlive j := Sum.inl.inj e
    exact hij (Subtype.ext (congrArg (fun x : O.alive ↦ (x : ι)) he))
  have had : a ≠ d := Sum.inl_ne_inr
  have hbc : b ≠ c := Sum.inr_ne_inl
  have hbd : b ≠ d := fun e ↦ hij (Sum.inr.inj e)
  let hgNow := hg D.time ⟨hStart, le_rfl⟩
  have hsub : O.removed h i ∩ O.removed h j ≤ᵐ[μ] (E a ∪ E b) ∩ (E c ∪ E d) := by
    filter_upwards [O.removed_ae_subset i hh hStart hg hα hgrowth,
      O.removed_ae_subset j hh hStart hg hα hgrowth] with v hi hj hboth
    exact ⟨hi hboth.1, hj hboth.2⟩
  have hlocal : ∀ {k l : O.Coordinate}, k ≠ l → μ.real (E k ∩ E l) = p k * p l :=
    fun hkl ↦ O.nearRing_inter_real hTime hg hgNow hα hh hkl
  have hbound (k : O.active) :
      p (O.lifeCoordinate k) + p (O.auxCoordinate k) ≤ 2001 * h := by
    simpa [p, ringMass, rate, lifeCoordinate, auxCoordinate, removalWindows] using
      removal_probability_bound h
  have hnonneg : 0 ≤ p c + p d := by
    have hl : 0 ≤ 1 - Real.exp (-h) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh))
    have hz : 0 ≤ 1 - Real.exp (-(4000 * (h / 2))) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    simpa [c, d, p, ringMass, rate, lifeCoordinate, auxCoordinate, removalWindows] using
      add_nonneg hl hz
  calc
    _ ≤ μ.real ((E a ∪ E b) ∩ (E c ∪ E d)) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ (μ.real (E a ∩ E c) + μ.real (E a ∩ E d)) +
        (μ.real (E b ∩ E c) + μ.real (E b ∩ E d)) := by
      rw [Set.union_inter_distrib_right, Set.inter_union_distrib_left, Set.inter_union_distrib_left]
      exact (measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))
    _ = (p a + p b) * (p c + p d) := by
      rw [hlocal hac, hlocal had, hlocal hbc, hlocal hbd]
      ring
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul (hbound i) (hbound j) hnonneg (by positivity)

/-- An unrevealed mark's full allowed interval is the same for every
hidden physical filling. The claim is at the level of sets, prior to
forgetting the boundary point of a truncated exponential law. -/
theorem ClockObservation.allowed_aux_field_fill {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (i : O.active) (center : ι → Point)
    (hdist : D.distance = fun a b ↦ dist (center a) (center b))
    (hidden : Finset Vertex) (p : (x : hidden) → Pairing) {d : ℝ}
    (hStart : D.start ≤ D.time) (hd : 1 ≤ d) (hα : D.alpha ≤ 1 / 4)
    (hg : 0 ≤ D.threshold D.time)
    (hspacing : ∀ a b, a ≠ b → 20 * d ≤ dist (center a) (center b))
    (hnear : ∀ a x, D.nomination a = some x → dist (center a) x.toPoint ≤ d)
    (hhidden : ∀ y ∈ hidden, ∃ a, Potential O.lifetime D.time a ∧ D.nomination a = some y) :
    {z | ({ D with field := fill hidden D.field p } : ClockTest ι).active
        O.lifetime (fun _ ↦ z) i} = O.allowed (.inr i) := by
  ext z
  change SampledActive O.lifetime D.distance D.threshold (fun _ ↦ z)
      D.start D.time D.alpha D.nomination (fill hidden D.field p) D.inside i ↔
    SampledActive O.lifetime D.distance D.threshold (fun _ ↦ z)
      D.start D.time D.alpha D.nomination D.field D.inside i
  rw [hdist]
  exact sampledActive_fill_iff_of_spacing center O.lifetime D.threshold _ hStart hd hα hg
    D.nomination D.field D.inside hidden p i hspacing hnear hhidden

/-- When the other hidden nominees are still potential, the candidate's
removal by the end of the interval is independent of the hidden filling.
If its own lifetime ends, both tests reject before inspecting pairings. -/
theorem ClockObservation.removed_field_fill_of_no_peer_ring {ι : Type*}
    {D : ClockTest ι} (O : ClockObservation D) (v : O.Coordinate → ℝ) (i : O.active)
    (center : ι → Point) (hdist : D.distance = fun a b ↦ dist (center a) (center b))
    (hidden : Finset Vertex) (p : (x : hidden) → Pairing) {h d : ℝ}
    (hStart : D.start ≤ D.time + h) (hd : 1 ≤ d) (hα : D.alpha ≤ 1 / 4)
    (hg : 0 ≤ D.threshold (D.time + h))
    (hspacing : ∀ a b, a ≠ b → 20 * d ≤ dist (center a) (center b))
    (hnear : ∀ a x, D.nomination a = some x → dist (center a) x.toPoint ≤ d)
    (hhidden : ∀ y ∈ hidden, ∃ a, D.nomination a = some y ∧
      (a ≠ (i : ι) → Potential (O.fillLifetime v) (D.time + h) a)) :
    (¬(({ D.atTime (D.time + h) with field := fill hidden D.field p } : ClockTest ι).active
      (O.fillLifetime v) (O.fillMark v) i)) ↔ v ∈ O.removed h i := by
  change (¬ SampledActive (O.fillLifetime v) D.distance D.threshold (O.fillMark v)
        D.start (D.time + h) D.alpha D.nomination (fill hidden D.field p) D.inside i) ↔
      ¬ SampledActive (O.fillLifetime v) D.distance D.threshold (O.fillMark v)
        D.start (D.time + h) D.alpha D.nomination D.field D.inside i
  by_cases hi : Potential (O.fillLifetime v) (D.time + h) i
  · apply not_congr
    rw [hdist]
    apply sampledActive_fill_iff_of_spacing center (O.fillLifetime v) D.threshold (O.fillMark v)
      hStart hd hα hg D.nomination D.field D.inside hidden p i hspacing hnear
    intro y hy
    obtain ⟨a, hnom, hstay⟩ := hhidden y hy
    by_cases he : a = (i : ι)
    · subst a
      exact ⟨i, hi, hnom⟩
    · exact ⟨a, hstay he, hnom⟩
  · exact iff_of_true (fun a ↦ hi a.1.1) (fun a ↦ hi a.1.1)

/-- Excluding a lifetime ring at another potential center costs only
a quadratic error jointly with the candidate's removal. The peer need
not have an active nomination. -/
theorem ClockObservation.removal_inter_peerRing_le {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (i : O.active) (j : O.alive) (hij : (j : ι) ≠ i)
    {h : ℝ} (hh : 0 ≤ h) (hTime : 0 ≤ D.time) (hStart : D.start ≤ D.time)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t) (hα : 0 ≤ D.alpha)
    (hgrowth : ∀ t ∈ Set.Icc D.time (D.time + h), D.threshold t ≤
      D.threshold D.time * Real.exp ((t - D.time) / 2)) :
    O.posterior.real (O.removed h i ∩ O.nearRing h (.inl j)) ≤ (2001 * h) * h := by
  let a := O.lifeCoordinate i
  let b := O.auxCoordinate i
  let c : O.Coordinate := .inl j
  let E := O.nearRing h
  let prob := O.ringMass h
  let hgNow := hg D.time ⟨hStart, le_rfl⟩
  have hac : a ≠ c := by
    intro he
    have he' : O.activeToAlive i = j := Sum.inl.inj he
    exact hij (congrArg (fun t : O.alive ↦ (t : ι)) he').symm
  have hbc : b ≠ c := Sum.inr_ne_inl
  have hsub : O.removed h i ∩ E c ≤ᵐ[O.posterior] (E a ∪ E b) ∩ E c := by
    filter_upwards [O.removed_ae_subset i hh hStart hg hα hgrowth] with v hv hboth
    exact ⟨hv hboth.1, hboth.2⟩
  have hstep : prob a + prob b ≤ 2001 * h := by
    simpa [prob, ringMass, a, b, rate, lifeCoordinate, auxCoordinate, removalWindows] using
      removal_probability_bound h
  have hpeer : prob c ≤ h := by
    change 1 - Real.exp (-(1 * h)) ≤ h
    rw [one_mul]
    linarith [Real.add_one_le_exp (-h)]
  have hpeer0 : 0 ≤ prob c := by
    change 0 ≤ 1 - Real.exp (-(1 * h))
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  calc
    _ ≤ O.posterior.real ((E a ∪ E b) ∩ E c) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ O.posterior.real (E a ∩ E c) + O.posterior.real (E b ∩ E c) := by
      rw [Set.union_inter_distrib_right]
      exact measureReal_union_le _ _
    _ = (prob a + prob b) * prob c := by
      rw [O.nearRing_inter_real hTime hg hgNow hα hh hac,
        O.nearRing_inter_real hTime hg hgNow hα hh hbc]
      exact (add_mul _ _ _).symm
    _ ≤ _ := mul_le_mul hstep hpeer hpeer0 (by positivity)

end Lorentz.Exposure
