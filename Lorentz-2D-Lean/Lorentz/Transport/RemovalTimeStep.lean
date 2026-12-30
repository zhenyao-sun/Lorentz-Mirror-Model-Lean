module

public import Lorentz.Transport.RemovalRecordCharge
public import Lorentz.Transport.ChosenRemovalLayout

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Network Network.PhysicalEnergy MeasureTheory
open scoped Classical ENNReal

theorem integrable_finite_test {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype Y] [MeasurableSingletonClass Y] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → Y) (hf : Measurable f) (g : Y → ℝ) :
    Integrable (g ∘ f) μ := by
  let B := ∑ y, |g y|
  refine Integrable.of_bound ((measurable_of_finite g).comp hf).aestronglyMeasurable B ?_
  apply ae_of_all
  intro a
  rw [Function.comp_apply,Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun y : Y ↦ |g y|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (f a))

set_option maxHeartbeats 900000 in
/-- The true finite exposure law obeys the first-order centered
time-step estimate. The fiber partition is fixed at the initial
time, so one finite quadratic constant works for every short step. -/
theorem finiteExposure_centered_time_step {ι : Type*} [Fintype ι] (layout : NominationRecord ι)
    (sites : Finset Vertex) (hSites : layout.sites = sites)
    (exterior : Config) (inside : Finset Vertex) (D : ClockTest ι) (center : ι → Point) (d : ℝ)
    (hinside : D.inside = (inside : Set Vertex))
    (hdist : D.distance = fun i j ↦ dist (center i) (center j))
    (hd : 1 ≤ d) (hspacing : ∀ i j, i ≠ j → 20*d ≤ dist (center i) (center j))
    (hnear : ∀ i x, x ∈ (layout.tile i).sites → dist (center i) x.toPoint ≤ d)
    (hS : D.start ≤ D.time) (hTime : 0 ≤ D.time)
    (hmono : Monotone D.threshold) (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t)
    (hα : 0 ≤ D.alpha) (hαsmall : D.alpha ≤ 1/8)
    (geo : PhysicalEnergy.Geometry) (hweak : 0 < geo.weak) (code : Dart ↪ ℕ) (r : ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (p : sites → Pairing) i,
      (∑ y ∈ (layout.tile i).sites, (layout.tile i).siteMass q mass
        (fill sites exterior p) y) ≤ 1) :
    let μ := finiteExposureLaw sites exterior layout.tile q hq mass hcap
    let err := (1 / 8 : ℝ) * (1 / 3 : ℝ)^r + 3 / 16 * geo.weak
    let sample (u : ℝ) (a : ExposureOutcome ι sites) :=
      SquareSample.fromExposure sites inside exterior Finset.univ
        D.distance D.threshold D.start u D.alpha a
    let W (a : ExposureOutcome ι sites) :=
      physicalCircuitTotal (inside := inside) (active := (sample D.time a).active)
        (fill sites exterior a.1) code (2*r+3) geo
    let E (a : ExposureOutcome ι sites) :=
      (sample D.time a).fullEnergy geo exterior - 1
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 ≤ h →
      D.threshold (D.time+h) ≤ 2 * D.threshold D.time →
      (∀ t ∈ Set.Icc D.time (D.time+h),
        D.threshold t ≤ D.threshold D.time * Real.exp ((t-D.time)/2)) →
      (∫ a, (sample (D.time+h) a).fullEnergy geo exterior -(sample D.time a).fullEnergy geo exterior ∂μ) ≤
        (2001*h) * (4*(∫ a, W a ∂μ) + 2*err*(∫ a, E a ∂μ)) + B*(2001*h)^2 := by
  classical
  subst sites
  intro μ err sample W E
  let Fiber := OutputFiber ι layout.sites
  let A (z : Fiber) := {a | outputFiber D exterior a = z}
  let s := D.time
  let Δ (h : ℝ) (a : ExposureOutcome ι layout.sites) :=
    (sample (s+h) a).fullEnergy geo exterior - (sample s a).fullEnergy geo exterior
  have hgNow : 0 ≤ D.threshold s := hg s ⟨hS,le_rfl⟩
  have hα' : D.alpha ≤ 1/4 := hαsmall.trans (by norm_num)
  let : IsProbabilityMeasure μ := by
    constructor
    rw [show μ = finiteExposureLaw layout.sites exterior layout.tile q hq mass hcap from rfl,
      finiteExposureLaw, Measure.bind_apply MeasurableSet.univ
        (measurable_of_finite _).aemeasurable]
    simp
  have hsample (u : ℝ) (hu : s ≤ u) : Measurable (sample u) :=
    SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _ (hS.trans hu) hmono
      (hgNow.trans (hmono hu)) hα
  have hEnergy (u : ℝ) (hu : s ≤ u) : Integrable (fun a ↦ (sample u a).fullEnergy geo exterior) μ :=
    integrable_finite_test μ (sample u) (hsample u hu) (fun a ↦ a.fullEnergy geo exterior)
  have hW : Integrable W μ := by
    let v (a : ExposureOutcome ι layout.sites) := (a.1,sample s a)
    let f (p : (layout.sites → Pairing) × SquareSample inside) :=
      physicalCircuitTotal (inside := inside) (active := p.2.active)
        (fill layout.sites exterior p.1) code (2*r+3) geo
    change Integrable (f ∘ v) μ
    exact integrable_finite_test μ v (measurable_fst.prodMk (hsample s le_rfl)) f
  have hE : Integrable E μ := (hEnergy s le_rfl).sub (integrable_const 1)
  have hΔ (h : ℝ) (hh : 0 ≤ h) : Integrable (Δ h) μ :=
    (hEnergy (s+h) (by linarith only [hh])).sub (hEnergy s le_rfl)
  have hkey (z : Fiber) : ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 ≤ h →
      D.threshold (s+h) ≤ 2 * D.threshold s →
      (∀ t ∈ Set.Icc s (s+h),
        D.threshold t ≤ D.threshold s * Real.exp ((t-s)/2)) →
      (∫ a, Δ h a ∂μ.restrict (A z)) ≤
        (2001*h) * (4*(∫ a, W a ∂μ.restrict (A z)) +
          2*err*(∫ a, E a ∂μ.restrict (A z))) + B*(2001*h)^2 := by
    by_cases hz : μ (A z) = 0
    · refine ⟨0,le_rfl,?_⟩
      intro h _ _ _
      rw [Measure.restrict_eq_zero.mpr hz]
      simp
    obtain ⟨a,hc,_,hrest⟩ :=
      exists_outputFiber_freshRecord layout exterior D center d hdist hd hspacing hnear hS hmono
        hgNow hα hα' q hq mass hcap z hz
    let T : ClockTest ι := {D with field := fill layout.sites exterior a.1, nomination := a.2.1}
    let R := FreshExposureRecord.ofSample layout exterior a T rfl rfl center d hdist hd hspacing
      (fun i x hx ↦ hnear i x ((layout.tile i).choices_subset _ (hc i x hx))) hS hmono hgNow hα hα' hc
    change μ.restrict (A z) = μ.restrict R.event at hrest
    let B₀ := ∑ p : R.Filling × Finset ι,
      |PhysicalEnergy.D (inside := inside)
          (active := p.2.biUnion (fun i ↦ (R.test.nomination i).toFinset))
          geo (fill R.nominal.hidden R.test.field p.1) -
        PhysicalEnergy.D (inside := inside) (active := R.nominal.hidden) geo
          (fill R.nominal.hidden R.test.field p.1)|
    let B := (μ R.event).toReal * B₀ * (Fintype.card ι : ℝ)^2
    have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨B,by positivity,?_⟩
    intro h hh hf hGrow
    have hStep := removalRecord_actual_step_le R rfl hinside geo hweak code r hh hTime hαsmall hf hg hGrow
      q hq mass hcap
    have hOld (p : ExposureOutcome ι layout.sites) (hp : p ∈ R.event) :
        (sample s p).active = R.nominal.hidden :=
      removalRecord_sample_active_old R rfl hinside p hp
    have hW' : (∫ p, W p ∂μ.restrict R.event) =
        ∫ p, physicalCircuitTotal (inside := inside) (active := R.nominal.hidden)
          (fill R.nominal.sites R.exterior p.1) code (2*r+3) geo ∂μ.restrict R.event := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem R.measurableSet_event] with p hp
      unfold W
      rw [hOld p hp]
      rfl
    have hE' : (∫ p, E p ∂μ.restrict R.event) =
        ∫ p, PhysicalEnergy.D (inside := inside) (active := R.nominal.hidden) geo
          (fill R.nominal.sites R.exterior p.1) ∂μ.restrict R.event := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem R.measurableSet_event] with p hp
      have hv : PhysicalEnergy.D (inside := inside) (active := (sample s p).active) geo
          ((sample s p).field exterior) = PhysicalEnergy.D (inside := inside) (active := (sample s p).active)
          geo (fill layout.sites exterior p.1) :=
        outputEnergy_D_eq_of_visible (fun y hy ↦ SquareSample.fromExposure_field_eq_of_mem
          _ _ _ _ _ _ _ _ _ p (Finset.mem_sdiff.mp hy).1) geo
      change 1 + PhysicalEnergy.D (inside := inside) (active := (sample s p).active)
        geo ((sample s p).field exterior) - 1 =
          PhysicalEnergy.D (inside := inside) (active := R.nominal.hidden)
            geo (fill layout.sites exterior p.1)
      rw [hv,hOld p hp]
      ring
    rw [hrest,hW',hE']
    exact hStep
  choose B hB hStep using hkey
  refine ⟨∑ z, B z,Finset.sum_nonneg (fun z _ ↦ hB z),?_⟩
  intro h hh hshort hlater
  rw [integral_outputFiber_partition D exterior μ hS hmono hgNow hα (Δ h) (hΔ h hh),
    integral_outputFiber_partition D exterior μ hS hmono hgNow hα W hW,
    integral_outputFiber_partition D exterior μ hS hmono hgNow hα E hE]
  calc
    _ ≤ ∑ z, ((2001*h) * (4*(∫ a, W a ∂μ.restrict (A z)) +
          2*err*(∫ a, E a ∂μ.restrict (A z))) + B z*(2001*h)^2) :=
      Finset.sum_le_sum fun z _ ↦ hStep z h hh hshort hlater
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,A]
      rfl

end Lorentz.Transport
