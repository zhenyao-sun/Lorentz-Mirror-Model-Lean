module

public import Lorentz.Transport.RemovalRecordRead
public import Lorentz.Transport.OutputEnergy

@[expose] public section

namespace Lorentz.Transport

open Exposure MeasureTheory Network Network.PhysicalEnergy
open scoped Classical ENNReal

variable {ι : Type*} [Fintype ι]

private theorem measurable_removalRecordLaterMask (R : FreshExposureRecord ι) {t : ℝ}
    (ht : R.test.time ≤ t) : Measurable (fun v : ι ⊕ ι → ℝ ↦ ((R.test.atTime t).observe v).active) := by
  let T := R.test.atTime t
  have hs : T.start ≤ T.time := R.start_le_time.trans ht
  have hm : 0 ≤ T.threshold T.time := R.threshold_nonneg.trans (R.threshold_mono ht)
  have hpair : Measurable (fun v : ι ⊕ ι → ℝ ↦ ((T.observe v).alive,(T.observe v).active)) := by
    apply measurable_to_countable'
    rintro ⟨alive,active⟩
    have he : {v : ι ⊕ ι → ℝ | ((T.observe v).alive,(T.observe v).active) = (alive,active)} =
        T.maskEvent alive active := by
      ext v
      simp only [Set.mem_ofPred_eq,Prod.mk.injEq,T.mem_maskEvent_iff_observe]
    change MeasurableSet {v : ι ⊕ ι → ℝ | ((T.observe v).alive,(T.observe v).active) = (alive,active)}
    rw [he]
    exact T.measurableSet_maskEvent _ _ hs R.threshold_mono hm R.alpha_nonneg
  exact measurable_snd.comp hpair

set_option maxHeartbeats 650000 in
/-- The actual expected frozen-record energy increment is bounded by
the single-site starred physical circuit charge and a quadratic
simultaneous-removal remainder. The theorem integrates over all
original clock vectors on the measured branch and all hidden colors. -/
theorem removalRecord_step_integrated {inside : Finset Vertex}
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = R.observation.activeNominees)
    (hinside : R.nominal.hidden ⊆ inside) (geo : PhysicalEnergy.Geometry)
    (code : Dart ↪ ℕ) (r : ℕ) {h : ℝ} (hh : 0 ≤ h) (hTime : 0 ≤ R.test.time)
    (hg : ∀ t ∈ Set.Icc R.test.start R.test.time, 0 ≤ R.test.threshold t)
    (hgrowth : ∀ t ∈ Set.Icc R.test.time (R.test.time+h),
      R.test.threshold t ≤ R.test.threshold R.test.time * Real.exp ((t-R.test.time)/2))
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (p : R.nominal.sites → Pairing) i,
      (∑ y ∈ (R.nominal.tile i).sites, (R.nominal.tile i).siteMass q mass
        (fill R.nominal.sites R.exterior p) y) ≤ 1) :
    let base := R.test.field
    let active := R.nominal.hidden
    let E (p : R.Filling) (mask : Finset ι) :=
      D (inside := inside) (active := mask.biUnion (fun i ↦ (R.test.nomination i).toFinset))
        geo (fill R.nominal.hidden base p) -
        D (inside := inside) (active := active) geo (fill R.nominal.hidden base p)
    let B := ∑ z : R.Filling × Finset ι, |E z.1 z.2|
    let x (i : R.observation.active) : Active inside active :=
      ⟨(removalRecordSite R hhidden i).val,Finset.mem_inter.mpr
        ⟨hinside (removalRecordSite R hhidden i).property,(removalRecordSite R hhidden i).property⟩⟩
    let jump (i : R.observation.active) :=
      (4 * physicalCircuitVisitMean base code (2*r+3) (x i) +
        (1 / 8 : ℝ) * (1 / 3 : ℝ)^r + 3 / 16 * geo.weak) * H geo base (x i)
    let t := R.test.time+h
    let law := R.law q hq mass hcap
    (∫ a, E (R.readHidden a.1) (((R.test.atTime t).observe a.2.2).active) ∂law.restrict R.event) ≤
      (law R.event).toReal *
        ((2001*h) * (∑ i, jump i) + B * (Fintype.card ι : ℝ)^2 * (2001*h)^2) := by
  classical
  intro base active E B x jump t law
  let observed (v : ι ⊕ ι → ℝ) := ((R.test.atTime t).observe v).active
  let F (a : R.Filling × Finset ι) := E a.1 a.2
  let Ψ (z : R.Filling × (ι ⊕ ι → ℝ)) := E z.1 (observed z.2)
  let ν := R.visibleWeight q mass • R.clockBranch
  let avg (s : Finset ι) := ∫ p, E p s ∂R.uniformFilling
  let Δ (v : ι ⊕ ι → ℝ) := avg (observed v)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hPt (p : R.Filling) (s : Finset ι) : ‖E p s‖ ≤ B := by
    rw [Real.norm_eq_abs]
    change |F (p,s)| ≤ ∑ z : R.Filling × Finset ι, |F z|
    exact Finset.single_le_sum (s := (Finset.univ : Finset (R.Filling × Finset ι)))
      (f := fun z ↦ |F z|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (p,s))
  have ht : R.test.time ≤ t := by dsimp [t]; linarith only [hh]
  have hObs : Measurable observed := measurable_removalRecordLaterMask R ht
  have hProj : Measurable (fun z : R.Filling × (ι ⊕ ι → ℝ) ↦ (z.1,observed z.2)) :=
    measurable_fst.prodMk (hObs.comp measurable_snd)
  have hΨ : Measurable Ψ := by
    change Measurable (F ∘ (fun z : R.Filling × (ι ⊕ ι → ℝ) ↦ (z.1,observed z.2)))
    exact (measurable_of_finite (α := R.Filling × Finset ι) F).comp hProj
  have hMeanMeas : Measurable Δ := by
    change Measurable (avg ∘ observed)
    exact (measurable_of_finite (α := Finset ι) avg).comp hObs
  have hEach (s : Finset ι) : Integrable (fun p : R.Filling ↦ E p s) R.uniformFilling :=
    Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable B (ae_of_all _ fun p ↦ hPt p s)
  have hMeanNorm (s : Finset ι) : ‖avg s‖ ≤ B := by
    unfold avg
    calc
      _ ≤ ∫ p : R.Filling, ‖E p s‖ ∂R.uniformFilling := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : R.Filling, B ∂R.uniformFilling :=
        integral_mono (hEach s).norm (integrable_const _) (fun p ↦ hPt p s)
      _ = B := by simp
  have hΔ : Integrable Δ R.clockBranch :=
    Integrable.of_bound hMeanMeas.aestronglyMeasurable B (ae_of_all _ fun v ↦ hMeanNorm (observed v))
  let : IsFiniteMeasure ν := by
    constructor
    change R.visibleWeight q mass * R.clockBranch Set.univ < ⊤
    exact ENNReal.mul_lt_top ((lt_top_iff_ne_top).mpr (R.visibleWeight_ne_top q hq mass hcap))
      (measure_lt_top _ _)
  have hInt : Integrable Ψ (R.uniformFilling.prod ν) :=
    Integrable.of_bound hΨ.aestronglyMeasurable B (ae_of_all _ fun z ↦ hPt z.1 (observed z.2))
  have hmass : (law R.event).toReal = (R.visibleWeight q mass).toReal *
      (clockLaw ι).real (R.test.maskEvent R.observation.alive R.observation.active) := by
    have hv : R.jointLaw q hq mass hcap Set.univ = law R.event := by
      rw [FreshExposureRecord.jointLaw,Measure.map_apply R.measurable_hiddenAndClock MeasurableSet.univ,
        Set.preimage_univ,Measure.restrict_apply_univ]
    rw [← hv,R.jointLaw_eq_product q hq mass hcap,← Set.univ_prod_univ,Measure.prod_prod,
      measure_univ,one_mul,Measure.smul_apply]
    simp only [smul_eq_mul,ENNReal.toReal_mul,FreshExposureRecord.clockBranch,
      Measure.restrict_apply_univ,measureReal_def]
  have hIntEq :
      (∫ a, E (R.readHidden a.1) (observed a.2.2) ∂law.restrict R.event) =
        (R.visibleWeight q mass).toReal * ∫ v, Δ v ∂R.clockBranch := by
    change (∫ a, Ψ (R.hiddenAndClock a) ∂law.restrict R.event) = _
    rw [← integral_map R.measurable_hiddenAndClock.aemeasurable hΨ.aestronglyMeasurable]
    change (∫ z, Ψ z ∂R.jointLaw q hq mass hcap) = _
    rw [R.jointLaw_eq_product q hq mass hcap,integral_prod_symm Ψ hInt]
    change (∫ v, Δ v ∂ν) = _
    rw [integral_smul_measure,smul_eq_mul]
  have hact : R.nominal.hidden = inside ∩ active := by
    exact (Finset.inter_eq_right.mpr hinside).symm
  have hJ (i : R.observation.active) : 0 ≤ jump i := by
    have hc : 0 ≤ physicalCircuitVisitMean base code (2*r+3) (x i) := by
      unfold physicalCircuitVisitMean
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hstar : 0 ≤ H geo base (x i) := by
      unfold H
      exact Finset.sum_nonneg (fun a _ ↦ by
        rw [activeStar_eq_spokeSum]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    unfold jump
    exact mul_nonneg
      (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hc) (by positivity))
        (mul_nonneg (by norm_num) geo.weak_nonneg)) hstar
  have hzero (v) (hv : v ∈ R.test.maskEvent R.observation.alive R.observation.active)
      (hn : ∀ i, v ∉ R.observation.branchRemoved h i) : Δ v ≤ 0 := by
    have he := removalRecordFuture_eq_of_noRemovals R hhidden v hv hh hn
    have heq (p : R.Filling) : E p (observed v) = 0 := by
      unfold E
      change D (inside := inside) (active := removalRecordFuture R t v) geo (fill R.nominal.hidden base p) -
        D (inside := inside) (active := active) geo (fill R.nominal.hidden base p) = _
      rw [he]
      exact sub_self _
    have hz : Δ v = ∫ _p : R.Filling, (0 : ℝ) ∂R.uniformFilling :=
      integral_congr_ae (ae_of_all _ heq)
    rw [hz,integral_zero]
  have hone (v) (hv : v ∈ R.test.maskEvent R.observation.alive R.observation.active)
      (ho : v ∉ R.observation.branchDoubleRemoval h) (i : R.observation.active)
      (hi : v ∈ R.observation.branchRemoved h i) : Δ v ≤ jump i := by
    have he := removalRecordFuture_eq_erase R hhidden v hv hh i hi ho
    have heq : Δ v = ∫ p,
        D (inside := inside) (active := active.erase (x i).val) geo (fill R.nominal.hidden base p) -
          D (inside := inside) (active := active) geo (fill R.nominal.hidden base p) ∂R.uniformFilling := by
      apply integral_congr_ae
      apply ae_of_all
      intro p
      change D (inside := inside) (active := removalRecordFuture R t v) geo (fill R.nominal.hidden base p) -
        D (inside := inside) (active := active) geo (fill R.nominal.hidden base p) = _
      rw [he]
    rw [heq]
    exact removalRecord_jump_le R hact geo (x i) code r
  have hmany (v) (_hv : v ∈ R.test.maskEvent R.observation.alive R.observation.active)
      (_he : v ∈ R.observation.branchDoubleRemoval h) : Δ v ≤ B := by
    exact (le_abs_self (Δ v)).trans (hMeanNorm (observed v))
  have hbound := R.observation.integral_branch_increment_le Δ jump hh hB hJ hTime R.start_le_time
    R.threshold_mono hg R.alpha_nonneg hgrowth hΔ hzero hone hmany
  rw [hIntEq,hmass]
  exact (mul_le_mul_of_nonneg_left hbound ENNReal.toReal_nonneg).trans_eq (by ring)

end Lorentz.Transport
