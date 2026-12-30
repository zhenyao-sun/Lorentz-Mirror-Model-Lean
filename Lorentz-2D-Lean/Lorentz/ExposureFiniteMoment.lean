module

public import Lorentz.ExposureDepthRecurrence
public import Lorentz.ExactTubeParameters.BackwardSupply

@[expose] public section

namespace Lorentz.Exposure

open MeasureTheory
open scoped ENNReal BigOperators

/-- A real function of the pairings in the finite window has its iid
mean under the actual exposure law, regardless of the extra observations. -/
theorem integral_finiteExposureLaw_physical_local {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (f : Config → ℝ) (hlocal : ∀ ω, f (fill sites exterior (sites.restrict ω)) = f ω) :
    (∫ a, f (fill sites exterior a.1) ∂finiteExposureLaw sites exterior tile q hq c hcap) =
      ∫ ω, f ω ∂iidLaw q hq := by
  let F (x : sites → Pairing) := f (fill sites exterior x)
  have hm : Measurable F := measurable_of_finite _
  have hr : Measurable (sites.restrict : Config → sites → Pairing) :=
    Measurable.of_eval fun y ↦ measurable_pi_apply y.val
  calc
    _ = ∫ x, F x ∂(finiteExposureLaw sites exterior tile q hq c hcap).map Prod.fst :=
      (integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ ω, F (sites.restrict ω) ∂iidLaw q hq := by
      rw [finiteExposureLaw_physical_marginal, integral_map hr.aemeasurable hm.aestronglyMeasurable]
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall hlocal)

/-- The second moment for the actual finite exposure, needing only the
packing windows used by its cover. The fixed exterior plays no role in
those windows, and activity may depend on the entire exposure. -/
theorem finiteExposureLaw_depthEntranceCount_second_moment {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (active : ExposureOutcome ι sites → Set Vertex)
    (origin : Vertex) {R depth : ℕ} (hd : depth ≤ R) (u : ℕ) (hu : 4 * 2 ^ u ≤ depth) (a : ℝ)
    (hreg : LocalCounts.RegularAt q hq a u)
    (hcover : ∀ j ∈ wireCoverCenters origin R (8 * (2 ^ u - 1)), square j (8 * 2 ^ u + 1) ⊆ sites) :
    (∫ σ, (depthEntranceCount origin R depth (fill sites exterior σ.1) (active σ) : ℝ)^2
      ∂finiteExposureLaw sites exterior tile q hq c hcap) ≤
      4 * ((wireCoverCenters origin R (8 * (2 ^ u - 1))).card : ℝ)^2 *
        PackingExits.secondMomentConstant (CenteredMean.centeredMeanConstant (2 ^ (a * 6))) *
        (κ q hq u)^2 := by
  classical
  let cover := wireCoverCenters origin R (8 * (2 ^ u - 1))
  let p : ℕ := 2 ^ u
  let X (j : cover) (ω : Config) :=
    (packingNumber ω (square j (8 * p + 1)) (squarePoints j (8 * p)) (p : ℝ) : ℝ)
  let μ := finiteExposureLaw sites exterior tile q hq c hcap
  let M := PackingExits.secondMomentConstant (CenteredMean.centeredMeanConstant (2 ^ (a * 6))) *
    (κ q hq u)^2
  have hsq (j : cover) (ω : Config) : X j ω = (scalePacking (translateConfig j.val ω) u : ℝ) := by
    simpa only [X, zero_add, scalePacking, p, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : ℕ ↦ (n : ℝ))
        (CenteredMean.packingNumber_translate_square j.val 0 ω (8 * p) (p : ℝ))
  have hint (j : cover) : Integrable (fun s : ExposureOutcome ι sites ↦ (X j (fill sites exterior s.1))^2) μ := by
    let Z (x : sites → Pairing) := (X j (fill sites exterior x))^2
    have hZ : Integrable Z (μ.map Prod.fst) := Integrable.of_finite
    simpa only [Z, Function.comp_def] using hZ.comp_aemeasurable
      (measurable_fst : Measurable (Prod.fst : ExposureOutcome ι sites → (sites → Pairing))).aemeasurable
  have hmean (j : cover) : (∫ s, (X j (fill sites exterior s.1))^2 ∂μ) ≤ M := by
    have hlocal (ω : Config) : (X j (fill sites exterior (sites.restrict ω)))^2 = (X j ω)^2 := by
      have hfield : ∀ v ∈ square j (8 * p + 1), fill sites exterior (sites.restrict ω) v = ω v := by
        intro v hv
        simp only [fill, dite_eq_left (hcover j j.property hv), Finset.restrict]
      unfold X
      rw [packingNumber_congr hfield]
    rw [integral_finiteExposureLaw_physical_local sites exterior tile q hq c hcap (fun ω ↦ (X j ω)^2) hlocal]
    simp only [hsq]
    have hm : Measurable (translateConfig j.val) := .of_eval fun v ↦ measurable_pi_apply (v + j.val)
    have hpack : Measurable (fun ω ↦ (scalePacking ω u : ℝ)^2) :=
      ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
        (measurable_packingNumber _ _ _)).pow_const 2
    rw [← integral_map hm.aemeasurable hpack.aestronglyMeasurable, iidLaw_translate]
    exact CenteredMean.scalePacking_second_moment_of_regularAt q hq a u hreg
  have hdom (s : ExposureOutcome ι sites) :
      (depthEntranceCount origin R depth (fill sites exterior s.1) (active s) : ℝ) ≤
        2 * ∑ j : cover, X j (fill sites exterior s.1) := by
    have h := depthEntranceCount_le_translatedScalePacking (origin := origin) hd u hu
      (fill sites exterior s.1) (active s)
    simp only [hsq]
    rw [Finset.sum_coe_sort cover
      (fun j ↦ (scalePacking (translateConfig j (fill sites exterior s.1)) u : ℝ))]
    exact_mod_cast h
  refine (LocalCounts.second_moment_le_of_cover μ _ (fun j s ↦ X j (fill sites exterior s.1)) 2
    (fun _ ↦ Nat.cast_nonneg _) hint hdom).trans ?_
  rw [show (2 : ℝ)^2 = 4 by norm_num]
  calc
    _ ≤ 4 * (Fintype.card cover : ℝ) * ∑ _j : cover, M :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hmean j) (by positivity)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe, M, cover]; ring

/-- A constant depending only on the pairing law bounds the entrance
second moment simultaneously at every dyadic scale of the finite exposure. -/
theorem exists_finiteExposureLaw_depthEntranceCount_second_moment (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι]
      (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile) (c : ℝ≥0∞)
      (hcap : ∀ (x : sites → Pairing) i,
        (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
      (active : ExposureOutcome ι sites → Set Vertex)
      (origin : Vertex) {R depth : ℕ} (_ : depth ≤ R) (u : ℕ) (_ : 4 * 2 ^ u ≤ depth),
      (∀ j ∈ wireCoverCenters origin R (8 * (2 ^ u - 1)), square j (8 * 2 ^ u + 1) ⊆ sites) →
      (∫ σ, (depthEntranceCount origin R depth (fill sites exterior σ.1) (active σ) : ℝ)^2
        ∂finiteExposureLaw sites exterior tile q hq c hcap) ≤
        C * ((wireCoverCenters origin R (8 * (2 ^ u - 1))).card : ℝ)^2 * (κ q hq u)^2 := by
  obtain ⟨_, _, a, _, hreg⟩ := ExactTubeParameters.backwardPackingBound_and_regularAt q hq
  let B := CenteredMean.centeredMeanConstant ((2 : ℝ) ^ ((a : ℝ) * 6))
  let C := PackingExits.secondMomentConstant B
  refine ⟨4 * C, mul_nonneg (by norm_num) ?_, ?_⟩
  · unfold C PackingExits.secondMomentConstant
    positivity
  · intro ι _ sites exterior tile c hcap active origin R depth hd u hu hcover
    convert finiteExposureLaw_depthEntranceCount_second_moment sites exterior tile q hq c
      hcap active origin hd u hu a (hreg u) hcover using 1
    unfold C B
    ring

/-- Measurability and a uniform finite bound on the physical entrance
count give its real second integrability under the joint exposure. -/
theorem memLp_sampleDepthEntranceCount {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (μ : Measure (ExposureOutcome ι sites)) [IsFiniteMeasure μ]
    (D : ClockTest ι) (exterior : Config) (origin : Vertex) (R depth : ℕ)
    (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time)
    (hα : 0 ≤ D.alpha) :
    MemLp (fun z ↦ (depthEntranceCount origin R depth (fill sites exterior z.1)
      (entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅) : ℝ)) 2 μ := by
  classical
  let F (z : ExposureOutcome ι sites) := (depthEntranceCount origin R depth (fill sites exterior z.1)
    (entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅) : ℝ)
  let events (start : CutStub (square origin R)) := {z : ExposureOutcome ι sites |
    reachesCore start (fill sites exterior z.1) (square origin (R - depth))
      (entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅)}
  have hm (start : CutStub (square origin R)) : MeasurableSet (events start) :=
    measurableSet_sample_reachesCore D exterior start (square origin (R - depth)) hTime hmono hg hα
  have he (z : ExposureOutcome ι sites) : F z = ∑ start : CutStub (square origin R),
      (events start).indicator (fun _ ↦ (1 : ℝ)) z := by
    unfold F depthEntranceCount coreEntranceStarts
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro start _
    by_cases h : z ∈ events start <;> simp [events, Set.indicator] at h ⊢
  have hmeas : Measurable F := by
    rw [funext he]
    exact Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hm i)
  apply MemLp.of_bound hmeas.aestronglyMeasurable (Fintype.card (CutStub (square origin R)) : ℝ)
  filter_upwards with z
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Finset.card_le_univ (coreEntranceStarts (square origin R) (fill sites exterior z.1)
    (square origin (R - depth)) (entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅))

/-- The exceptional contribution for the real physical entrance count,
in terms of the actual second moment and exception probability. -/
theorem sampleDepthEntranceCount_exception_le {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (μ : Measure (ExposureOutcome ι sites)) [IsFiniteMeasure μ]
    (D : ClockTest ι) (exterior : Config) (origin : Vertex) (R depth : ℕ)
    (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time)
    (hα : 0 ≤ D.alpha) (E : Set (ExposureOutcome ι sites)) (hE : MeasurableSet E) :
    let F (z : ExposureOutcome ι sites) := (depthEntranceCount origin R depth (fill sites exterior z.1)
      (entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅) : ℝ)
    (∫⁻ z in E, ENNReal.ofReal (F z) ∂μ) ≤
      ENNReal.ofReal (Real.sqrt (∫ z, (F z)^2 ∂μ) * Real.sqrt (μ.real E)) := by
  let F (z : ExposureOutcome ι sites) := (depthEntranceCount origin R depth (fill sites exterior z.1)
    (entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅) : ℝ)
  have hLp := memLp_sampleDepthEntranceCount μ D exterior origin R depth hTime hmono hg hα
  have hLp' : MemLp F (ENNReal.ofReal 2) μ := by simpa [F] using hLp
  have hI : Integrable F μ := hLp.integrable (by norm_num)
  change (∫⁻ z in E, ENNReal.ofReal (F z) ∂μ) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hI.integrableOn (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (entrance_exceptional_contribution μ E hE F hLp' (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _))

end Lorentz.Exposure
