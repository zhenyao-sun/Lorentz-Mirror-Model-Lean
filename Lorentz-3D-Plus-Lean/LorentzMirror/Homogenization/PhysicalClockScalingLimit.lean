import LorentzMirror.Homogenization.PhysicalClockJointLaw
import LorentzMirror.Homogenization.ClockTransforms
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology ENNReal unitInterval

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- The frozen law from the fixed-direction theorem, with two
independent exponential coordinates of rate `s`. -/
noncomputable def escapeExponentialLaw (hd : 0 < d) (p s : ℝ) :
    Measure (Environment d × (ℝ × ℝ)) :=
  (escapeLaw p hd).prod ((expMeasure s).prod (expMeasure s))

theorem ae_expMeasure_nonnegative (s : ℝ) (hs : 0 < s) :
    ∀ᵐ t ∂expMeasure s, 0 ≤ t := by
  letI := isProbabilityMeasure_expMeasure hs
  have he : (expMeasure s).real (Iic 0) = 0 := by
    rw [← cdf_eq_real,cdf_expMeasure_eq hs]
    simp
  have hzero : expMeasure s (Iic 0) = 0 := by
    simpa [measureReal_def,ENNReal.toReal_eq_zero_iff,measure_ne_top] using he
  apply ae_iff.mpr
  exact measure_mono_null (fun t ht => le_of_lt (not_le.mp ht)) hzero

/-- The scaled distances in the actual conditioned cut sample. -/
noncomputable def scaledPhysicalClockReadout (hd : 0 < d) (N : ℕ) (z : CutSampleSpace d) :
    Environment d × (ℝ × ℝ) :=
  let a := physicalClockReadout hd z
  (a.1, (a.2.1 : ℝ)/N, (a.2.2 : ℝ)/N)

private noncomputable def scaleClockPair (N : ℕ) (q : ℕ × ℕ) : ℝ × ℝ :=
  ((q.1 : ℝ)/N, (q.2 : ℝ)/N)

/-- On the exponential sample, take the same positive geometric steps
and divide by the discrete time scale. -/
noncomputable def coupledClockPair (s : ℝ) (N : ℕ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((exponentialCutSteps s (physicalWindowRate s N) q.1 : ℝ)/N,
    (exponentialCutSteps s (physicalWindowRate s N) q.2 : ℝ)/N)

theorem measurable_coupledClockPair (s : ℝ) (N : ℕ) : Measurable (coupledClockPair s N) := by
  let g := exponentialCutSteps s (physicalWindowRate s N)
  have hg : Measurable g := measurable_exponentialCutSteps s (physicalWindowRate s N)
  exact (measurable_of_countable (scaleClockPair N)).comp
    ((hg.comp measurable_fst).prodMk (hg.comp measurable_snd))

theorem scaledPhysicalClockReadout_map (hd : 0 < d) (p : ℝ)
    (he : environmentLaw d p (escapeEvent hd) ≠ 0)
    (s : ℝ) (hs : 0 < s) (N : ℕ) :
    (ProbabilityTheory.cond (cutSampleLaw d p (physicalWindowRate s N))
      (escapingCutRoot (root hd))).map (scaledPhysicalClockReadout hd N) =
    (escapeExponentialLaw hd p s).map (Prod.map id (coupledClockPair s N)) := by
  letI := isProbabilityMeasure_expMeasure hs
  let r := physicalWindowRate s N
  let ν := expMeasure s
  let g := exponentialCutSteps s r
  have hg : Measurable g := measurable_exponentialCutSteps s r
  letI : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  let L := escapeLaw p hd
  let S := Prod.map (id : Environment d → Environment d) (scaleClockPair N)
  have hS : Measurable S := measurable_id.prodMap (measurable_of_countable _)
  change _ = (L.prod (ν.prod ν)).map (Prod.map id (coupledClockPair s N))
  rw [show scaledPhysicalClockReadout hd N = S ∘ physicalClockReadout hd from rfl,
    ← Measure.map_map hS (measurable_physicalClockReadout hd),
    physicalClockReadout_map hd p r (physicalWindowRate_pos s N) (physicalWindowRate_lt_one s N)
      he s hs]
  change (L.prod ((ν.map g).prod (ν.map g))).map S = _
  have hm : L.prod ((ν.map g).prod (ν.map g)) =
      (L.prod (ν.prod ν)).map (Prod.map id (Prod.map g g)) := by
    rw [Measure.map_prod_map ν ν hg hg]
    rw [← Measure.map_prod_map L _ measurable_id (hg.prodMap hg), Measure.map_id]
  rw [hm,Measure.map_map hS (measurable_id.prodMap (hg.prodMap hg))]
  rfl

/-- Fixed bounded measurable tests of the original frozen field may
be combined with any bounded continuous-in-time two-clock test.
The limit is the actual product exponential integral. -/
theorem physicalClock_scaled_integral_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (hd : 0 < d) (p : ℝ)
    (he : environmentLaw d p (escapeEvent hd) ≠ 0)
    (s : ℝ) (hs : 0 < s)
    (F : Environment d × (ℝ × ℝ) → E) (hF : Measurable F)
    (hcont : ∀ ω, Continuous (fun q : ℝ × ℝ => F (ω,q)))
    (R : ℝ) (hR : ∀ z, ‖F z‖ ≤ R) :
    Tendsto (fun N : ℕ =>
      ∫ z, F (scaledPhysicalClockReadout hd N z)
        ∂ProbabilityTheory.cond (cutSampleLaw d p (physicalWindowRate s N)) (escapingCutRoot (root hd)))
      atTop (𝓝 (∫ z, F z ∂escapeExponentialLaw hd p s)) := by
  letI := isProbabilityMeasure_expMeasure hs
  letI := escapeLaw_isProbability p hd he
  let μ := escapeExponentialLaw hd p s
  letI : IsProbabilityMeasure μ := by unfold μ escapeExponentialLaw; infer_instance
  let U (N : ℕ) := Prod.map (id : Environment d → Environment d) (coupledClockPair s N)
  have hU N : Measurable (U N) := measurable_id.prodMap (measurable_coupledClockPair s N)
  have hi (N : ℕ) :
      (∫ z, F (scaledPhysicalClockReadout hd N z)
        ∂ProbabilityTheory.cond (cutSampleLaw d p (physicalWindowRate s N)) (escapingCutRoot (root hd))) =
        ∫ z, F (U N z) ∂μ := by
    have ht : Measurable (scaledPhysicalClockReadout hd N) :=
      (measurable_id.prodMap (measurable_of_countable (scaleClockPair N))).comp
        (measurable_physicalClockReadout hd)
    rw [← integral_map ht.aemeasurable hF.aestronglyMeasurable,
      scaledPhysicalClockReadout_map hd p he s hs N, integral_map (hU N).aemeasurable hF.aestronglyMeasurable]
  simp_rw [hi]
  apply tendsto_integral_of_dominated_convergence (fun _ => R)
  · exact fun N => (hF.comp (hU N)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun N => ae_of_all _ fun z => hR (U N z)
  · have ha : ∀ᵐ q ∂(expMeasure s).prod (expMeasure s), 0 ≤ q.1 ∧ 0 ≤ q.2 := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := expMeasure s)
        (ν := expMeasure s)).ae (ae_expMeasure_nonnegative s hs),
        (Measure.quasiMeasurePreserving_snd (μ := expMeasure s)
        (ν := expMeasure s)).ae (ae_expMeasure_nonnegative s hs)] with q h₁ h₂
      exact ⟨h₁,h₂⟩
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := escapeLaw p hd)
      (ν := (expMeasure s).prod (expMeasure s))).ae ha] with z hz
    exact ((hcont z.1).tendsto z.2).comp
      ((exponentialCutSteps_tendsto s hs hz.1).prodMk_nhds (exponentialCutSteps_tendsto s hs hz.2))

/-- Under the exact conditioned cut laws, both positive physical
clocks scaled by the observation time converge jointly in law to
independent exponential clocks with the requested rate. -/
theorem scaledPhysicalClocks_tendstoInDistribution (hd : 0 < d) (p : ℝ)
    (he : environmentLaw d p (escapeEvent hd) ≠ 0)
    (s : ℝ) (hs : 0 < s) :
    let μ N := ProbabilityTheory.cond (cutSampleLaw d p (physicalWindowRate s N))
      (escapingCutRoot (root hd))
    let ν := (expMeasure s).prod (expMeasure s)
    let _ : ∀ N, IsProbabilityMeasure (μ N) := fun N =>
      ProbabilityTheory.cond_isProbabilityMeasure (by
        rw [escapingCutRoot_weight]
        exact mul_ne_zero he (ENNReal.ofReal_pos.mpr (physicalWindowRate_pos s N)).ne')
    let _ : IsProbabilityMeasure ν := by
      letI := isProbabilityMeasure_expMeasure hs
      infer_instance
    TendstoInDistribution (fun N z => (scaledPhysicalClockReadout hd N z).2)
      atTop (id : ℝ × ℝ → ℝ × ℝ) μ ν := by
  dsimp only
  letI : ∀ N : ℕ, IsProbabilityMeasure
      (ProbabilityTheory.cond (cutSampleLaw d p (physicalWindowRate s N))
        (escapingCutRoot (root hd))) := fun N =>
    ProbabilityTheory.cond_isProbabilityMeasure (by
      rw [escapingCutRoot_weight]
      exact mul_ne_zero he (ENNReal.ofReal_pos.mpr (physicalWindowRate_pos s N)).ne')
  letI := isProbabilityMeasure_expMeasure hs
  have hmeas (N : ℕ) : Measurable (fun z => (scaledPhysicalClockReadout hd N z).2) :=
    (measurable_of_countable (scaleClockPair N)).comp
      (measurable_snd.comp (measurable_physicalClockReadout hd))
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℂ
    (fun N => (hmeas N).aemeasurable) measurable_id.aemeasurable).mpr ?_
  intro f
  letI := escapeLaw_isProbability p hd he
  have h := physicalClock_scaled_integral_tendsto hd p he s hs (fun z => f z.2)
    (f.continuous.measurable.comp measurable_snd) (fun _ => f.continuous)
    ‖f‖ (fun z => f.norm_coe_le_norm z.2)
  have hlimit : (∫ z, f z.2 ∂escapeExponentialLaw hd p s) =
      ∫ q, f q ∂(expMeasure s).prod (expMeasure s) := by
    rw [escapeExponentialLaw, integral_fun_snd (fun q => f q)]
    simp
  simpa only [hlimit, id_eq] using h

end LorentzMirror.Homogenization
