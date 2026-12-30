import LorentzMirror.Homogenization.PredictionAmplitudeTransfer

open Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal unitInterval

namespace LorentzMirror.Homogenization

open Moments Retention
noncomputable section
variable {d b B : ℕ} [NeZero b] [NeZero B]

private theorem payoffPair_eq_re_mul_star (x y : ℂ) :
    payoffPair x y = (x * star y).re := by
  simp [payoffPair, Complex.mul_re]

private theorem norm_payoffPair_sub_self_le (x y c : ℂ) (hy : ‖y‖ ≤ 1) :
    ‖payoffPair x y - payoffPair c c‖ ≤ ‖x-c‖ + ‖c‖ * ‖y-c‖ := by
  rw [payoffPair_eq_re_mul_star,payoffPair_eq_re_mul_star,← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have h : x * star y - c * star c = (x-c) * star y + c * star (y-c) := by
    rw [star_sub]
    ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_star,norm_star]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg (x-c)) hy) le_rfl

theorem integrable_payoffPair_of_norm_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (f g : Ω → ℂ)
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (hbf : ∀ᵐ z ∂ν, ‖f z‖ ≤ 1) (hbg : ∀ᵐ z ∂ν, ‖g z‖ ≤ 1) :
    Integrable (fun z => payoffPair (f z) (g z)) ν := by
  refine (integrable_const (1:ℝ)).mono' ?_ ?_
  · simp only [payoffPair_eq_re_mul_star,Complex.star_def]
    exact Complex.continuous_re.comp_aestronglyMeasurable
      (hf.mul (Complex.continuous_conj.comp_aestronglyMeasurable hg))
  · filter_upwards [hbf,hbg] with z hx hy
    rw [payoffPair_eq_re_mul_star]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,norm_star]; exact mul_le_one₀ hx (norm_nonneg _) hy)

/-- Pairing two unit-bounded predictors preserves their common
limit in L¹, on changing probability spaces. -/
theorem payoffPair_integral_tendsto_of_L1 {Ω : Type*} [MeasurableSpace Ω]
    (ν : ℕ → Measure Ω) (hp : ∀ N, IsProbabilityMeasure (ν N))
    (f g : ℕ → Ω → ℂ) (c : ℂ)
    (hmf : ∀ N, AEStronglyMeasurable (f N) (ν N))
    (hmg : ∀ N, AEStronglyMeasurable (g N) (ν N))
    (hbf : ∀ N, ∀ᵐ z ∂ν N, ‖f N z‖ ≤ 1)
    (hbg : ∀ N, ∀ᵐ z ∂ν N, ‖g N z‖ ≤ 1)
    (hf : Tendsto (fun N => ∫ z, ‖f N z-c‖ ∂ν N) atTop (𝓝 0))
    (hg : Tendsto (fun N => ∫ z, ‖g N z-c‖ ∂ν N) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ z, payoffPair (f N z) (g N z) ∂ν N) atTop (𝓝 (payoffPair c c)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := hf.add (hg.const_mul ‖c‖)
  simp only [mul_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) fun N => ?_
  haveI := hp N
  have i₁ : Integrable (fun z => ‖f N z-c‖) (ν N) :=
    ((Integrable.of_bound (hmf N) 1 (hbf N)).sub (integrable_const c)).norm
  have i₂ : Integrable (fun z => ‖g N z-c‖) (ν N) :=
    ((Integrable.of_bound (hmg N) 1 (hbg N)).sub (integrable_const c)).norm
  have hiPair := integrable_payoffPair_of_norm_le (ν N) (f N) (g N) (hmf N) (hmg N) (hbf N) (hbg N)
  rw [← show (∫ _z : Ω, payoffPair c c ∂ν N) = payoffPair c c by simp,
    ← integral_sub hiPair (integrable_const _)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mono_of_nonneg
    (μ := ν N) (f := fun z => ‖payoffPair (f N z) (g N z) - payoffPair c c‖)
    (ae_of_all _ fun _ => norm_nonneg _) (i₁.add (i₂.const_mul ‖c‖))
    ((hbg N).mono fun z hz => norm_payoffPair_sub_self_le _ _ c hz)
  change (∫ z, ‖payoffPair (f N z) (g N z) - payoffPair c c‖ ∂ν N) ≤
    ∫ z, ‖f N z-c‖ + ‖c‖ * ‖g N z-c‖ ∂ν N at h
  rwa [integral_add i₁ (i₂.const_mul ‖c‖),integral_const_mul] at h

/-- Exact (34) implies centering of the future in the enlarged report
field when both (28) predictors and the physical two-clock covariance
have their common amplitude. The returning-circuit error vanishes
at the very same window rate. -/
theorem centeredPhysicalPrediction_tendsto_of_amplitude_and_covariance
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (ξ : ℕ → Space d) (c : ℂ) (hb : 1 < b)
    (p s : ℝ) (hs : 0 < s) (hθ : 0 < (environmentLaw d p).real {ω | Nonreturning ω a})
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    let rate N := physicalWindowRate s N
    let ν N := ProbabilityTheory.cond (rootedSignedLaw b d p (rate N)) (predictionEscapingGate a rank)
    let H := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank
    let P := H ⊔ rootedPathSigma (B := B) L M K slope a
    let F N := rootedAssignedPayoff (b := b) (predictionMidpointPhase (ξ N) a) (reverseState a)
    let G N := rootedAssignedPayoff (b := b) (predictionMidpointPhase (ξ N) a) a
    Tendsto (fun N => ∫ z, ‖(ν N)[F N | H] z-c‖ ∂ν N) atTop (𝓝 0) →
    Tendsto (fun N => ∫ z, ‖(ν N)[G N | H] z-c‖ ∂ν N) atTop (𝓝 0) →
    Tendsto (fun N => ∫ z, payoffPair (F N z) (G N z) ∂ν N) atTop (𝓝 (payoffPair c c)) →
    Tendsto (fun N => ∫ z, ‖(ν N)[F N | P] z-c‖ ∂ν N) atTop (𝓝 0) := by
  intro rate ν H P F G hF hG hcov
  letI : MeasurableSpace (RootedSignedSample b d) := Prod.instMeasurableSpace
  let π (N : ℕ) := rootedSignedLaw b d p (rate N)
  have hp (N : ℕ) : IsProbabilityMeasure (ν N) := by
    have : IsProbabilityMeasure (π N) := by
      unfold π rootedSignedLaw gridDigitLaw commonSignLaw
      infer_instance
    apply cond_isProbabilityMeasure
    intro he
    have hz : (π N).real (predictionEscapingGate a rank) = 0 := by
      simpa [π,Measure.real] using
        (congrArg ENNReal.toReal he)
    rw [predictionEscapingGate_real a rank p (rate N) (physicalWindowRate_pos s N)] at hz
    exact (mul_pos (div_pos (physicalWindowRate_pos s N) (by norm_num)) hθ).ne' hz
  have hF₁ (N : ℕ) (z : RootedSignedSample b d) : ‖F N z‖ ≤ 1 :=
    rootedAssignedPayoff_norm_le _ zero_le_one (fun q => by simp) _ z
  have hG₁ (N : ℕ) (z : RootedSignedSample b d) : ‖G N z‖ ≤ 1 :=
    rootedAssignedPayoff_norm_le _ zero_le_one (fun q => by simp) _ z
  have hiF (N : ℕ) : Measurable (F N) := measurable_rootedAssignedPayoff _ _
  have hiG (N : ℕ) : Measurable (G N) := measurable_rootedAssignedPayoff _ _
  let f N := (ν N)[F N | H]
  let g N := (ν N)[G N | H]
  have hbF (N : ℕ) : ∀ᵐ z ∂ν N, ‖f N z‖ ≤ 1 :=
    ae_bdd_norm_condExp_of_ae_bdd_norm (m := H) (ae_of_all _ (hF₁ N))
  have hbG (N : ℕ) : ∀ᵐ z ∂ν N, ‖g N z‖ ≤ 1 :=
    ae_bdd_norm_condExp_of_ae_bdd_norm (m := H) (ae_of_all _ (hG₁ N))
  have hiPair (N : ℕ) : Integrable (fun z => payoffPair (f N z) (g N z)) (ν N) :=
    integrable_payoffPair_of_norm_le (ν N) _ _ integrable_condExp.aestronglyMeasurable
      integrable_condExp.aestronglyMeasurable (hbF N) (hbG N)
  have hiCov (N : ℕ) : Integrable (fun z => payoffPair (F N z) (G N z)) (ν N) :=
    integrable_payoffPair_of_norm_le (ν N) _ _ (hiF N).aestronglyMeasurable (hiG N).aestronglyMeasurable
      (ae_of_all _ (hF₁ N)) (ae_of_all _ (hG₁ N))
  have hgraph : Tendsto (fun N => ∫ z, payoffPair (f N z) (g N z) ∂ν N) atTop
      (𝓝 (payoffPair c c)) := by
    exact payoffPair_integral_tendsto_of_L1 ν hp f g c
      (fun _ => integrable_condExp.aestronglyMeasurable)
      (fun _ => integrable_condExp.aestronglyMeasurable) hbF hbG hF hG
  let err N := ∫ ω, 1 - (1 - (rate N : ℝ))^(circuitLength a ω - 1)
    ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})
  have herr : Tendsto err atTop (𝓝 0) :=
    (physical_circuit_contamination_tendsto_zero p a).comp (predictionWindowRate_tendsto s hs)
  have hgap := (hgraph.sub hcov).add ((herr.div_const ((environmentLaw d p).real {ω | Nonreturning ω a})).const_mul 22)
  simp only [sub_self,zero_div,mul_zero,add_zero] at hgap
  let v N := ∫ z, ‖(ν N)[F N | P] z-f N z‖^2 ∂ν N
  have hv : Tendsto v atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgap
      (fun N => integral_nonneg fun _ => sq_nonneg _) fun N => ?_
    rw [← integral_sub (hiPair N) (hiCov N)]
    exact normalizedEscapingPhysicalPredictionVariance_le L M K slope rank hr a (ξ N)
      hb p (rate N) (physicalWindowRate_pos s N) hθ boxes hex
  have hfinal := (Real.continuous_sqrt.continuousAt.tendsto.comp hv).add hF
  simp only [Real.sqrt_zero,zero_add] at hfinal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfinal
    (fun N => integral_nonneg fun _ => norm_nonneg _) fun N => ?_
  haveI := hp N
  exact centeredFuturePrediction_L1_le (ν N) P H (F N) (hiF N) (hF₁ N) c

/-- Passing from the uniform port average to a specified incoming port
uses the nonnegative variance slack in (34). This needs only the
averaged physical covariance, so it never reroots a fixed-port law. -/
theorem physicalCovariance_tendsto_of_portSum (upper cov : ℕ → Port d → ℝ)
    (c : ℝ) (hu : ∀ v, Tendsto (fun N => upper N v) atTop (𝓝 c))
    (hle : ∀ N v, cov N v ≤ upper N v)
    (hcov : Tendsto (fun N => ∑ v, cov N v) atTop (𝓝 (∑ _ : Port d, c))) (v : Port d) :
    Tendsto (fun N => cov N v) atTop (𝓝 c) := by
  have ht := (tendsto_finsetSum Finset.univ fun v _ => hu v).sub hcov
  rw [sub_self] at ht
  have hdiff : Tendsto (fun N => upper N v - cov N v) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun N => sub_nonneg.mpr (hle N v)) fun N => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.single_le_sum (f := fun w => upper N w - cov N w)
      (fun w _ => sub_nonneg.mpr (hle N w)) (Finset.mem_univ v)
  simpa only [sub_zero,sub_sub_cancel] using (hu v).sub hdiff

end
end LorentzMirror.Homogenization
