import LorentzMirror.Homogenization.PredictionPortAveraging

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology ENNReal BigOperators unitInterval

namespace LorentzMirror.Homogenization

open Moments
noncomputable section
variable {d b B : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 500000 in
/-- The original first-stop concentration for all ports implies actual
enlarged-field centering at each port. The covariance is averaged
before using the nonnegative per-port variance slack. -/
theorem centeredPhysicalPrediction_tendsto_of_allPortAmplitudes
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (hd : 0 < d) (hesc : environmentLaw d p (escapeEvent hd) ≠ 0)
    (htight : IsTightMeasureSet {ρ : Measure (Path d) | ∃ N : ℕ, 0 < N ∧
      ρ = (stationaryEscapeLaw d p).map (centeredInterpolatedPath p N)})
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (ξ : Space d) (a : ℝ) (ha : 0 ≤ a)
    (h28 : ∀ s > 0, ∀ (v : Port d) (past : Bool),
      let q : State d := (0,v)
      Tendsto (fun N : ℕ => ∫ z, ‖reportedWalkMean (if past then q else reverseState q)
        (predictionMidpointPhase (Real.sqrt (p/(N:ℝ)) • ξ) q)
        (rootedGraphReport (B := B) L M K slope rank z) - ((s/(s+a) : ℝ) : ℂ)‖
        ∂predictionDoubleSourceLaw (b := b) p (physicalWindowRate s N) q rank) atTop (𝓝 0))
    (s : ℝ) (hs : 0 < s) (v : Port d) :
    let q : State d := (0,v)
    let ν N := cond (rootedSignedLaw b d p (physicalWindowRate s N)) (predictionEscapingGate q rank)
    let H := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank
    let P := H ⊔ rootedPathSigma (B := B) L M K slope q
    let F (N : ℕ) := rootedAssignedPayoff (b := b) (predictionMidpointPhase (Real.sqrt (p/(N:ℝ)) • ξ) q)
      (reverseState q)
    Tendsto (fun N => ∫ z, ‖(ν N)[F N | P] z-((s/(s+a) : ℝ) : ℂ)‖ ∂ν N) atTop (𝓝 0) := by
  intro q ν H P F
  letI : MeasurableSpace (RootedSignedSample b d) := Prod.instMeasurableSpace
  let c := ((s/(s+a) : ℝ) : ℂ)
  let qv (w : Port d) : State d := (0,w)
  let scale (N : ℕ) := Real.sqrt (p/(N:ℝ)) • ξ
  let rate := physicalWindowRate s
  let μ (w : Port d) (N : ℕ) :=
    cond (rootedSignedLaw b d p (rate N)) (predictionEscapingGate (qv w) rank)
  let fv (w : Port d) (N : ℕ) (past : Bool) :=
    rootedAssignedPayoff (b := b) (predictionMidpointPhase (scale N) (qv w))
      (if past then qv w else reverseState (qv w))
  let θ (w : Port d) := (environmentLaw d p).real {ω | Nonreturning ω (qv w)}
  let err (w : Port d) (N : ℕ) := ∫ ω, 1 - (1 - (rate N : ℝ))^(circuitLength (qv w) ω - 1)
    ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω (qv w)})
  have hθ (w : Port d) : 0 < θ w := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    change environmentLaw d p {ω | Nonreturning ω (0,w)} ≠ 0
    rw [LatticeSymmetry.nonreturning_mass_direction_independent p w (root hd).2]
    exact hesc
  have hμ (w : Port d) (N : ℕ) : IsProbabilityMeasure (μ w N) := by
    haveI : IsProbabilityMeasure (rootedSignedLaw b d p (rate N)) := by
      unfold rootedSignedLaw gridDigitLaw commonSignLaw
      infer_instance
    apply cond_isProbabilityMeasure
    intro he
    have hz : (rootedSignedLaw b d p (rate N)).real (predictionEscapingGate (qv w) rank) = 0 := by
      simp [Measure.real,he]
    rw [predictionEscapingGate_real (qv w) rank p (rate N) (physicalWindowRate_pos s N)] at hz
    exact (mul_pos (div_pos (physicalWindowRate_pos s N) (by norm_num)) (hθ w)).ne' hz
  have hL1 (w : Port d) (past : Bool) :
      Tendsto (fun N => ∫ z, ‖(μ w N)[fv w N past | H] z-c‖ ∂μ w N) atTop (𝓝 0) :=
    escapedPredictionAmplitude_L1_tendsto L M K slope rank hr (qv w) past scale c hb p s hs
      (hθ w) boxes hex (h28 s hs w past)
  have hm (w : Port d) (N : ℕ) (past : Bool) : Measurable (fv w N past) :=
    measurable_rootedAssignedPayoff _ _
  have h₁ (w : Port d) (N : ℕ) (past : Bool) (z : RootedSignedSample b d) :
      ‖fv w N past z‖ ≤ 1 :=
    rootedAssignedPayoff_norm_le _ zero_le_one (fun _ => by simp) _ z
  have hh (w : Port d) (N : ℕ) (past : Bool) :
      ∀ᵐ z ∂μ w N, ‖(μ w N)[fv w N past | H] z‖ ≤ 1 :=
    ae_bdd_norm_condExp_of_ae_bdd_norm (m := H) (ae_of_all _ (h₁ w N past))
  let graph (N : ℕ) (w : Port d) :=
    ∫ z, payoffPair ((μ w N)[fv w N false | H] z) ((μ w N)[fv w N true | H] z) ∂μ w N
  let cov (N : ℕ) (w : Port d) :=
    ∫ z, payoffPair (fv w N false z) (fv w N true z) ∂μ w N
  let upper (N : ℕ) (w : Port d) := graph N w + 22 * (err w N / θ w)
  have hgraph (w : Port d) : Tendsto (fun N => graph N w) atTop (𝓝 (payoffPair c c)) :=
    payoffPair_integral_tendsto_of_L1 (μ w) (hμ w)
      (fun N => (μ w N)[fv w N false | H]) (fun N => (μ w N)[fv w N true | H]) c
      (fun _ => integrable_condExp.aestronglyMeasurable) (fun _ => integrable_condExp.aestronglyMeasurable)
      (fun N => hh w N false) (fun N => hh w N true) (hL1 w false) (hL1 w true)
  have hu (w : Port d) : Tendsto (fun N => upper N w) atTop (𝓝 (payoffPair c c)) := by
    have he : Tendsto (err w) atTop (𝓝 0) :=
      (physical_circuit_contamination_tendsto_zero p (qv w)).comp (predictionWindowRate_tendsto s hs)
    simpa only [zero_div,mul_zero,add_zero] using (hgraph w).add ((he.div_const (θ w)).const_mul 22)
  have hle (N : ℕ) (w : Port d) : cov N w ≤ upper N w := by
    have h := normalizedEscapingPhysicalPredictionVariance_le (B := B) (b := b)
      L M K slope rank hr (qv w) (scale N) hb p (rate N) (physicalWindowRate_pos s N) (hθ w) boxes hex
    have hleft : 0 ≤ ∫ z, ‖(μ w N)[fv w N false | H ⊔ rootedPathSigma (B := B) L M K slope (qv w)] z -
        (μ w N)[fv w N false | H] z‖^2 ∂μ w N := integral_nonneg fun _ => sq_nonneg _
    have ig := integrable_payoffPair_of_norm_le (μ w N) _ _
      integrable_condExp.aestronglyMeasurable integrable_condExp.aestronglyMeasurable
      (hh w N false) (hh w N true)
    have ic := integrable_payoffPair_of_norm_le (μ w N) _ _
      (hm w N false).aestronglyMeasurable (hm w N true).aestronglyMeasurable
      (ae_of_all _ (h₁ w N false)) (ae_of_all _ (h₁ w N true))
    have hh := hleft.trans h
    change 0 ≤ (∫ z, payoffPair ((μ w N)[fv w N false | H] z) ((μ w N)[fv w N true | H] z) -
      payoffPair (fv w N false z) (fv w N true z) ∂μ w N) + 22 * (err w N / θ w) at hh
    rw [integral_sub ig ic] at hh
    change 0 ≤ graph N w - cov N w + 22 * (err w N / θ w) at hh
    dsimp only [upper]
    linarith
  have hsum : Tendsto (fun N => ∑ w : Port d, cov N w) atTop
      (𝓝 (∑ _ : Port d, payoffPair c c)) := by
    have hc : payoffPair c c = (s/(s+a))^2 := by simp only [payoffPair,c,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,pow_two]
    simp only [hc]
    exact physicalCovariance_portSum_tendsto_of_amplitude L M K slope rank hr hb p hd hesc
      htight boxes hex ξ a ha (fun r hr₀ w => h28 r hr₀ w false) s hs
  have hcov := physicalCovariance_tendsto_of_portSum upper cov (payoffPair c c) hu hle hsum v
  exact centeredPhysicalPrediction_tendsto_of_amplitude_and_covariance
    L M K slope rank hr q scale c hb p s hs (hθ v) boxes hex (hL1 v false) (hL1 v true) hcov

end
end LorentzMirror.Homogenization
