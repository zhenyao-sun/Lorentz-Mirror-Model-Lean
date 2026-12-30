import LorentzMirror.Homogenization.PredictionPhysicalExit
import LorentzMirror.Homogenization.RestrictedPredictionVariance
import LorentzMirror.Homogenization.EscapeConditionalPrediction

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open Moments Retention
noncomputable section
variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The exact escaping physical two-source version of the variance
inequality. The rank and the observed past source are those of the
original signed network. The error includes the two actual fair
signs, and is written in the unnormalized law. -/
theorem escapingPhysicalPredictionVariance_le
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (ξ : Space d) (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    let μ := (rootedSignedLaw b d p rate).restrict
      {s | rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank (reverseState a) s}
    let ν := μ.restrict (predictionEscapeEvent a)
    let H := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank
    let P := H ⊔ rootedPathSigma (B := B) L M K slope a
    let F := rootedAssignedPayoff (b := b) (predictionMidpointPhase ξ a) (reverseState a)
    let G := rootedAssignedPayoff (b := b) (predictionMidpointPhase ξ a) a
    (∫ s, ‖ν[F | P] s - ν[F | H] s‖^2 ∂ν) ≤
      (∫ s, payoffPair (ν[F | H] s) (ν[G | H] s) - payoffPair (F s) (G s) ∂ν) +
        22 * ((rate : ℝ) / 4 * ∫ ω, 1 - (1 - (rate : ℝ))^(circuitLength a ω - 1)
          ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})) := by
  intro μ ν H P F G
  let Ω := RootedSignedSample b d
  letI : MeasurableSpace Ω := Prod.instMeasurableSpace
  have : IsProbabilityMeasure (rootedSignedLaw b d p rate) := by
    unfold rootedSignedLaw gridDigitLaw commonSignLaw
    infer_instance
  have : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  let f := predictionMidpointPhase ξ a
  have hf (q : State d) : ‖f q‖ ≤ 1 := by simp [f]
  have hF : Measurable F := measurable_rootedAssignedPayoff f _
  have hG : Measurable G := measurable_rootedAssignedPayoff f _
  have hfb (s : Ω) : ‖F s‖ ≤ 1 := rootedAssignedPayoff_norm_le f zero_le_one hf _ _
  have hgb (s : Ω) : ‖G s‖ ≤ 1 := rootedAssignedPayoff_norm_le f zero_le_one hf _ _
  have hH := rootedHierarchicalGraphSigma_le (B := B) (b := b) L M K slope rank
  have hP := sup_le hH (rootedPathSigma_le (B := B) (b := b) L M K slope a)
  let u (q : State d) (s : Ω) := reportedWalkMean q f (rootedGraphReport (B := B) L M K slope rank s)
  have hFu : μ[F | H] =ᵐ[μ] u (reverseState a) :=
    rootedConditionalMean_eq_reportedWalkMean_on_twoSources (B := B) L M K slope rank
      hr a (reverseState a) f zero_le_one hf hb p rate hpos
  have hGu : μ[G | H] =ᵐ[μ] u a := by
    have h := rootedConditionalMean_eq_reportedWalkMean_on_twoSources (B := B) L M K slope rank
      hr (reverseState a) a f zero_le_one hf hb p rate hpos
    simpa only [μ,H,G,u,and_comm] using h
  have hmain := physicalTwoSourcePrediction_integral_le (B := B) (b := b) L M K slope rank
    hr a (reverseState a) (reverseState_ne a).symm f hf hb p rate hpos
  have hvar : (∫ s, ‖μ[F | P] s-μ[F | H] s‖^2 ∂μ) ≤
      ∫ s, payoffPair (μ[F | H] s) (μ[G | H] s) - payoffPair (F s) (G s) ∂μ := by
    have hleft : (∫ s, ‖μ[F | P] s-μ[F | H] s‖^2 ∂μ) =
        ∫ s, ‖μ[F | P] s-u (reverseState a) s‖^2 ∂μ :=
      integral_congr_ae (hFu.mono fun s hs => by dsimp only; rw [hs])
    have hright : (∫ s, payoffPair (μ[F | H] s) (μ[G | H] s) - payoffPair (F s) (G s) ∂μ) =
        ∫ s, payoffPair (u (reverseState a) s) (u a s) - payoffPair (F s) (G s) ∂μ :=
      integral_congr_ae (by
        filter_upwards [hFu,hGu] with s hs ht
        exact congrArg (fun x => x - payoffPair (F s) (G s)) (congrArg₂ payoffPair hs ht))
    rw [hleft,hright]
    exact hmain
  have h := restrictedPredictionVariance_le μ hH hP (predictionEscapeEvent a)
    (measurableSet_predictionEscapeEvent a) F G hF hG hfb hgb hvar
  have hrho := rootedGraphDoubleSource_returning_mass_real (b := b) rank hr a p rate hpos boxes hex
  change μ.real (predictionEscapeEvent a)ᶜ = _ at hrho
  rw [hrho] at h
  exact h

/-- The escaping graph event is exactly the original double-source
Palm gate, as a restriction of the signed law. -/
theorem predictionEscapingGate_restrict_eq
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    ((rootedSignedLaw b d p rate).restrict
      {s | rootedOutgoingCutSource rank a s ∧ rootedOutgoingCutSource rank (reverseState a) s}).restrict
        (predictionEscapeEvent a) =
    (rootedSignedLaw b d p rate).restrict (predictionEscapingGate a rank) := by
  rw [Measure.restrict_restrict (measurableSet_predictionEscapeEvent a)]
  apply Measure.restrict_congr_set
  filter_upwards [rootedDoubleSource_iff_graphSources_ae (b := b) p rate hpos rank hr a boxes hex] with z hz
  apply propext
  change (Nonreturning (sampleMatching z.1) a ∧
    (rootedOutgoingCutSource rank a z ∧ rootedOutgoingCutSource rank (reverseState a) z)) ↔
    (rootedDoubleSourceProjection z ∈ doubleSourceEvent a rank ∧ Nonreturning (sampleMatching z.1) a)
  exact and_comm.trans (and_congr_left' hz.symm)

theorem predictionEscapingGate_real (a : State d) (rank : State d → ℕ)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    (rootedSignedLaw b d p rate).real (predictionEscapingGate a rank) =
      (rate : ℝ) / 4 * (environmentLaw d p).real {ω | Nonreturning ω a} := by
  unfold predictionEscapingGate Measure.real
  rw [(rootedDoubleSourceProjection_preserves (b := b) p rate).measure_preimage
    (measurableSet_escapingDoubleSource a rank).nullMeasurableSet,
    escapingDoubleSource_mass p a rate hpos rank]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hpos.le, ENNReal.toReal_ofNat]
  ring

/-- Normalized physical (34) variance transfer, with the positive
escape mass made explicit. The covariance is under the actual
escaping signed Palm law. -/
theorem normalizedEscapingPhysicalPredictionVariance_le
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (ξ : Space d) (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (hθ : 0 < (environmentLaw d p).real {ω | Nonreturning ω a})
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    let ν := ProbabilityTheory.cond (rootedSignedLaw b d p rate) (predictionEscapingGate a rank)
    let H := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank
    let P := H ⊔ rootedPathSigma (B := B) L M K slope a
    let F := rootedAssignedPayoff (b := b) (predictionMidpointPhase ξ a) (reverseState a)
    let G := rootedAssignedPayoff (b := b) (predictionMidpointPhase ξ a) a
    (∫ s, ‖ν[F | P] s - ν[F | H] s‖^2 ∂ν) ≤
      (∫ s, payoffPair (ν[F | H] s) (ν[G | H] s) - payoffPair (F s) (G s) ∂ν) +
        22 * ((∫ ω, 1 - (1 - (rate : ℝ))^(circuitLength a ω - 1)
          ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})) /
          (environmentLaw d p).real {ω | Nonreturning ω a}) := by
  intro ν H P F G
  let D := predictionEscapingGate (b := b) a rank
  let μ := rootedSignedLaw b d p rate
  let η := μ.restrict D
  let c : ℝ≥0∞ := (μ D)⁻¹
  let θ := (environmentLaw d p).real {ω | Nonreturning ω a}
  let ρ := ∫ ω, 1 - (1 - (rate : ℝ))^(circuitLength a ω - 1)
          ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})
  have hn : μ.real D = (rate : ℝ)/4 * θ := predictionEscapingGate_real a rank p rate hpos
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (by
    intro h
    have hz : μ.real D = 0 := by simp [Measure.real,h]
    rw [hn] at hz
    exact (by positivity : 0 < (rate : ℝ)/4 * θ).ne' hz)
  have : IsProbabilityMeasure μ := by
    unfold μ rootedSignedLaw gridDigitLaw commonSignLaw
    infer_instance
  have : IsFiniteMeasure η := by dsimp only [η]; infer_instance
  have hν : ν = c • η := rfl
  have hF : Integrable F η :=
    (integrable_const (1 : ℝ)).mono' (measurable_rootedAssignedPayoff _ _).aestronglyMeasurable
      (ae_of_all _ fun z => rootedAssignedPayoff_norm_le _ zero_le_one (fun q => by simp) _ z)
  have hG : Integrable G η :=
    (integrable_const (1 : ℝ)).mono' (measurable_rootedAssignedPayoff _ _).aestronglyMeasurable
      (ae_of_all _ fun z => rootedAssignedPayoff_norm_le _ zero_le_one (fun q => by simp) _ z)
  have hH := rootedHierarchicalGraphSigma_le (B := B) (b := b) L M K slope rank
  have hP := sup_le hH (rootedPathSigma_le (B := B) (b := b) L M K slope a)
  have hFp : ν[F | P] =ᵐ[ν] η[F | P] := by
    rw [hν]
    exact @conditionalPrediction_smul_measure _ Prod.instMeasurableSpace η _ P hP c hc F hF
  have hFh : ν[F | H] =ᵐ[ν] η[F | H] := by
    rw [hν]
    exact @conditionalPrediction_smul_measure _ Prod.instMeasurableSpace η _ H hH c hc F hF
  have hGh : ν[G | H] =ᵐ[ν] η[G | H] := by
    rw [hν]
    exact @conditionalPrediction_smul_measure _ Prod.instMeasurableSpace η _ H hH c hc G hG
  have hleft : (∫ s, ‖ν[F | P] s - ν[F | H] s‖^2 ∂ν) =
      ∫ s, ‖η[F | P] s - η[F | H] s‖^2 ∂ν :=
    integral_congr_ae (by filter_upwards [hFp,hFh] with z h₁ h₂; rw [h₁,h₂])
  have hright : (∫ s, payoffPair (ν[F | H] s) (ν[G | H] s) - payoffPair (F s) (G s) ∂ν) =
      ∫ s, payoffPair (η[F | H] s) (η[G | H] s) - payoffPair (F s) (G s) ∂ν :=
    integral_congr_ae (by filter_upwards [hFh,hGh] with z h₁ h₂; rw [h₁,h₂])
  rw [hleft,hright]
  conv_lhs => rw [hν, integral_smul_measure, smul_eq_mul]
  conv_rhs => rw [hν, integral_smul_measure, smul_eq_mul]
  have hi := escapingPhysicalPredictionVariance_le (B := B) (b := b) L M K slope rank hr a ξ
    hb p rate hpos boxes hex
  dsimp only at hi
  rw [predictionEscapingGate_restrict_eq (b := b) rank hr a p rate hpos boxes hex] at hi
  have hmul := mul_le_mul_of_nonneg_left hi (ENNReal.toReal_nonneg (a := c))
  have herr : c.toReal * (22 * ((rate : ℝ)/4 * ρ)) = 22*(ρ/θ) := by
    simp only [c, ENNReal.toReal_inv]
    change (μ.real D)⁻¹ * (22 * ((rate : ℝ)/4 * ρ)) = _
    rw [hn]
    field_simp [hpos.ne',hθ.ne']
  simpa only [η,μ,D,H,P,F,G,ρ,θ,mul_add,herr] using hmul

/-- The normalized prediction perturbation in (34). The two fair
sign factors and the planted cut cancel against the exact escaping
root mass, leaving only the returning-circuit to escape ratio. -/
theorem normalizedEscapingPhysicalPrediction_gap_le
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (hθ : 0 < (environmentLaw d p).real {ω | Nonreturning ω a})
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (m : MeasurableSpace (RootedSignedSample b d))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (RootedSignedSample b d)))
    (X : RootedSignedSample b d → ℂ)
    (hX : @Measurable (RootedSignedSample b d) ℂ Prod.instMeasurableSpace _ X)
    (hX₁ : ∀ z, ‖X z‖ ≤ 1) :
    let μ := predictionDoubleSourceLaw (b := b) p rate a rank
    let ν := ProbabilityTheory.cond (rootedSignedLaw b d p rate) (predictionEscapingGate a rank)
    (∫ z, ‖ν[X | m] z-μ[X | m] z‖ ∂ν) ≤
      2 * ((∫ ω, 1 - (1 - (rate : ℝ))^(circuitLength a ω - 1)
          ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})) /
        (environmentLaw d p).real {ω | Nonreturning ω a}) := by
  intro μ ν
  let Ω := RootedSignedSample b d
  letI : MeasurableSpace Ω := Prod.instMeasurableSpace
  let ν₀ := rootedSignedLaw b d p rate
  let D := rootedDoubleSourceProjection (b := b) ⁻¹' doubleSourceEvent a rank
  let S := predictionEscapingGate (b := b) a rank
  let A := predictionEscapeEvent (b := b) a
  let G : Set Ω := {z | rootedOutgoingCutSource rank a z ∧
    rootedOutgoingCutSource rank (reverseState a) z}
  let μ₀ := ν₀.restrict G
  let η := μ₀.restrict A
  let c := (ν₀ S)⁻¹
  let k := (ν₀ D)⁻¹
  have hη : η = ν₀.restrict S :=
    predictionEscapingGate_restrict_eq rank hr a p rate hpos boxes hex
  have hμ₀ : μ₀ = ν₀.restrict D := by
    apply Measure.restrict_congr_set
    filter_upwards [rootedDoubleSource_iff_graphSources_ae (b := b) p rate hpos rank hr a boxes hex]
      with z hz
    exact propext hz.symm
  have hμ : μ = k • μ₀ := by rw [hμ₀]; rfl
  have hν : ν = c • η := by rw [hη]; rfl
  have hcpos : 0 < ν₀.real S := by rw [predictionEscapingGate_real a rank p rate hpos]; positivity
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (fun hz => hcpos.ne' (by simp [Measure.real,hz]))
  have hD0 : ν₀ D ≠ 0 := by
    intro hd
    have hsub : S ⊆ D := fun _ he => he.1
    have hz := measure_mono_null hsub hd
    exact hcpos.ne' (by simp [Measure.real,hz])
  have hk : k ≠ ⊤ := ENNReal.inv_ne_top.mpr hD0
  have : IsProbabilityMeasure ν₀ := by
    unfold ν₀ rootedSignedLaw gridDigitLaw commonSignLaw
    infer_instance
  have : IsFiniteMeasure μ₀ := by dsimp only [μ₀]; infer_instance
  have : IsFiniteMeasure η := by dsimp only [η]; infer_instance
  have hXi : Integrable X μ₀ := Integrable.of_bound hX.aestronglyMeasurable 1 (ae_of_all _ hX₁)
  have heν : ν[X | m] =ᵐ[ν] η[X | m] := by
    rw [hν]
    exact @conditionalPrediction_smul_measure _ Prod.instMeasurableSpace η _ m hm c hc X hXi.restrict
  have heμ : μ[X | m] =ᵐ[ν] μ₀[X | m] := by
    have he : μ[X | m] =ᵐ[μ] μ₀[X | m] := by
      rw [hμ]
      exact @conditionalPrediction_smul_measure _ Prod.instMeasurableSpace μ₀ _ m hm k hk X hXi
    have hcond : ν = ProbabilityTheory.cond μ A := (predictionDoubleSourceLaw_escaping_cond p rate a rank).symm
    rw [hcond]
    exact Measure.ae_smul_measure (ae_restrict_of_ae he) _
  rw [integral_congr_ae (by filter_upwards [heν,heμ] with z h₁ h₂; rw [h₁,h₂]),
    hν,integral_smul_measure,smul_eq_mul]
  have h := rootedTwoSource_escape_prediction_gap_le rank hr a p rate hpos boxes hex m hm X hX hX₁
  refine (mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg).trans_eq ?_
  simp only [c,ENNReal.toReal_inv]
  change (ν₀.real S)⁻¹ * _ = _
  rw [predictionEscapingGate_real a rank p rate hpos]
  field_simp [hpos.ne',hθ.ne'] <;> norm_num

end
end LorentzMirror.Homogenization
