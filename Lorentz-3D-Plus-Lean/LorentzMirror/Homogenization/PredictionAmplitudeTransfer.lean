import LorentzMirror.Homogenization.PhysicalPredictionVariance

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open Moments Retention
noncomputable section
variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The two (28) readouts under the original two-source law are the
conditional means of the same actual midpoint phase, for either
physical half. -/
theorem predictionDoubleSourceLaw_condExp_eq_walkMean
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (past : Bool) (ξ : Space d) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    let μ := predictionDoubleSourceLaw (b := b) p rate a rank
    let H := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank
    let q := if past then a else reverseState a
    let f := predictionMidpointPhase ξ a
    μ[rootedAssignedPayoff f q | H] =ᵐ[μ] fun z =>
      reportedWalkMean q f (rootedGraphReport (B := B) L M K slope rank z) := by
  intro μ H q f
  let Ω := RootedSignedSample b d
  letI : MeasurableSpace Ω := Prod.instMeasurableSpace
  let ν := rootedSignedLaw b d p rate
  let D := rootedDoubleSourceProjection (b := b) ⁻¹' doubleSourceEvent a rank
  let G : Set Ω := {s | rootedOutgoingCutSource rank a s ∧
    rootedOutgoingCutSource rank (reverseState a) s}
  let η := ν.restrict G
  let c := (ν D)⁻¹
  have hrestrict : η = ν.restrict D := by
    apply Measure.restrict_congr_set
    filter_upwards [rootedDoubleSource_iff_graphSources_ae (b := b) p rate hpos rank hr a boxes hex]
      with s hs
    exact propext hs.symm
  have hμ : μ = c • η := by rw [hrestrict]; rfl
  haveI : IsProbabilityMeasure ν := by unfold ν rootedSignedLaw gridDigitLaw commonSignLaw; infer_instance
  haveI : IsFiniteMeasure η := by dsimp only [η]; infer_instance
  let F := rootedAssignedPayoff (b := b) f q
  have hf (r : State d) : ‖f r‖ ≤ 1 := by simp [f]
  have hF : Integrable F η := (integrable_const (1 : ℝ)).mono'
    (measurable_rootedAssignedPayoff _ _).aestronglyMeasurable
    (ae_of_all _ fun z => rootedAssignedPayoff_norm_le f zero_le_one hf q z)
  have hm : H ≤ (Prod.instMeasurableSpace : MeasurableSpace Ω) :=
    rootedHierarchicalGraphSigma_le (B := B) (b := b) L M K slope rank
  by_cases hD : ν D = 0
  · rw [hrestrict,Measure.restrict_eq_zero.mpr hD,smul_zero] at hμ
    rw [hμ,ae_zero]
    exact Filter.eventually_bot
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hD
  have hscale : μ[F | H] =ᵐ[μ] η[F | H] := by
    rw [hμ]
    exact @conditionalPrediction_smul_measure _ Prod.instMeasurableSpace η _ H hm c hc F hF
  have hmean : η[F | H] =ᵐ[η] fun z =>
      reportedWalkMean q f (rootedGraphReport (B := B) L M K slope rank z) := by
    cases past
    · exact rootedConditionalMean_eq_reportedWalkMean_on_twoSources (B := B) L M K slope rank
        hr a (reverseState a) f zero_le_one hf hb p rate hpos
    · have h := rootedConditionalMean_eq_reportedWalkMean_on_twoSources (B := B) L M K slope rank
        hr (reverseState a) a f zero_le_one hf hb p rate hpos
      simpa only [η,ν,H,F,q,G,and_comm,ite_true] using h
  refine hscale.trans ?_
  rw [hμ]
  exact Measure.ae_smul_measure hmean c

/-- The exact physical concentration error from (28) controls the
escaping first conditional mean at the same rate. The term from
changing the conditional law is the returning-circuit error. -/
theorem escapedPredictionAmplitude_L1_le
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (past : Bool) (ξ : Space d) (c : ℂ) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (hθ : 0 < (environmentLaw d p).real {ω | Nonreturning ω a})
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    let μ := predictionDoubleSourceLaw (b := b) p rate a rank
    let A := predictionEscapeEvent (b := b) a
    let ν := ProbabilityTheory.cond (rootedSignedLaw b d p rate) (predictionEscapingGate a rank)
    let H := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank
    let q := if past then a else reverseState a
    let f := predictionMidpointPhase ξ a
    (∫ z, ‖ν[rootedAssignedPayoff f q | H] z-c‖ ∂ν) ≤
      (μ.real A)⁻¹ *
        (∫ z, ‖reportedWalkMean q f (rootedGraphReport (B := B) L M K slope rank z)-c‖ ∂μ) +
      2 * ((∫ ω, 1 - (1 - (rate : ℝ))^(circuitLength a ω - 1)
          ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})) /
            (environmentLaw d p).real {ω | Nonreturning ω a}) := by
  intro μ A ν H q f
  let Ω := RootedSignedSample b d
  letI : MeasurableSpace Ω := Prod.instMeasurableSpace
  let F := rootedAssignedPayoff (b := b) f q
  let u (z : Ω) := reportedWalkMean q f (rootedGraphReport (B := B) L M K slope rank z)
  haveI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    (ProbabilityTheory.cond (rootedSignedLaw b d p rate) _))
  have hnorm : ν = ProbabilityTheory.cond μ A :=
    (predictionDoubleSourceLaw_escaping_cond p rate a rank).symm
  haveI : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure
    (ProbabilityTheory.cond (rootedSignedLaw b d p rate) _))
  have hf (r : State d) : ‖f r‖ ≤ 1 := by simp [f]
  have hmain := normalizedEscapingPhysicalPrediction_gap_le (b := b) rank hr a p rate hpos hθ
    boxes hex H (rootedHierarchicalGraphSigma_le (B := B) (b := b) L M K slope rank)
    F (measurable_rootedAssignedPayoff _ _) (rootedAssignedPayoff_norm_le f zero_le_one hf q)
  have hμu : μ[F | H] =ᵐ[μ] u :=
    predictionDoubleSourceLaw_condExp_eq_walkMean (B := B) L M K slope rank hr a past ξ hb p rate hpos boxes hex
  have hi : Integrable (fun z => ‖μ[F | H] z-c‖) μ :=
    (integrable_condExp.sub (integrable_const c)).norm
  have hiν : Integrable (fun z => μ[F | H] z) ν := by
    rw [hnorm]
    by_cases h : μ A = 0
    · rw [cond_eq_zero_of_meas_eq_zero h]
      exact integrable_zero_measure
    · exact integrable_condExp.restrict.smul_measure (ENNReal.inv_ne_top.mpr h)
  have hgap : Integrable (fun z => ‖ν[F | H] z-μ[F | H] z‖) ν :=
    (integrable_condExp.sub hiν).norm
  have hR : Integrable (fun z => ‖μ[F | H] z-c‖) ν := (hiν.sub (integrable_const c)).norm
  have htri : (∫ z, ‖ν[F | H] z-c‖ ∂ν) ≤
      (∫ z, ‖ν[F | H] z-μ[F | H] z‖ ∂ν) + ∫ z, ‖μ[F | H] z-c‖ ∂ν := by
    rw [← integral_add hgap hR]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hgap.add hR)
    exact ae_of_all _ fun z => by
      change ‖ν[F | H] z-c‖ ≤ ‖ν[F | H] z-μ[F | H] z‖ + ‖μ[F | H] z-c‖
      simpa only [sub_add_sub_cancel] using norm_add_le (ν[F | H] z-μ[F | H] z) (μ[F | H] z-c)
  have hrest : (∫ z, ‖μ[F | H] z-c‖ ∂ν) ≤ (μ.real A)⁻¹ * ∫ z, ‖u z-c‖ ∂μ := by
    have he : (∫ z, ‖μ[F | H] z-c‖ ∂μ) = ∫ z, ‖u z-c‖ ∂μ :=
      integral_congr_ae (hμu.mono fun z hz => congrArg (fun x => ‖x-c‖) hz)
    rw [hnorm,ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv, ← he]
    exact mul_le_mul_of_nonneg_left
      (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => norm_nonneg _) hi)
      (inv_nonneg.mpr ENNReal.toReal_nonneg)
  exact htri.trans ((add_le_add hmain hrest).trans_eq (add_comm _ _))

/-- The physical window rates approach zero through positive cut rates. -/
theorem predictionWindowRate_tendsto (s : ℝ) (hs : 0 < s) :
    Tendsto (fun N => (physicalWindowRate s N : ℝ)) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have he : (fun N : ℕ => (physicalWindowRate s N : ℝ)) =ᶠ[atTop] (fun N => s/(N:ℝ)) :=
      physicalWindowRate_eventually_eq s hs
    exact (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).congr' he.symm
  · exact Eventually.of_forall (physicalWindowRate_pos s)

/-- Original normalization in (23): imposing escape on the physical
two-source event keeps an asymptotically full fraction. -/
theorem predictionDoubleSourceLaw_escape_tendsto (p : ℝ) (a : State d)
    (rank : State d → ℕ) (s : ℝ) (hs : 0 < s)
    (hθ : 0 < (environmentLaw d p).real {ω | Nonreturning ω a}) :
    Tendsto (fun N => (predictionDoubleSourceLaw (b := b) p (physicalWindowRate s N) a rank).real
      (predictionEscapeEvent a)) atTop (𝓝 1) := by
  have h := (physical_separated_fraction_tendsto_zero p a hθ).comp (predictionWindowRate_tendsto s hs)
  have hμ (N : ℕ) : IsProbabilityMeasure (predictionDoubleSourceLaw (b := b) p (physicalWindowRate s N) a rank) := by
    have : IsProbabilityMeasure (rootedSignedLaw b d p (physicalWindowRate s N)) := by
      unfold rootedSignedLaw gridDigitLaw commonSignLaw
      infer_instance
    unfold predictionDoubleSourceLaw
    apply cond_isProbabilityMeasure
    intro hD
    have hS : (rootedSignedLaw b d p (physicalWindowRate s N)) (predictionEscapingGate a rank) = 0 :=
      measure_mono_null (fun _ h => h.1) hD
    have hreal := predictionEscapingGate_real (b := b) a rank p (physicalWindowRate s N)
      (physicalWindowRate_pos s N)
    have hz : (rootedSignedLaw b d p (physicalWindowRate s N)).real (predictionEscapingGate a rank) = 0 := by
      simp [Measure.real,hS]
    rw [hreal] at hz
    exact (mul_pos (div_pos (physicalWindowRate_pos s N) (by norm_num)) hθ).ne' hz
  have hcompl (N : ℕ) : (predictionDoubleSourceLaw (b := b) p (physicalWindowRate s N) a rank).real
        (predictionEscapeEvent a) =
      1 - (predictionDoubleSourceLaw (b := b) p (physicalWindowRate s N) a rank).real
        (predictionEscapeEvent a)ᶜ := by
    have := hμ N
    rw [measureReal_compl (measurableSet_predictionEscapeEvent a),probReal_univ,sub_sub_cancel]
  have hret : Tendsto (fun N => (predictionDoubleSourceLaw (b := b) p (physicalWindowRate s N) a rank).real
      (predictionEscapeEvent a)ᶜ) atTop (𝓝 0) :=
    h.congr (fun N => (predictionDoubleSourceLaw_returning_real p (physicalWindowRate s N)
      (physicalWindowRate_pos s N) a rank hθ).symm)
  simpa only [sub_zero,← hcompl] using (tendsto_const_nhds.sub hret : Tendsto _ atTop (𝓝 ((1:ℝ)-0)))

/-- First-mean convergence under the actual escaping signed law from
the physical concentration (28) on the original two-source law. The
rate and the midpoint frequencies may vary with the physical scale. -/
theorem escapedPredictionAmplitude_L1_tendsto
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (past : Bool) (ξ : ℕ → Space d) (c : ℂ) (hb : 1 < b)
    (p s : ℝ) (hs : 0 < s) (hθ : 0 < (environmentLaw d p).real {ω | Nonreturning ω a})
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    let rate N := physicalWindowRate s N
    let μ N := predictionDoubleSourceLaw (b := b) p (rate N) a rank
    let ν N := ProbabilityTheory.cond (rootedSignedLaw b d p (rate N)) (predictionEscapingGate a rank)
    let H := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank
    let q := if past then a else reverseState a
    let f N := predictionMidpointPhase (ξ N) a
    Tendsto (fun N => ∫ z, ‖reportedWalkMean q (f N) (rootedGraphReport (B := B)
      L M K slope rank z) - c‖ ∂μ N) atTop (𝓝 0) →
    Tendsto (fun N => ∫ z, ‖(ν N)[rootedAssignedPayoff (f N) q | H] z - c‖ ∂ν N) atTop (𝓝 0) := by
  intro rate μ ν H q f hAmp
  let θ := (environmentLaw d p).real {ω | Nonreturning ω a}
  let ρ N := ∫ ω, 1 - (1 - (rate N : ℝ)) ^ (circuitLength a ω - 1)
    ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})
  let A := predictionEscapeEvent (b := b) a
  have hρ : Tendsto ρ atTop (𝓝 0) :=
    (physical_circuit_contamination_tendsto_zero p a).comp (predictionWindowRate_tendsto s hs)
  have hfrac : Tendsto (fun N => ρ N/θ) atTop (𝓝 0) := by
    simpa only [zero_div] using hρ.div_const θ
  have hMass : Tendsto (fun N => (μ N).real A) atTop (𝓝 1) :=
    predictionDoubleSourceLaw_escape_tendsto p a rank s hs hθ
  have hInv := hMass.inv₀ one_ne_zero
  have h := (hInv.mul hAmp).add (hfrac.const_mul 2)
  simp only [inv_one,mul_zero,zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun N => integral_nonneg fun _ => norm_nonneg _) ?_
  intro N
  exact escapedPredictionAmplitude_L1_le (B := B) L M K slope rank hr a past (ξ N) c hb
    p (rate N) (physicalWindowRate_pos s N) hθ boxes hex

/-- The actual stopped phase expectation converges to the amplitude
in (28). This version keeps the physical cut distances and midpoint
phases, and works with either half of the rooted pair. -/
theorem actualStoppedPhase_tendsto_of_amplitudeAt
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (past : Bool) (ξ : ℕ → Space d) (c : ℂ) (hb : 1 < b)
    (p s : ℝ) (hs : 0 < s) (hθ : 0 < (environmentLaw d p).real {ω | Nonreturning ω a})
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    let rate N := physicalWindowRate s N
    let μ N := predictionDoubleSourceLaw (b := b) p (rate N) a rank
    let ν N := ProbabilityTheory.cond (rootedSignedLaw b d p (rate N)) (predictionEscapingGate a rank)
    let q := if past then a else reverseState a
    let f N := predictionMidpointPhase (ξ N) a
    let read := physicalClockReadoutAt a ∘ predictionGeometry (b := b)
    Tendsto (fun N => ∫ z, ‖reportedWalkMean q (f N) (rootedGraphReport (B := B)
      L M K slope rank z) - c‖ ∂μ N) atTop (𝓝 0) →
    Tendsto (fun N => ∫ z,
      let n := if past then (read z).2.1 else (read z).2.2
      f N (stateAtInt (read z).1 a (if past then -(n:ℤ) else (n:ℤ))) ∂ν N) atTop (𝓝 c) := by
  intro rate μ ν q f read hAmp
  let H := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank
  let F N := rootedAssignedPayoff (b := b) (f N) q
  let err (N : ℕ) := ∫ z, ‖(ν N)[F N | H] z-c‖ ∂ν N
  have hI : Tendsto err atTop (𝓝 0) :=
    escapedPredictionAmplitude_L1_tendsto L M K slope rank hr a past ξ c hb p s hs hθ boxes hex hAmp
  have hesc : environmentLaw d p {ω | Nonreturning ω a} ≠ 0 := fun h => by simp [Measure.real,h] at hθ
  have hP (N : ℕ) : IsProbabilityMeasure (ν N) := by
    have : IsProbabilityMeasure (rootedSignedLaw b d p (rate N)) := by
      unfold rootedSignedLaw gridDigitLaw commonSignLaw
      infer_instance
    apply cond_isProbabilityMeasure
    intro ht
    have hr := predictionEscapingGate_real (b := b) a rank p (rate N) (physicalWindowRate_pos s N)
    have hreal : (rootedSignedLaw b d p (rate N)).real (predictionEscapingGate a rank) = 0 := by
      simp [Measure.real,ht]
    rw [hr] at hreal
    exact (mul_pos (div_pos (physicalWindowRate_pos s N) (by norm_num)) hθ).ne' hreal
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hI
    (fun _ => norm_nonneg _) ?_
  intro N
  have := hP N
  let J (z : RootedSignedSample b d) :=
    let n := if past then (read z).2.1 else (read z).2.2
    f N (stateAtInt (read z).1 a (if past then -(n:ℤ) else (n:ℤ)))
  have hphase : F N =ᵐ[ν N] J :=
    predictionEscapingGate_ae_exitPhaseAt (b := b) p a (rate N)
      (physicalWindowRate_pos s N) (physicalWindowRate_lt_one s N) rank hesc (ξ N) past
  change ‖(∫ z, J z ∂ν N) - c‖ ≤ err N
  rw [← integral_congr_ae hphase]
  have hm := rootedHierarchicalGraphSigma_le (B := B) (b := b) L M K slope rank
  have hE : (∫ z, (ν N)[F N | H] z ∂ν N) = ∫ z, F N z ∂ν N := integral_condExp hm
  change ‖(∫ z, F N z ∂ν N) - c‖ ≤ err N
  rw [← hE, ← show (∫ _z : RootedSignedSample b d, c ∂ν N) = c by simp,
    ← integral_sub integrable_condExp (integrable_const c)]
  exact norm_integral_le_integral_norm _

theorem actualStoppedPhase_tendsto_of_amplitude
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hd : 0 < d) (past : Bool) (ξ : ℕ → Space d) (c : ℂ) (hb : 1 < b)
    (p s : ℝ) (hs : 0 < s) (hθ : 0 < (environmentLaw d p).real (escapeEvent hd))
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    let a := root hd
    let rate N := physicalWindowRate s N
    let μ N := predictionDoubleSourceLaw (b := b) p (rate N) a rank
    let ν N := ProbabilityTheory.cond (rootedSignedLaw b d p (rate N)) (predictionEscapingGate a rank)
    let q := if past then a else reverseState a
    let f N := predictionMidpointPhase (ξ N) a
    let read := physicalClockReadout hd ∘ predictionGeometry (b := b)
    Tendsto (fun N => ∫ z, ‖reportedWalkMean q (f N) (rootedGraphReport (B := B)
      L M K slope rank z) - c‖ ∂μ N) atTop (𝓝 0) →
    Tendsto (fun N => ∫ z,
      let n := if past then (read z).2.1 else (read z).2.2
      f N (stateAtInt (read z).1 a (if past then -(n:ℤ) else (n:ℤ))) ∂ν N) atTop (𝓝 c) :=
  actualStoppedPhase_tendsto_of_amplitudeAt L M K slope rank hr (root hd) past ξ c hb p s hs hθ boxes hex

end
end LorentzMirror.Homogenization
