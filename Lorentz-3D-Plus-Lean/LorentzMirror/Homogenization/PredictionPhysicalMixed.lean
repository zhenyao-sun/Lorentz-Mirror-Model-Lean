import LorentzMirror.Homogenization.PhysicalPredictionVariance
import LorentzMirror.Homogenization.PredictionMixedHistory
import LorentzMirror.Homogenization.RootedHierarchySigma

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology ENNReal

namespace LorentzMirror.Homogenization

open Moments Retention
noncomputable section
variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Actual physical mixed-history prediction after removing the past
mask. The two inputs are the centered prediction on the enlarged
field and measurability of the masked physical history in that field.
The payoff is the original future midpoint at its actual cut clock. -/
theorem physicalMixedHistory_tendsto_of_centeredPredictionAt_of_ae
    (L M K slope : ℝ) (rank : State d → ℕ) (p : ℝ) (source : State d)
    (hesc : environmentLaw d p {ω | Nonreturning ω source} ≠ 0)
    (s : ℝ) (hs : 0 < s) (a : ℝ) (ha : 0 ≤ a)
    (ξ : ℕ → Space d) (c : ℂ)
    (J : ℕ → Environment d → ℂ) (hJ : ∀ N, Measurable (J N)) (hJ₁ : ∀ N ω, ‖J N ω‖ ≤ 1) :
    let rate N := physicalWindowRate s N
    let ν N := ProbabilityTheory.cond (rootedSignedLaw b d p (rate N)) (predictionEscapingGate source rank)
    let H := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank
    let P := H ⊔ rootedPathSigma (B := B) L M K slope source
    let F N := rootedAssignedPayoff (b := b) (predictionMidpointPhase (ξ N) source) (reverseState source)
    let read := physicalClockReadoutAt source ∘ predictionGeometry (b := b)
    let test (N : ℕ) (z : RootedSignedSample b d) :=
      (Ici ⌊a*(N:ℝ)⌋₊).indicator (fun _ => (1 : ℂ)) (read z).2.1 * J N (read z).1
    (∀ N, ∃ T : RootedSignedSample b d → ℂ,
      Measurable[P] T ∧ T =ᵐ[ν N] test N ∧ ∀ z, ‖T z‖ ≤ 1) →
    Tendsto (fun N => ∫ z, ‖(ν N)[F N | P] z-c‖ ∂ν N) atTop (𝓝 0) →
    Tendsto (fun N => ∫ z, J N (read z).1 *
      (predictionMidpointPhase (ξ N) source (stateAtInt (read z).1 source ((read z).2.2 : ℤ)) - c)
      ∂ν N) atTop (𝓝 0) := by
  intro rate ν H P F read test htest hpred
  let Ω := RootedSignedSample b d
  letI : MeasurableSpace Ω := Prod.instMeasurableSpace
  let Φ (N : ℕ) (z : Environment d × ℕ) :=
    J N z.1 * (predictionMidpointPhase (ξ N) source (stateAtInt z.1 source (z.2 : ℤ)) - c)
  have hΦ (N : ℕ) : Measurable (Φ N) := by
    apply measurable_from_prod_countable_left
    intro j
    exact (hJ N).mul (((measurable_of_countable (predictionMidpointPhase (ξ N) source)).comp
      (measurable_stateAtInt source (j : ℤ))).sub measurable_const)
  have hbΦ (N : ℕ) (z : Environment d × ℕ) : ‖Φ N z‖ ≤ 1+‖c‖ := by
    unfold Φ
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hJ₁ N z.1)).trans
      (by simpa only [norm_predictionMidpointPhase] using
        (norm_sub_le (predictionMidpointPhase (ξ N) source (stateAtInt z.1 source (z.2 : ℤ))) c))
  have hH : H ≤ (Prod.instMeasurableSpace : MeasurableSpace Ω) :=
    sup_le (rootedDigitSigma_le (b := b) (d := d))
      (rootedGraphSigma_le (B := B) (b := b) L M K slope rank)
  have hP : P ≤ (Prod.instMeasurableSpace : MeasurableSpace Ω) :=
    sup_le hH (rootedPathSigma_le (B := B) (b := b) L M K slope source)
  have hmasked : Tendsto (fun N => ∫ z, test N z * (F N z-c) ∂ν N) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hpred
    intro N
    have : IsFiniteMeasure (ν N) := inferInstanceAs
      (IsFiniteMeasure (ProbabilityTheory.cond (rootedSignedLaw b d p (rate N)) _))
    have hF (z : Ω) : ‖F N z‖ ≤ 1 := rootedAssignedPayoff_norm_le _ zero_le_one (fun q => by simp) _ z
    obtain ⟨T,hT,he,hT₁⟩ := htest N
    rw [show (∫ z, test N z * (F N z-c) ∂ν N) = ∫ z, T z * (F N z-c) ∂ν N from
      integral_congr_ae (he.symm.mono fun z hz => congrArg (fun u => u * (F N z-c)) hz)]
    exact @mixedPrediction_le_conditional_L1 Ω Prod.instMeasurableSpace (ν N) _ P hP
      T (F N) hT hT₁
      (Integrable.of_bound (measurable_rootedAssignedPayoff _ _).aestronglyMeasurable
        1 (ae_of_all _ hF)) c
  have hm (N : ℕ) : (∫ z, test N z * (F N z-c) ∂ν N) =
      ∫ z, (Ici ⌊a*(N:ℝ)⌋₊).indicator (fun _ => (1 : ℂ)) (read z).2.1 *
        Φ N ((read z).1,(read z).2.2) ∂ν N := by
    apply integral_congr_ae
    have hp := predictionEscapingGate_ae_exitPhaseAt (b := b) p source (rate N)
      (physicalWindowRate_pos s N) (physicalWindowRate_lt_one s N) rank hesc (ξ N) false
    filter_upwards [hp] with z h
    change F N z = predictionMidpointPhase (ξ N) source
      (stateAtInt (read z).1 source ((read z).2.2 : ℤ)) at h
    change test N z * (F N z-c) = _
    rw [h]
    simp only [test,Φ,mul_assoc]
  exact predictionEscapingGate_pastMask_removeAt p source rank hesc s hs a ha Φ hΦ
    (1+‖c‖) hbΦ (hmasked.congr hm)

theorem physicalMixedHistory_tendsto_of_centeredPrediction_of_ae
    (L M K slope : ℝ) (rank : State d → ℕ) (p : ℝ) (hd : 0 < d)
    (hesc : environmentLaw d p (escapeEvent hd) ≠ 0)
    (s : ℝ) (hs : 0 < s) (a : ℝ) (ha : 0 ≤ a)
    (ξ : ℕ → Space d) (c : ℂ)
    (J : ℕ → Environment d → ℂ) (hJ : ∀ N, Measurable (J N)) (hJ₁ : ∀ N ω, ‖J N ω‖ ≤ 1) :
    let source := root hd
    let rate N := physicalWindowRate s N
    let ν N := ProbabilityTheory.cond (rootedSignedLaw b d p (rate N)) (predictionEscapingGate source rank)
    let H := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank
    let P := H ⊔ rootedPathSigma (B := B) L M K slope source
    let F N := rootedAssignedPayoff (b := b) (predictionMidpointPhase (ξ N) source) (reverseState source)
    let read := physicalClockReadout hd ∘ predictionGeometry (b := b)
    let test (N : ℕ) (z : RootedSignedSample b d) :=
      (Ici ⌊a*(N:ℝ)⌋₊).indicator (fun _ => (1 : ℂ)) (read z).2.1 * J N (read z).1
    (∀ N, ∃ T : RootedSignedSample b d → ℂ,
      Measurable[P] T ∧ T =ᵐ[ν N] test N ∧ ∀ z, ‖T z‖ ≤ 1) →
    Tendsto (fun N => ∫ z, ‖(ν N)[F N | P] z-c‖ ∂ν N) atTop (𝓝 0) →
    Tendsto (fun N => ∫ z, J N (read z).1 *
      (predictionMidpointPhase (ξ N) source (stateAtInt (read z).1 source ((read z).2.2 : ℤ)) - c)
      ∂ν N) atTop (𝓝 0) :=
  physicalMixedHistory_tendsto_of_centeredPredictionAt_of_ae L M K slope rank p (root hd) hesc
    s hs a ha ξ c J hJ hJ₁

theorem physicalMixedHistory_tendsto_of_centeredPrediction
    (L M K slope : ℝ) (rank : State d → ℕ) (p : ℝ) (hd : 0 < d)
    (hesc : environmentLaw d p (escapeEvent hd) ≠ 0)
    (s : ℝ) (hs : 0 < s) (a : ℝ) (ha : 0 ≤ a)
    (ξ : ℕ → Space d) (c : ℂ)
    (J : ℕ → Environment d → ℂ) (hJ : ∀ N, Measurable (J N)) (hJ₁ : ∀ N ω, ‖J N ω‖ ≤ 1) :
    let source := root hd
    let rate N := physicalWindowRate s N
    let ν N := ProbabilityTheory.cond (rootedSignedLaw b d p (rate N)) (predictionEscapingGate source rank)
    let H := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank
    let P := H ⊔ rootedPathSigma (B := B) L M K slope source
    let F N := rootedAssignedPayoff (b := b) (predictionMidpointPhase (ξ N) source) (reverseState source)
    let read := physicalClockReadout hd ∘ predictionGeometry (b := b)
    let test (N : ℕ) (z : RootedSignedSample b d) :=
      (Ici ⌊a*(N:ℝ)⌋₊).indicator (fun _ => (1 : ℂ)) (read z).2.1 * J N (read z).1
    (∀ N, Measurable[P] (test N)) →
    Tendsto (fun N => ∫ z, ‖(ν N)[F N | P] z-c‖ ∂ν N) atTop (𝓝 0) →
    Tendsto (fun N => ∫ z, J N (read z).1 *
      (predictionMidpointPhase (ξ N) source (stateAtInt (read z).1 source ((read z).2.2 : ℤ)) - c)
      ∂ν N) atTop (𝓝 0) := by
  intro source rate ν H P F read test htest hpred
  apply physicalMixedHistory_tendsto_of_centeredPrediction_of_ae (B := B) (b := b)
    L M K slope rank p hd hesc s hs a ha ξ c J hJ hJ₁ _ hpred
  have htest₁ (N : ℕ) (z : RootedSignedSample b d) : ‖test N z‖ ≤ 1 := by
    by_cases hz : (read z).2.1 ∈ Ici ⌊a*(N:ℝ)⌋₊
    · simpa [test,hz] using hJ₁ N (read z).1
    · simp [test,hz]
  exact fun N => ⟨test N,htest N,EventuallyEq.rfl,htest₁ N⟩

end
end LorentzMirror.Homogenization
