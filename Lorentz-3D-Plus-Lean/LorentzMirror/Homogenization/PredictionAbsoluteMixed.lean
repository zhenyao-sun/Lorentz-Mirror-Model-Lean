import LorentzMirror.Homogenization.AbsolutePhysicalHistory
import LorentzMirror.Homogenization.PredictionPhysicalMixed

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology ENNReal

namespace LorentzMirror.Homogenization

open Moments Retention
noncomputable section
variable {d b B : ℕ} [NeZero b] [NeZero B]


/-- Finite tests on the actual microscopic history, including all directed
states, are represented on the enlarged report field up to the physical gate
null set. The mixed conclusion uses the original unmasked past. -/
theorem physicalMixedHistory_tendsto_of_absolutePastAt
    (L M K slope : ℝ) (rank : State d → ℕ) (p : ℝ) (source : State d)
    (hesc : environmentLaw d p {ω | Nonreturning ω source} ≠ 0)
    (s : ℝ) (hs : 0 < s) (a : ℝ) (ha : 0 ≤ a) (ξ : ℕ → Space d) (c : ℂ)
    (J : (N : ℕ) → (Fin (⌊a*(N:ℝ)⌋₊+1) → State d) → ℂ)
    (hJ₁ : ∀ N x, ‖J N x‖ ≤ 1) :
    let ν N := ProbabilityTheory.cond (rootedSignedLaw b d p (physicalWindowRate s N))
      (predictionEscapingGate source rank)
    let H := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank
    let P := H ⊔ rootedPathSigma (B := B) L M K slope source
    let F N := rootedAssignedPayoff (b := b) (predictionMidpointPhase (ξ N) source) (reverseState source)
    let read := physicalClockReadoutAt source ∘ predictionGeometry (b := b)
    let J₀ N ω := J N (physicalPastPrefix source ⌊a*(N:ℝ)⌋₊ ω)
    Tendsto (fun N => ∫ z, ‖(ν N)[F N | P] z-c‖ ∂ν N) atTop (𝓝 0) →
    Tendsto (fun N => ∫ z, J₀ N (read z).1 *
      (predictionMidpointPhase (ξ N) source (stateAtInt (read z).1 source ((read z).2.2 : ℤ)) - c)
      ∂ν N) atTop (𝓝 0) := by
  intro ν H P F read J₀ hpred
  have hm (N : ℕ) : Measurable (J₀ N) := by
    apply (measurable_of_countable (J N)).comp
    exact measurable_pi_iff.mpr fun j => measurable_stateAtInt source (-(j.val:ℤ))
  apply physicalMixedHistory_tendsto_of_centeredPredictionAt_of_ae (B := B) (b := b)
    L M K slope rank p source hesc s hs a ha ξ c J₀ hm (fun N ω => hJ₁ N _) _ hpred
  intro N
  let n := ⌊a*(N:ℝ)⌋₊
  refine ⟨reportedMaskedPastTest (B := B) L M K slope rank source n (J N),
    measurable_reportedMaskedPastTest (B := B) (b := b) L M K slope rank source n (J N), ?_,
    norm_reportedMaskedPastTest_le (B := B) L M K slope rank source n (J N) (hJ₁ N)⟩
  filter_upwards [predictionEscapingGate_ae_cut_and_clocksAt_pos (b := b) p source
    (physicalWindowRate s N) (physicalWindowRate_pos s N) (physicalWindowRate_lt_one s N)
    rank hesc] with z hz
  rcases hz with ⟨hc,hpast,_⟩
  rw [reportedMaskedPastTest_eq_physical (B := B) L M K slope rank source n (J N) z hc hpast]
  change (Ici n).indicator (fun _ => J₀ N (read z).1) (read z).2.1 =
    (Ici n).indicator (fun _ => (1:ℂ)) (read z).2.1 * J₀ N (read z).1
  by_cases h : (read z).2.1 ∈ Ici n
  · simp [indicator_of_mem h]
  · simp [indicator_of_notMem h]

theorem physicalMixedHistory_tendsto_of_absolutePast
    (L M K slope : ℝ) (rank : State d → ℕ) (p : ℝ) (hd : 0 < d)
    (hesc : environmentLaw d p (escapeEvent hd) ≠ 0)
    (s : ℝ) (hs : 0 < s) (a : ℝ) (ha : 0 ≤ a) (ξ : ℕ → Space d) (c : ℂ)
    (J : (N : ℕ) → (Fin (⌊a*(N:ℝ)⌋₊+1) → State d) → ℂ)
    (hJ₁ : ∀ N x, ‖J N x‖ ≤ 1) :
    let source := root hd
    let ν N := ProbabilityTheory.cond (rootedSignedLaw b d p (physicalWindowRate s N))
      (predictionEscapingGate source rank)
    let H := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank
    let P := H ⊔ rootedPathSigma (B := B) L M K slope source
    let F N := rootedAssignedPayoff (b := b) (predictionMidpointPhase (ξ N) source) (reverseState source)
    let read := physicalClockReadout hd ∘ predictionGeometry (b := b)
    let J₀ N ω := J N (physicalPastPrefix source ⌊a*(N:ℝ)⌋₊ ω)
    Tendsto (fun N => ∫ z, ‖(ν N)[F N | P] z-c‖ ∂ν N) atTop (𝓝 0) →
    Tendsto (fun N => ∫ z, J₀ N (read z).1 *
      (predictionMidpointPhase (ξ N) source (stateAtInt (read z).1 source ((read z).2.2 : ℤ)) - c)
      ∂ν N) atTop (𝓝 0) :=
  physicalMixedHistory_tendsto_of_absolutePastAt L M K slope rank p (root hd) hesc s hs a ha ξ c J hJ₁

end
end LorentzMirror.Homogenization
