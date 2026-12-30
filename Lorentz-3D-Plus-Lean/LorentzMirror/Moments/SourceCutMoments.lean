import LorentzMirror.Escape.Retention.FullBoxMomentWitnessInterface
import LorentzMirror.Moments.FullBoxMomentAtSourceScale
import LorentzMirror.Moments.PhysicalEndpointTrace

namespace LorentzMirror.Moments

open Filter MeasureTheory LorentzMirror.Retention.ClippedProbeScale
open scoped Topology ENNReal unitInterval BigOperators

/-- The uniform physical terminal moment holds for one fixed odd branching
factor in each dimension, at every sufficiently small positive density. -/
theorem exists_odd_uniformCutMoment_eventually (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 1 < b ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, UniformCutMomentEstimate (n+3) (box p) b p := by
  obtain ⟨b, hodd, hb, hgap, c, hc, hw⟩ := exists_odd_momentFullBoxWitnessBound n
  refine ⟨b, hodd, ?_, ?_⟩
  · have hsize : 2 ≤ 3^(n+3)+2 := Nat.le_add_left 2 _
    have h := Nat.mul_le_mul_left 16 hsize
    omega
  exact uniformCutMoment_eventually_of_source_witness_caps n b hb hgap
    2 (trailEncounterConstant (n+3)) c (by norm_num)
    (by unfold trailEncounterConstant trailBranchFactor; positivity) hc hw

/-- The physical stationary and fixed-direction moment bounds at the source
scale, with positivity supplied by the escape theorem. -/
theorem stationaryAndFixedDirection_eventually_of_escape (n : ℕ)
    (hescape : ∀ᶠ p : ℝ in 𝓝[>] 0,
      environmentLaw (n+3) p (escapeEvent (by omega : 0 < n+3)) ≠ 0) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      (∃ C : ℝ, 0 < C ∧ ∀ rate : I, 0 < (rate : ℝ) → (rate : ℝ) ≤ p → ∀ N : ℕ,
        (rate : ℝ)^2 * (∑ j ∈ Finset.range N,
          (1-(rate : ℝ))^j * midpointMoment (d := n+3) p (41/20) (j+1)) ≤
            C * (rate : ℝ)^(-(1/40) : ℝ)) ∧
      (let hd : 0 < n+3 := by omega
        IsTightMeasureSet { μ : Measure (Path (n+3)) | ∃ j : ℕ, 0 < j ∧
          μ = (escapeLaw p hd).map (interpolatedPath p hd j) }) ∧
      (let hd : 0 < n+3 := by omega
        ∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ,
          (∫ ω, ‖interpolatedPath p hd j ω 1‖^(41/20 : ℝ) ∂escapeLaw p hd) ≤ K) := by
  obtain ⟨b, _, hb, hmoment⟩ := exists_odd_uniformCutMoment_eventually n
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num), hescape, hmoment] with p hp hA hM
  have hd : 0 < n+3 := by omega
  have hB : 0 < box p := by
    obtain ⟨k, hk⟩ := odd_box p
    omega
  have hθ := stationaryEscape_probability_pos p hd hA
  exact ⟨stationaryCutMoment_of_uniformCutMoment hB hb p hd hθ hM,
    tight_interpolatedPath_of_uniformCutMoment hB hb p hp.1 hp.2.le hd hθ hA hM,
    fixedEndpointMoment_41_20_of_uniformCutMoment hB hb p hp.1 hp.2.le hd hθ hA hM⟩

end LorentzMirror.Moments
