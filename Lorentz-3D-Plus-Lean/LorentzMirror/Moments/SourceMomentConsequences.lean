import LorentzMirror.Escape.Final
import LorentzMirror.Moments.SourceCutMoments
import LorentzMirror.Moments.BrownianTraceFromMoments

namespace LorentzMirror.Moments

open Filter MeasureTheory LorentzMirror.Retention.ClippedProbeScale
open scoped Topology ENNReal unitInterval BigOperators

/-- The exact fixed-root escape law has positive conditioning mass at all
sufficiently small positive densities. -/
theorem sourceEscape_positive_eventually (n : ℕ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < environmentLaw (n+3) p (escapeEvent (by omega : 0 < n+3)) := by
  obtain ⟨p₀, hp₀, _, hpos⟩ := (LorentzMirror.escape (n+3) (by omega)).1
  filter_upwards [Ioo_mem_nhdsGT hp₀] with p hp
  exact (hpos p hp).1

/-- The stationary two-cut estimate (16) at all sufficiently small
positive densities. -/
theorem stationaryCutMoment_eventually (n : ℕ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∃ C : ℝ, 0 < C ∧ ∀ rate : I, 0 < (rate : ℝ) → (rate : ℝ) ≤ p → ∀ N : ℕ,
        (rate : ℝ)^2 * (∑ j ∈ Finset.range N,
          (1-(rate : ℝ))^j * midpointMoment (d := n+3) p (41/20) (j+1)) ≤
            C * (rate : ℝ)^(-(1/40) : ℝ) :=
  (stationaryAndFixedDirection_eventually_of_escape n
    ((sourceEscape_positive_eventually n).mono fun _ hp => hp.ne')).mono fun _ h => h.1

/-- Tightness of the actual conditioned, fixed-direction interpolated paths. -/
theorem tight_interpolatedPath_eventually (n : ℕ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let hd : 0 < n+3 := by omega
      IsTightMeasureSet { μ : Measure (Path (n+3)) | ∃ j : ℕ, 0 < j ∧
        μ = (escapeLaw p hd).map (interpolatedPath p hd j) } :=
  (stationaryAndFixedDirection_eventually_of_escape n
    ((sourceEscape_positive_eventually n).mono fun _ hp => hp.ne')).mono fun _ h => h.2.1

/-- Uniform time-one endpoint moments under the actual fixed-direction
escape-conditioned law. -/
theorem fixedEndpointMoment_41_20_eventually (n : ℕ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let hd : 0 < n+3 := by omega
      ∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ,
        (∫ ω, ‖interpolatedPath p hd j ω 1‖^(41/20 : ℝ) ∂escapeLaw p hd) ≤ K :=
  (stationaryAndFixedDirection_eventually_of_escape n
    ((sourceEscape_positive_eventually n).mono fun _ hp => hp.ne')).mono fun _ h => h.2.2

/-- At the source scales, convergence to the diffusively scaled Brownian
path law gives the exact second-moment limit in the diffusion target. -/
theorem scaledSecondMoment_tendsto_brownian_eventually (n : ℕ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let hd : 0 < n+3 := by omega
      ∃ hA : 0 < environmentLaw (n+3) p (escapeEvent hd),
        letI : IsProbabilityMeasure (escapeLaw p hd) := escapeLaw_isProbability p hd hA.ne'
        ∀ (W : ProbabilityMeasure (Path (n+3))) (v : ℝ),
          IsStandardBrownianLaw W → 0 ≤ v →
          TendstoInDistribution (interpolatedPath p hd) atTop
            (fun w : Path (n+3) => Real.sqrt v • w)
            (fun _ : ℕ => escapeLaw p hd) (W : Measure (Path (n+3))) →
          Tendsto (scaledSecondMoment p hd) atTop (𝓝 v) := by
  obtain ⟨b, _, hb, hmoment⟩ := exists_odd_uniformCutMoment_eventually n
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    sourceEscape_positive_eventually n, hmoment] with p hp hA hM
  have hd : 0 < n+3 := by omega
  have hB : 0 < box p := by
    obtain ⟨k, hk⟩ := odd_box p
    omega
  refine ⟨hA, ?_⟩
  letI := escapeLaw_isProbability p hd hA.ne'
  intro W v hW hv hpath
  exact scaledSecondMoment_tendsto_brownian_of_uniformCutMoment
    hB hb p hp.1 hp.2.le hd hA.ne' hM W hW hv hpath

end LorentzMirror.Moments
