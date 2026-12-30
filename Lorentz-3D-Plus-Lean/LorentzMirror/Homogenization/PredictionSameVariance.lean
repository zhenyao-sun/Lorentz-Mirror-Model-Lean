import LorentzMirror.Homogenization.PredictionStoppedGrid
import LorentzMirror.Homogenization.PredictionCoordinateTrace
import LorentzMirror.Homogenization.PredictionCoordinateCutMoment
import LorentzMirror.Moments.StoppedFourierPathLimit

open Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology NNReal

namespace LorentzMirror.Homogenization

open Moments
noncomputable section
variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The original escape mass is unchanged by the uniform initial-port
average. This is the same normalization in the flux and the path. -/
theorem stationaryEscapeMass_eq_fixed (p : ℝ) (hd : 0 < d) :
    (stationaryLaw d p).real (centeredEscape d) = (environmentLaw d p).real (escapeEvent hd) := by
  letI := uniformPort_isProbability hd
  unfold Measure.real stationaryLaw
  rw [Measure.prod_apply_symm (measurableSet_centeredEscape d)]
  congr 1
  have h (w : Port d) :
      (environmentLaw d p) ((fun ω => (ω,w)) ⁻¹' centeredEscape d) =
        environmentLaw d p (escapeEvent hd) :=
    LatticeSymmetry.nonreturning_mass_direction_independent p w (root hd).2
  simp_rw [h]
  simp

/-- The physical (28) plane-wave amplitude determines the same
variance in the fixed-direction Brownian path, endpoint trace,
and ordered original-law coordinate energy. -/
theorem physicalPath_and_orderedEnergy_of_allPortAmplitudes {B₀ b₀ : ℕ}
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hB : 0 < B₀) (hb₀ : 2 ≤ b₀) (hb : 1 < b) (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) (hd : 0 < d)
    (hesc : environmentLaw d p (escapeEvent hd) ≠ 0)
    (hM : UniformCutMomentEstimate d B₀ b₀ p)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (W : ProbabilityMeasure (Path d)) (hW : IsStandardBrownianLaw W)
    (D : ℝ) (hD : 0 ≤ D)
    (h28 : ∀ (ζ : Space d) s, 0 < s → ∀ (w : Port d) (past : Bool),
      let θ := (environmentLaw d p).real (escapeEvent hd)
      let q : State d := (0,w)
      let c := (((d:ℝ)*θ / ((d:ℝ)*θ + D*‖Real.sqrt (p/s) • ζ‖^2) : ℝ) : ℂ)
      Tendsto (fun N : ℕ => ∫ z, ‖reportedWalkMean (if past then q else reverseState q)
        (predictionMidpointPhase (Real.sqrt (p/(N:ℝ)) • ζ) q)
        (rootedGraphReport (B := B) L M K slope rank z) - c‖
        ∂predictionDoubleSourceLaw (b := b) p (physicalWindowRate s N) q rank) atTop (𝓝 0)) :
    let θ := (environmentLaw d p).real (escapeEvent hd)
    let v := effectiveVariance d p θ D
    letI := escapeLaw_isProbability p hd hesc
    PhysicalStoppedFourier p hd v ∧
    TendstoInDistribution (interpolatedPath p hd) atTop (fun w : Path d => Real.sqrt v • w)
        (fun _ => escapeLaw p hd) (W : Measure (Path d)) ∧
      Tendsto (scaledSecondMoment p hd) atTop (𝓝 v) ∧
      ∀ i : Fin d, HasOrderedEnergyLimit p B₀ b₀ i (2*p*D) := by
  intro θ v
  letI := escapeLaw_isProbability p hd hesc
  have hθ : 0 < θ := ENNReal.toReal_pos hesc (measure_ne_top _ _)
  have hb' : 1 < b₀ := by omega
  have hv : 0 ≤ v := by unfold v effectiveVariance; positivity
  have hstat := stationaryEscape_probability_pos p hd hesc
  have htight := tight_centeredInterpolatedPath_of_uniformCutMoment hB hb' p hp hp₁ hd hstat hM
  have hstop : PhysicalStoppedFourier p hd v := by
    apply physicalStoppedFourier_of_allPortAmplitudes (B := B) (b := b) L M K slope rank hr hb p hd hesc htight boxes hex v hv
    intro ζ s hs w past
    have H := h28 ζ s hs w past
    dsimp only at H
    rw [physicalAmplitude_eq_clockAmplitude hd p θ D s hp.le hθ hD hs ζ] at H
    exact H
  have hpath := fixedEscapePath_tendsto_brownian_of_stoppedFourier p hd v hv hesc hstop
    (tight_interpolatedPath_of_uniformCutMoment hB hb' p hp hp₁ hd hstat hesc hM) W hW
  refine ⟨hstop,hpath,scaledSecondMoment_tendsto_brownian_of_uniformCutMoment hB hb' p hp hp₁ hd hesc hM W hW hv hpath,
    fun i => ?_⟩
  obtain ⟨C,hC,hcoord⟩ := infiniteCoordinateMoment_of_uniformCutMoment hB hb' p hM i
  have he := predictionOrderedEnergy_of_endpoint p θ v hp hp₁ B₀ b₀ hB hb₀ i C hC
    (fun u => escapedTerminalCoordinateMoment_tendsto_of_path hB hb' p hp hp₁ hd hesc hM W hW hv hpath i u) hcoord
  have hdθ : (d:ℝ)*θ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') hθ.ne'
  have hv' : (d:ℝ)*θ*v = 2*p*D := by unfold v effectiveVariance; field_simp
  rwa [hv'] at he

end
end LorentzMirror.Homogenization
