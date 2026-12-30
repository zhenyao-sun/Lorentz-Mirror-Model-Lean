import LorentzMirror.Foundation.Orbit
import LorentzMirror.Foundation.Path
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace LorentzMirror

/-- Complete elliptic integral of the first kind, with parameter (not modulus) z. -/
noncomputable def ellipticK (z : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - z * (Real.sin φ)^2))⁻¹

/-- Complete elliptic integral of the second kind with parameter z. -/
noncomputable def ellipticE (z : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - z * (Real.sin φ)^2)

noncomputable def closureConstant (d : ℕ) : ℝ :=
  let q := ((d : ℝ) - 1)^2
  ((2 * q - 1) * ellipticK q⁻¹ - 2 * q * ellipticE q⁻¹) /
    (2 * Real.pi * (2 * (d : ℝ) - 1))

noncomputable def closureProbability (hd : 0 < d) (p : ℝ) : ℝ :=
  (environmentLaw d p (escapeEvent hd)ᶜ).toReal

/-- The exact escape target, expressed as a proposition without presupposing its proof. -/
def EscapeStatement : Prop :=
  ∀ (d : ℕ) (hd : 3 ≤ d),
    let hd₀ : 0 < d := lt_of_lt_of_le (by decide) hd
    (∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1 ∧ ∀ p ∈ Ioo 0 p₀,
      0 < environmentLaw d p (escapeEvent hd₀) ∧
        ∀ᵐ ω ∂environmentLaw d p, (infiniteTrajectories ω).Infinite) ∧
    Tendsto (fun p : ℝ => closureProbability hd₀ p / p) (𝓝[>] 0)
      (𝓝 (closureConstant d))

/-- A standard vector Brownian law on continuous paths, specified by its increments. -/
structure IsStandardBrownianLaw (W : ProbabilityMeasure (Path d)) : Prop where
  startsAtZero : ∀ᵐ w ∂(W : Measure (Path d)), w 0 = 0
  independentIncrements : HasIndepIncrements (fun (t : ℝ≥0) (w : Path d) => w t)
    (W : Measure (Path d))
  incrementLaw : ∀ s t : ℝ≥0, s ≤ t →
    (W : Measure (Path d)).map (fun w => w t - w s) =
      multivariateGaussian 0 (((t : ℝ) - (s : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- The rescaled expected square of the endpoint under the escape-conditioned law. -/
noncomputable def scaledSecondMoment (p : ℝ) (hd : 0 < d) (n : ℕ) : ℝ :=
  p / ((d : ℝ) * n) * ∫ ω, ‖realSite (position ω hd n)‖ ^ 2 ∂escapeLaw p hd

noncomputable def diluteVariance (d : ℕ) : ℝ :=
  (2 * (d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - 1))

/-- The full fixed-density diffusion target, with its variance correction. -/
def DiffusionStatement : Prop :=
  ∀ (d : ℕ) (hd : 3 ≤ d),
    let hd₀ : 0 < d := lt_of_lt_of_le (by decide) hd
    ∃ (p₀ γ C : ℝ) (v : ℝ → ℝ) (W : ProbabilityMeasure (Path d)),
      0 < p₀ ∧ p₀ ≤ 1 ∧ 0 < γ ∧ 0 ≤ C ∧ IsStandardBrownianLaw W ∧
      ∀ p ∈ Ioo 0 p₀,
        ∃ hA : 0 < environmentLaw d p (escapeEvent hd₀),
          letI : IsProbabilityMeasure (escapeLaw p hd₀) :=
            escapeLaw_isProbability p hd₀ hA.ne'
          0 < v p ∧
          TendstoInDistribution (interpolatedPath p hd₀) atTop
            (fun w : Path d => Real.sqrt (v p) • w)
            (fun _ : ℕ => escapeLaw p hd₀) (W : Measure (Path d)) ∧
          Tendsto (scaledSecondMoment p hd₀) atTop (𝓝 (v p)) ∧
          |v p - diluteVariance d| ≤ C * p ^ γ

end LorentzMirror
