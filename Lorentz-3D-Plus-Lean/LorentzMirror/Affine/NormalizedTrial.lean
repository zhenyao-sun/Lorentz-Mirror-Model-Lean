import LorentzMirror.Affine.EnergyComparison
import LorentzMirror.Affine.ProjectedResidual
import LorentzMirror.Affine.CouplingBounds

open scoped Classical BigOperators

namespace LorentzMirror.Affine

open Moments DirectedNetwork

variable {Ω : Type*} [Fintype Ω]

/-- Compare joint weighted moments using the actual grounded dual energy
of each sample's residual. Both graph and potential may depend on the
sample. The same (pV) divides both energies. -/
theorem normalized_trial_comparison
    {Interior Terminal Arrow : Ω → Type*}
    [∀ o, Fintype (Interior o)] [∀ o, Fintype (Arrow o)]
    (net : ∀ o, DirectedNetwork (Interior o) (Terminal o) (Arrow o))
    (μ : Ω → ℝ) (hμ : ∀ o, 0 ≤ μ o) (p : ℝ) (volume : ℕ) (hp : 0 < p)
    (a : ∀ o, Arrow o → ℝ) (chi : ∀ o, Interior o → ℝ) (depth : ℕ)
    (hb : ∀ o, (net o).Balanced) (hg : ∀ o, (net o).ReachesGround)
    (hc : ∀ o, (net o).dirichlet (chi o) = (net o).outFlux (a o)) :
    |√((∑ o, μ o * affineEnergy (net o) (a o) (chi o)) / (p * volume)) -
      √((∑ o, μ o * affineEnergy (net o) (a o) (trial (net o) (a o) depth)) / (p * volume))| ≤
      2 * √((∑ o, μ o * dualEnergy (net o) (hg o) (remaining (net o) (a o) depth)) /
        (p * volume)) := by
  let w (o : Ω) := μ o / (p * volume)
  let r (o : Ω) := remaining (net o) (a o) depth
  let R (o : Ω) := √(dualEnergy (net o) (hg o) (r o))
  have hw (o : Ω) : 0 ≤ w o := div_nonneg (hμ o) (by positivity)
  have hnorm (o : Ω) : (R o)^2 = dualEnergy (net o) (hg o) (r o) :=
    Real.sq_sqrt ((net o).energy_nonneg _)
  have hsum (f : Ω → ℝ) : (∑ o, w o * f o) = (∑ o, μ o * f o) / (p * volume) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun o _ => div_mul_eq_mul_div _ _ _
  have hf := weighted_trial_comparison net w hw a chi depth hb hg hc R
    (fun _ => Real.sqrt_nonneg _) (fun o t => pair_le_dualEnergy (net o) (hg o) (r o) t)
  simpa only [hnorm,hsum,r] using hf

/-- Weighted face variance from a fourth moment of routing weights, a
fourth moment of the centered flux, and its second moment. All averages
are joint, allowing the routing weight and the flux to be dependent. -/
theorem weighted_face_variance_le
    (μ W U : Ω → ℝ) (hμ : ∀ o, 0 ≤ μ o) :
    (∑ o, μ o * W o * (U o)^2) ≤
      √(√(∑ o, μ o * (W o)^4) * √(∑ o, μ o * (U o)^4)) *
        √(∑ o, μ o * (U o)^2) := by
  have cauchy (a b : Ω → ℝ) :
      (∑ o, μ o * a o * b o) ≤ √(∑ o, μ o * (a o)^2) * √(∑ o, μ o * (b o)^2) := by
    let f (o : Ω) := √(μ o) * a o
    let g (o : Ω) := √(μ o) * b o
    have hf (o : Ω) : (f o)^2 = μ o * (a o)^2 := by
      simp [f, mul_pow, Real.sq_sqrt (hμ o)]
    have hg (o : Ω) : (g o)^2 = μ o * (b o)^2 := by
      simp [g, mul_pow, Real.sq_sqrt (hμ o)]
    have hfg (o : Ω) : f o * g o = μ o * a o * b o := by
      calc
        _ = (√(μ o))^2 * a o * b o := by dsimp [f,g]; ring
        _ = _ := by rw [Real.sq_sqrt (hμ o)]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    simp only [hf,hg,hfg] at h
    have hh := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg (fun o _ =>
      mul_nonneg (hμ o) (sq_nonneg _)))] at hh
    exact (le_abs_self _).trans hh
  have him : (∑ o, μ o * (W o * U o)^2) ≤
      √(∑ o, μ o * W o^4) * √(∑ o, μ o * U o^4) := by
    have h := cauchy (fun o => W o^2) (fun o => U o^2)
    simpa only [mul_pow, ← mul_assoc, ← pow_mul, show 2 * 2 = (4 : ℕ) by decide] using h
  have h₁ := cauchy (fun o => W o * U o) U
  have he : (∑ o, μ o * (W o * U o) * U o) = ∑ o, μ o * W o * (U o)^2 :=
    Finset.sum_congr rfl (fun o _ => by ring)
  rw [he] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt him) (Real.sqrt_nonneg _))

end LorentzMirror.Affine
