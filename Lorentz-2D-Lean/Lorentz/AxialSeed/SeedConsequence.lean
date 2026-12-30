module

public import Lorentz.AxialSeed.SteepSwitch
public import Lorentz.AxialSeed.SeedTemplate
public import Lorentz.AxialSeed.TubeEvents
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.AxialSeed

open Lorentz.Geometry Lorentz.Surgery MeasureTheory

/-- The actual steep axial seed, with the upper cap and inverse supplied
by the same physical terminal lists. Both tilted supply probabilities
refer to the original iid field. -/
theorem steep_axial_mean (q : ℝ) (hq : 0 < q ∧ q < 1) (w : ℕ)
    (m : ℝ) (hm : 3/5 ≤ m) (hm₁ : m ≤ 1) (J U : ℕ)
    {mesh ε : ℝ} (hmesh : 0 < mesh)
    (K errL errR : ℝ)
    (hK : (Fintype.card PackingExits.GridIndex : ℝ) * κ q hq w ≤ K)
    (hU : 2*K ≤ U)
    (hL : (iidLaw q hq).real (risingSupply (4*(2 : ℤ)^w) m J)ᶜ ≤ errL)
    (hR : (iidLaw q hq).real (fallingSupply (4*(2 : ℤ)^w) m J)ᶜ ≤ errR) :
    let s : ℤ := 4*(2 : ℤ)^w
    (J : ℝ)^2 * (1 - errL - errR - Real.exp (-K/192)) ≤
      4 * (finiteEnergy q).toReal * (U+2) *
        ∫ ω, ((seedCrossings (steepCut s) (0,0) mesh ε (scaledAxialTemplate s (11*s) mesh ε) ω).card : ℝ) ∂iidLaw q hq := by
  let s : ℤ := 4*(2 : ℤ)^w
  have hs : 2 ≤ s := by
    have hpow : (0 : ℤ) < 2^w := pow_pos (by decide) _
    dsimp [s]
    omega
  have hgood := steep_good_mass_of_supply q hq w m hm hm₁ J U K errL errR hK hU hL hR
  have hax := steep_mean_of_switch (s := s) (by omega) m q hq J U
    (fun {_ _ _} h₁ h₂ ↦ steep_oneSwitch hs hm hm₁ h₁ h₂)
  have hmean :
      (∫ ω, ((seedCrossings (steepCut s) (0,0) mesh ε (scaledAxialTemplate s (11*s) mesh ε) ω).card : ℝ)
        ∂iidLaw q hq) =
      ∫ ω, ((axialStarts (inside := steepCut s) s ω).card : ℝ) ∂iidLaw q hq := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω ↦ by
      exact congrArg (fun n : ℕ ↦ (n : ℝ)) (scaledAxialTemplate_card s (11*s) (ε := ε) hmesh ω)
  dsimp only
  rw [show (4*(2 : ℤ)^w) = s from rfl, hmean]
  exact (mul_le_mul_of_nonneg_left hgood (by positivity)).trans hax

/-- The shallow axial seed in the same rectangle-template interface. -/
theorem shallow_axial_template_mean {s : ℤ} {m : ℝ} (hs : 0 ≤ s)
    (hm : 0 ≤ m) (hm₁ : m ≤ 3/5) (q : ℝ) (hq : 0 < q ∧ q < 1) (J : ℕ)
    {mesh ε : ℝ} (hmesh : 0 < mesh) :
    (J : ℝ) * (iidLaw q hq).real (risingSupply s m J) ≤
      ∫ ω, ((seedCrossings (shallowCut s) (0,0) mesh ε (scaledAxialTemplate s (15*s) mesh ε) ω).card : ℝ) ∂iidLaw q hq := by
  refine (shallow_axial_mean hs hm hm₁ q hq J).trans ?_
  apply le_of_eq
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω ↦ by
    exact congrArg (fun n : ℕ ↦ (n : ℝ)) (scaledAxialTemplate_card s (15*s) (ε := ε) hmesh ω).symm

end Lorentz.AxialSeed
