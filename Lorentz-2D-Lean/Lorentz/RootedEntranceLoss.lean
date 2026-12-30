module

public import Lorentz.RootedEntranceAdapter
public import Lorentz.ExactTubeParameters

@[expose] public section

namespace Lorentz.Geometry

open Exposure MeasureTheory

/-- The rooted loss with backward packing discharged by the verified
common axial templates. The remaining mean is the one for the nine
seven-leg top-gap routes in the physical rooted cut. -/
theorem rootedLoss_eventually_of_shared_seven_leg_mean (q : ℝ) (hq : 0 < q ∧ q < 1)
    {c : ℝ} (hc : 0 < c)
    (hmean : ∀ᶠ i : ℕ in Filter.atTop, ∀ g : Fin 9, 2*(c*κ q hq (i+1)) ≤
      ∫ ω, ((entranceRoutePaths 0 (2^(i+1)-1) g ω).card : ℝ) ∂iidLaw q hq) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ i : ℕ in Filter.atTop,
      γ / κ q hq (i+1) * (rootedExitProb q hq (i+1) - 10 * Real.exp (-γ * κ q hq (i+1))) ≤
        rootedExitProb q hq i - rootedExitProb q hq (i+1) := by
  obtain ⟨B,hB,_⟩ := ExactTubeParameters.backwardPackingBound_and_regularAt q hq
  exact rootedLoss_eventually_of_entrance_route_mean q hq hc hB hmean

/-- The same rooted loss when the shared route estimate is available
only above a fixed packing threshold. -/
theorem rootedLoss_eventually_of_shared_seven_leg_mean_above (q : ℝ) (hq : 0 < q ∧ q < 1)
    {c K : ℝ} (hc : 0 < c)
    (hmean : ∀ᶠ i : ℕ in Filter.atTop, K ≤ κ q hq (i+1) →
      ∀ g : Fin 9, 2*(c*κ q hq (i+1)) ≤
        ∫ ω, ((entranceRoutePaths 0 (2^(i+1)-1) g ω).card : ℝ) ∂iidLaw q hq) :
    ∃ γ C : ℝ, 0 < γ ∧ ∀ᶠ i : ℕ in Filter.atTop,
      γ / κ q hq (i+1) * (rootedExitProb q hq (i+1) - C * Real.exp (-γ * κ q hq (i+1))) ≤
        rootedExitProb q hq i - rootedExitProb q hq (i+1) := by
  obtain ⟨B,hB,_⟩ := ExactTubeParameters.backwardPackingBound_and_regularAt q hq
  exact rootedLoss_eventually_of_clipped_route_mean_above q hq hc hB
    (hmean.mono fun _ h hk g => (h hk g).trans (mean_entranceRoutePaths_le_rootedClippedPaths _ q hq g))

end Lorentz.Geometry
