module

public import Lorentz.RootedEntranceLoss
public import Lorentz.EntranceRouteUniform

@[expose] public section

namespace Lorentz

open Filter MeasureTheory

/-- The fixed-bond annular loss at every sufficiently large scale,
with the physical seven-leg route mean and backward packing supplied
by the iid law. -/
theorem rootedLoss_eventually (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ i : ℕ in atTop,
      c / κ q hq (i + 1) *
        (rootedExitProb q hq (i + 1) - C * Real.exp (-c * κ q hq (i + 1))) ≤
        rootedExitProb q hq i - rootedExitProb q hq (i + 1) := by
  obtain ⟨ζ,K,hζ,_,hroutes⟩ := Exposure.exists_rooted_entranceRoutePaths_mean q hq
  have hmean : ∀ᶠ i : ℕ in atTop, K ≤ κ q hq (i + 1) →
      ∀ g : Fin 9, 2 * (ζ / 2 * κ q hq (i + 1)) ≤
        ∫ ω, ((Exposure.entranceRoutePaths 0 (2^(i + 1)-1) g ω).card : ℝ) ∂iidLaw q hq :=
    Eventually.of_forall fun i hK g => by
      rw [show 2 * (ζ / 2 * κ q hq (i + 1)) = ζ * κ q hq (i + 1) by ring]
      exact hroutes (i + 1) (by omega) hK g
  obtain ⟨c,C,hc,hloss⟩ :=
    Geometry.rootedLoss_eventually_of_shared_seven_leg_mean_above q hq (half_pos hζ) hmean
  refine ⟨c,max 1 C,hc,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hloss] with i hi
  have hκ : 0 ≤ κ q hq (i + 1) := zero_le_one.trans (one_le_κ q hq (i + 1))
  exact (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)) _)
    (div_nonneg hc.le hκ)).trans hi

end Lorentz
