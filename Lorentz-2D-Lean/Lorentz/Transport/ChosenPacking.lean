module

public import Lorentz.Transport.ChosenBand
public import Lorentz.ExactTubeParameters

@[expose] public section

namespace Lorentz.Transport

open Filter ScaleParameterBudget
open scoped Topology

variable (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)

local notation "M" => moderate q hq n
local notation "b" => selectedMeshIndex q hq n
local notation "i" => selectedIndex q hq n

private theorem backwardConstant_one_le {B : ℝ}
    (hB : ArmCollisionSums.BackwardPackingBound q hq B) : 1 ≤ B := by
  have h := hB 0 0 le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one] at h
  have hp : 0 < κ q hq 0 := zero_lt_one.trans_le (one_le_κ q hq 0)
  exact le_of_mul_le_mul_right (by simpa using h) hp

/-- The time-window-weighted reciprocal sum tends to zero for the
physical iid packing at the chosen scales. -/
theorem chosenBand_reciprocal_mul_log_tendsto
    (h : Tendsto (fun j => packing q hq n j / heightBudget (n j)) atTop atTop) :
    Tendsto (fun j => Real.log (M j) * ∑ v ∈ Finset.Icc (b j) (n j + 10), (κ q hq v)⁻¹)
      atTop (𝓝 0) := by
  obtain ⟨B, hB, _⟩ := ExactTubeParameters.backwardPackingBound_and_regularAt q hq
  exact reciprocal_mul_log_tendsto q hq n h (zero_le_one.trans (backwardConstant_one_le q hq hB)) hB

/-- Every scale in the chosen transport interval has packing growing at least
as a quarter power of the moderate packing. The same constant works above
the final square index, using the physical backward comparison. -/
theorem chosenBand_packing_lower_eventually
    (h : Tendsto (fun j => packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ v ∈ Finset.Icc (b j) (n j + 2),
      M j ^ (1/4 : ℝ) / C ≤ κ q hq v := by
  obtain ⟨B, hB, _⟩ := ExactTubeParameters.backwardPackingBound_and_regularAt q hq
  have hB₁ := backwardConstant_one_le q hq hB
  let C := max (1446 * 723) (4 * B)
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 1446 * 723).trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  have ht := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [ht.eventually_ge_atTop 1, lastIndex_eventually q hq n h] with j hj hi
  intro v hv
  have hm := zero_lt_one.trans_le hj
  have hv' := Finset.mem_Icc.mp hv
  have hquarter : M j ^ (1/4 : ℝ) ≤ M j := by
    simpa using Real.rpow_le_rpow_of_exponent_le hj (by norm_num : (1/4 : ℝ) ≤ 1)
  have hK : 0 ≤ κ q hq v := zero_le_one.trans (one_le_κ q hq v)
  apply (div_le_iff₀ hC).2
  by_cases hvlow : v ≤ i j
  · have hscale : (2 : ℝ)^(i j-v) ≤ M j ^ (3/4 : ℝ) :=
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_left hv'.1 _)).trans
        (BackwardMoments.moderate_offset_pow_le _ hj _)
    have hprod : M j ≤ C * κ q hq v * M j ^ (3/4 : ℝ) := calc
      _ ≤ 1446 * κ q hq (i j) := by
        have hlo : M j / 1446 ≤ κ q hq (i j) := hi.2.1.le
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 1446)).mp hlo
      _ ≤ 1446 * (723 * (2 : ℝ)^(i j - v) * κ q hq v) :=
        mul_le_mul_of_nonneg_left (ForwardPacking.kappa_le_forward q hq hvlow) (by norm_num)
      _ = (1446 * 723) * κ q hq v * (2 : ℝ)^(i j - v) := by ring
      _ ≤ C * κ q hq v * M j ^ (3/4 : ℝ) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hK) hscale (by positivity)
          (mul_nonneg hC.le hK)
    have he : M j ^ (1/4 : ℝ) * M j ^ (3/4 : ℝ) = M j := by
      rw [← Real.rpow_add hm, show (1/4 : ℝ) + 3/4 = 1 by norm_num, Real.rpow_one]
    rw [mul_comm]
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hm (3/4 : ℝ))
    rwa [he]
  · have hafter := hi.2.2.2.1
    by_cases hvfinal : v ≤ n j
    · refine hquarter.trans ((hafter v (lt_of_not_ge hvlow) hvfinal).le.trans ?_)
      exact le_mul_of_one_le_right hK
        ((by norm_num : (1 : ℝ) ≤ 1446 * 723).trans (le_max_left _ _))
    · have hupper : (2 : ℝ) ^ (v - n j) ≤ 4 := by
        exact (pow_le_pow_right₀ (by norm_num) (show v - n j ≤ 2 by omega)).trans_eq (by norm_num)
      have hmain : M j ≤ C * κ q hq v := calc
        _ ≤ κ q hq (n j) := (hafter (n j) hi.1 le_rfl).le
        _ ≤ B * (2 : ℝ) ^ (v - n j) * κ q hq v := hB (n j) v (by omega)
        _ ≤ (4 * B) * κ q hq v := by
          rw [mul_comm 4 B]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hupper
            (zero_le_one.trans hB₁)) hK
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hK
      exact hquarter.trans (hmain.trans_eq (mul_comm _ _))

end Lorentz.Transport
