module

public import Lorentz.ExactTubeParameters
public import Lorentz.NominatedScaleConsequences

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Geometry LocalCounts ExactTubeParameters MeasureTheory

/-- The checked common axial result removes the backward-comparison
hypothesis and supplies the exact crossbar means uniformly on all
eligible exponent-one regular source indices. Forward packing pays the
fixed gap to the target scale used by the nomination route. -/
theorem exists_nominated_crossbar_input_at_regular_sources (q : ℝ) (hq : 0 < q ∧ q < 1)
    (gap : ℕ) :
    ∃ B η K₀ : ℝ, 0 ≤ B ∧ BackwardPackingBound q hq B ∧ 0 < η ∧ 0 < K₀ ∧
      (∃ exponent : ℕ, 1 ≤ exponent ∧ ∀ v, RegularAt q hq exponent v) ∧
      ∀ k w, w + 17 ≤ k → k - (w + 17) ≤ gap → RegularOne (κ q hq) (w + 17) →
        NominatedCrossbarInput q hq η K₀ k w := by
  obtain ⟨B,hBack,hReg⟩ := backwardPackingBound_and_regularAt q hq
  have hB : 0 ≤ B := by
    have h := hBack 0 0 le_rfl
    norm_num at h
    by_contra! hneg
    have hp : 0 < κ q hq 0 := zero_lt_one.trans_le (one_le_κ q hq 0)
    exact (not_lt_of_ge (le_of_lt hp))
      (h.trans_lt (mul_neg_of_neg_of_pos hneg hp))
  obtain ⟨out,K,ho,hK,h⟩ := exists_exact_common_axial_template_means q hq
  let D : ℝ := 723 * 2 ^ gap
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨B,out / D,D * K,hB,hBack,div_pos ho hD,mul_pos hD hK,hReg,?_⟩
  intro k w huk hGap hu hlarge
  let u := w + 17
  have hF : κ q hq k ≤ D * κ q hq u := by
    refine (ForwardPacking.kappa_le_forward q hq huk).trans ?_
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (one_le_κ q hq u))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hGap) (by norm_num)
  have hTh : K ≤ κ q hq u := le_of_mul_le_mul_left (hlarge.trans hF) hD
  have hMean := (h u 1 0 (by norm_num) hu hTh).1
  have he : crossbarMesh u = ((4 * 2 ^ w : ℕ) : ℤ) := by
    unfold u crossbarMesh
    rw [show w + 17 - 15 = w + 2 by omega, pow_add]
    push_cast
    ring
  rw [he] at hMean
  intro m
  refine (show out / D * κ q hq k ≤ out * κ q hq u from ?_).trans (hMean.trans_eq ?_)
  swap
  apply integral_congr_ae
  filter_upwards [] with ω
  exact congrArg (fun x : ℕ ↦ (x : ℝ))
    (lowerUCenterTemplate_card 0 0 m (mesh := 1) (ε := 0) (by norm_num) ω)
  rw [div_mul_eq_mul_div, div_le_iff₀ hD]
  rw [mul_assoc, mul_comm (κ q hq u) D]
  exact mul_le_mul_of_nonneg_left hF ho.le

end Lorentz.ArmCollisionSums
