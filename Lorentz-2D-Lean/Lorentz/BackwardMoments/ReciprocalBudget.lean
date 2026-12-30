module

public import Lorentz.ArmCollisionSums.Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.BackwardMoments

open Lorentz.ArmCollisionSums Lorentz.Geometry

/-- The reciprocal budget in the last-moderate-scale argument. The three
terms come from scales through the last moderate index, those through the
final scale, and the ten subsequent scales. -/
theorem reciprocal_budget (q : ℝ) (hq : 0 < q ∧ q < 1)
    {b i n : ℕ} (hbi : b ≤ i) (hin : i < n) {M A D : ℝ}
    (hM : 0 < M) (hA : 0 < A) (hD : 0 ≤ D) (hback : BackwardPackingBound q hq D)
    (hfirst : M / A ≤ κ q hq i) (hafter : ∀ j, i < j → j ≤ n → M ≤ κ q hq j) :
    (∑ j ∈ Finset.Icc b (n + 10), (κ q hq j)⁻¹) ≤
      (1446 * A / M) * (2 : ℝ) ^ (i - b) + ((n - i : ℕ) : ℝ) / M + (10240 * D) / M := by
  let K := κ q hq
  let lo := Finset.Icc b i
  let mid := Finset.Icc (i + 1) n
  let hi := Finset.Icc (n + 1) (n + 10)
  have hK (j : ℕ) : 0 < K j := zero_lt_one.trans_le (one_le_κ q hq j)
  have hlo : (∑ j ∈ lo, (K j)⁻¹) ≤ (1446 * A / M) * (2 : ℝ) ^ (i - b) := calc
    _ ≤ (723 / K i) * 2 ^ (i - b + 1) :=
      collision_reciprocal_sum_below K 723 b i hbi hK (by norm_num)
        (fun j hj => Lorentz.ForwardPacking.kappa_le_forward q hq (Finset.mem_Icc.mp hj).2)
    _ ≤ (723 * (A / M)) * 2 ^ (i - b + 1) := by
      have h := inv_anti₀ (div_pos hM hA) hfirst
      rw [inv_div] at h
      have hh : 723 / K i ≤ 723 * (A / M) := by
        rw [div_eq_mul_inv 723]
        exact mul_le_mul_of_nonneg_left h (by norm_num)
      exact mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by rw [pow_succ]; ring
  have hmid : (∑ j ∈ mid, (K j)⁻¹) ≤ ((n - i : ℕ) : ℝ) / M := calc
    _ ≤ ∑ _j ∈ mid, M⁻¹ := Finset.sum_le_sum fun j hj =>
      let hw := Finset.mem_Icc.mp hj
      inv_anti₀ hM (hafter j (by omega) hw.2)
    _ = _ := by
      have hc : mid.card = n - i := by dsimp [mid]; rw [Nat.card_Icc]; omega
      rw [Finset.sum_const, hc, nsmul_eq_mul, div_eq_mul_inv]
  have hhi : (∑ j ∈ hi, (K j)⁻¹) ≤ (10240 * D) / M := calc
    _ ≤ ∑ _j ∈ hi, (1024 * D) / M := by
      apply Finset.sum_le_sum
      intro j hj
      have hw := Finset.mem_Icc.mp hj
      have hh : M ≤ (1024 * D) * K j := calc
        _ ≤ K n := hafter n hin le_rfl
        _ ≤ D * (2 : ℝ) ^ (j - n) * K j := hback n j (by omega)
        _ ≤ _ := by
          have hpow : (2 : ℝ) ^ (j - n) ≤ 1024 :=
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : j - n ≤ 10)).trans
              (by norm_num)
          rw [mul_comm 1024 D]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hD) (hK j).le
      rw [← one_div, div_le_div_iff₀ (hK j) hM, one_mul]
      exact hh
    _ = _ := by
      have hc : hi.card = 10 := by dsimp [hi]; rw [Nat.card_Icc]; omega
      rw [Finset.sum_const, hc, nsmul_eq_mul]
      norm_num
      ring
  have hpart : Finset.Icc b (n + 10) = (lo ∪ mid) ∪ hi := by
    ext j
    simp only [lo, mid, hi, Finset.mem_Icc, Finset.mem_union]
    omega
  have hd₁ : Disjoint lo mid := Finset.disjoint_left.mpr (by
    intro j hj hk
    have hh := (Finset.mem_Icc.mp hj).2
    have hh' := (Finset.mem_Icc.mp hk).1
    omega)
  have hd₂ : Disjoint (lo ∪ mid) hi := Finset.disjoint_left.mpr (by
    intro j hj hk
    have hh := (Finset.mem_Icc.mp hk).1
    rcases Finset.mem_union.mp hj with hj | hj
    · have hh' := (Finset.mem_Icc.mp hj).2
      omega
    · have hh' := (Finset.mem_Icc.mp hj).2
      omega)
  change (∑ j ∈ Finset.Icc b (n + 10), (K j)⁻¹) ≤ _
  rw [hpart, Finset.sum_union hd₂, Finset.sum_union hd₁]
  exact add_le_add (add_le_add hlo hmid) hhi

/-- The floor in the chosen offset gives the required radius ratio. Natural
subtraction also permits the offset to be clipped at scale zero. -/
theorem moderate_offset_pow_le (M : ℝ) (hM : 1 ≤ M) (i : ℕ) :
    let b := i - ⌊(3/4 : ℝ) * (Real.log M / Real.log 2)⌋₊
    (2 : ℝ) ^ (i - b) ≤ M ^ (3/4 : ℝ) := by
  let x := (3/4 : ℝ) * (Real.log M / Real.log 2)
  let d := ⌊x⌋₊
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : 0 ≤ x := mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg hM) hlog.le)
  have hd : (d : ℝ) ≤ x := Nat.floor_le hx
  change (2 : ℝ)^(i - (i - d)) ≤ _
  calc
    _ ≤ (2 : ℝ)^d := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = (2 : ℝ)^(d : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ)^x := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd
    _ = _ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hM₀]
      congr 1
      dsimp [x]
      field_simp

/-- The finite reciprocal bound with the manuscript's logarithmic offset. -/
theorem reciprocal_budget_at_moderate_offset (q : ℝ) (hq : 0 < q ∧ q < 1)
    {i n : ℕ} (hin : i < n) {M A D : ℝ}
    (hM : 1 ≤ M) (hA : 0 < A) (hD : 0 ≤ D) (hback : BackwardPackingBound q hq D)
    (hfirst : M / A ≤ κ q hq i) (hafter : ∀ j, i < j → j ≤ n → M ≤ κ q hq j) :
    let b := i - ⌊(3/4 : ℝ) * (Real.log M / Real.log 2)⌋₊
    (∑ j ∈ Finset.Icc b (n + 10), (κ q hq j)⁻¹) ≤
      1446 * A * M ^ (-(1/4 : ℝ)) + ((n - i : ℕ) : ℝ) / M + (10240 * D) / M := by
  let b := i - ⌊(3/4 : ℝ) * (Real.log M / Real.log 2)⌋₊
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hp := moderate_offset_pow_le M hM i
  change (2 : ℝ) ^ (i - b) ≤ M ^ (3/4 : ℝ) at hp
  change (∑ j ∈ Finset.Icc b (n + 10), (κ q hq j)⁻¹) ≤ _
  refine (reciprocal_budget q hq (Nat.sub_le _ _) hin hM₀ hA hD hback hfirst hafter).trans ?_
  have he : M ^ (-(1/4 : ℝ)) = M ^ (3/4 : ℝ) / M := by
    rw [show -(1/4 : ℝ) = 3/4 - 1 by norm_num, Real.rpow_sub hM₀, Real.rpow_one]
  rw [he]
  have hprod : (1446 * A / M) * (2 : ℝ) ^ (i - b) ≤ 1446 * A * (M ^ (3/4 : ℝ) / M) :=
    (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1446 * A / M)).trans_eq (by ring)
  exact add_le_add (add_le_add hprod le_rfl) le_rfl

end Lorentz.BackwardMoments
