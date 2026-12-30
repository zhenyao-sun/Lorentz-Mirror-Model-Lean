module

public import Lorentz.ForwardPacking
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Lorentz.Geometry

/-- The backward comparison used for the bounded number of scales above the
packing scale. The geometry argument supplies this input with a uniform constant. -/
def BackwardPackingBound (q : ℝ) (hq : 0 < q ∧ q < 1) (B : ℝ) : Prop :=
  ∀ u v : ℕ, u ≤ v → κ q hq u ≤ B * (2 : ℝ) ^ (v - u) * κ q hq v

private theorem reciprocal_le_of_comparison {x y A : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x ≤ A * y) : y⁻¹ ≤ A / x := by
  rw [← one_div, div_le_div_iff₀ hy hx, one_mul]
  exact h

/-- The pair charge on the manuscript's range of segment scales. The ratio
(2^a/2^l) retains its decay even when the separation index exceeds (a). -/
theorem collision_reciprocal_sum (q : ℝ) (hq : 0 < q ∧ q < 1) {B : ℝ}
    (hB : 0 ≤ B) (hback : BackwardPackingBound q hq B) {l a : ℕ}
    (hla : l ≤ a + 5) :
    (∑ k ∈ Finset.Icc (l - 1) (a + 5), (κ q hq k)⁻¹) ≤
      (2892 + 5120 * B) * ((2 : ℝ) ^ a / 2 ^ l) / κ q hq a := by
  let K := κ q hq
  let I := Finset.Icc (l - 1) (a + 5)
  have hpos (k : ℕ) : 0 < K k := zero_lt_one.trans_le (one_le_κ q hq k)
  have hKa := hpos a
  have hlo :
      (∑ k ∈ I.filter (· ≤ a), (K k)⁻¹) ≤
        2892 * ((2 : ℝ) ^ a / 2 ^ l) / K a := by
    by_cases hl : l - 1 ≤ a
    · have hs : I.filter (· ≤ a) = Finset.Icc (l - 1) a := by
        ext k
        simp only [I, Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hs]
      refine (collision_reciprocal_sum_below K 723 (l - 1) a hl hpos (by norm_num)
        (fun k hk => ForwardPacking.kappa_le_forward q hq (Finset.mem_Icc.mp hk).2)).trans ?_
      have he : (2 : ℝ) ^ (a - (l - 1) + 1) * 2 ^ (l - 1) = 2 ^ (a + 1) := by
        rw [← pow_add, show a - (l - 1) + 1 + (l - 1) = a + 1 by omega]
      have hpow : (2 : ℝ) ^ l ≤ 2 * 2 ^ (l - 1) := by
        cases l with
        | zero => norm_num
        | succ l => simp [pow_succ']
      have hmul := mul_le_mul_of_nonneg_left hpow
        (by positivity : 0 ≤ (2 : ℝ) ^ (a - (l - 1) + 1))
      have hh : (2 : ℝ) ^ (a - (l - 1) + 1) ≤ 4 * (2 ^ a / 2 ^ l) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ l)]
        calc
          _ ≤ 2 * ((2 : ℝ) ^ (a - (l - 1) + 1) * 2 ^ (l - 1)) := by
            simpa only [mul_left_comm] using hmul
          _ = _ := by rw [he, pow_succ']; ring
      calc
        _ ≤ (723 / K a) * (4 * ((2 : ℝ) ^ a / 2 ^ l)) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by ring
    · have hs : I.filter (· ≤ a) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        simp only [I, Finset.mem_filter, Finset.mem_Icc] at hk
        omega
      rw [hs, Finset.sum_empty]
      positivity
  have hhi : (∑ k ∈ I.filter (fun k => ¬k ≤ a), (K k)⁻¹) ≤ 160 * B / K a := by
    have hsub : I.filter (fun k => ¬k ≤ a) ⊆ Finset.Icc (a + 1) (a + 5) := by
      intro k hk
      simp only [I, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      omega
    calc
      _ ≤ ∑ k ∈ Finset.Icc (a + 1) (a + 5), (K k)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => (inv_pos.mpr (hpos k)).le)
      _ ≤ ∑ _k ∈ Finset.Icc (a + 1) (a + 5), (32 * B) / K a := by
        apply Finset.sum_le_sum
        intro k hk
        have hh := Finset.mem_Icc.mp hk
        refine (reciprocal_le_of_comparison (hpos a) (hpos k) (hback a k (by omega))).trans ?_
        apply div_le_div_of_nonneg_right _ (hpos a).le
        rw [mul_comm 32 B]
        apply mul_le_mul_of_nonneg_left _ hB
        exact (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) (by omega : k - a ≤ 5)).trans
          (by norm_num)
      _ = _ := by
        have hc : (Finset.Icc (a + 1) (a + 5)).card = 5 := by rw [Nat.card_Icc]; omega
        rw [Finset.sum_const, hc, nsmul_eq_mul]
        norm_num
        ring
  have hratio : (1 : ℝ) ≤ 32 * (2 ^ a / 2 ^ l) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ l), one_mul]
    calc
      _ ≤ (2 : ℝ) ^ (a + 5) := pow_le_pow_right₀ (by norm_num) hla
      _ = _ := by rw [pow_add]; norm_num; ring
  have hh : 160 * B / K a ≤ 5120 * B * ((2 : ℝ) ^ a / 2 ^ l) / K a := by
    apply div_le_div_of_nonneg_right _ (hpos a).le
    calc
      _ = 160 * B * 1 := by ring
      _ ≤ 160 * B * (32 * ((2 : ℝ) ^ a / 2 ^ l)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by ring
  change (∑ k ∈ I, (K k)⁻¹) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not (s := I) (p := (· ≤ a)) (f := fun k => (K k)⁻¹)]
  calc
    _ ≤ 2892 * ((2 : ℝ) ^ a / 2 ^ l) / K a +
      5120 * B * ((2 : ℝ) ^ a / 2 ^ l) / K a := add_le_add hlo (hhi.trans hh)
    _ = _ := by ring

end Lorentz.ArmCollisionSums
