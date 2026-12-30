import LorentzMirror.Escape.Coefficient.BridgeLimit
import LorentzMirror.Escape.Coefficient.Elliptic
import Mathlib.Data.Nat.Choose.Vandermonde

open Filter Finset
open scoped BigOperators Topology

namespace LorentzMirror.Escape.Coefficient

noncomputable section

theorem signedComposition_vandermonde (n : ℕ) :
    (∑ a ∈ Finset.range (n + 1), (n + 2).choose (a + 1) * n.choose a) =
      Nat.centralBinom (n + 1) := by
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = n + 2 + n by omega,
    Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
    Nat.sub_zero, one_mul, add_zero]
  apply Finset.sum_congr rfl
  intro a ha
  have haa : a ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  rw [show n + 1 - (a + 1) = n - a by omega, Nat.choose_symm haa]

/-- Generating-function expression for the unweighted bridge count, divided
by the turn parameter. Here `n+2` is the total number of signed runs. -/
def countedMassRatio (t : ℝ) (n : ℕ) : ℝ :=
  (2 ^ (n + 2) * (1 - t) ^ n)⁻¹ *
    ∑ a ∈ Finset.range (n + 1), ((n + 2).choose (a + 1) : ℝ) *
      (t ^ (n + 1) * ∑' m : ℕ, (m.choose a : ℝ) * m.choose (n - a) * ((1 - t)^2)^m)

/-- Generating-function expression weighted by mean run length conditional on
the common sum of the positive and negative runs. -/
def countedLengthMass (t : ℝ) (n : ℕ) : ℝ :=
  (2 / ((n : ℝ) + 2)) * (2 ^ (n + 2) * (1 - t) ^ n)⁻¹ *
    ∑ a ∈ Finset.range (n + 1), ((n + 2).choose (a + 1) : ℝ) *
      (t ^ (n + 2) * ∑' m : ℕ, ((m : ℝ) + 1) *
        ((m.choose a : ℝ) * m.choose (n - a)) * ((1 - t)^2)^m)

private theorem factor_limit (n : ℕ) :
    Tendsto (fun t : ℝ => (2 ^ (n + 2) * (1 - t) ^ n)⁻¹)
      (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ (n + 2))⁻¹) := by
  have h : ContinuousAt (fun t : ℝ => (2 ^ (n + 2) * (1 - t) ^ n)⁻¹) 0 := by
    apply ContinuousAt.inv₀ (by fun_prop)
    norm_num
  simpa using h.tendsto.mono_left nhdsWithin_le_nhds

theorem countedMassRatio_limit (n : ℕ) :
    Tendsto (fun t => countedMassRatio t n) (𝓝[>] 0) (𝓝 (central (n + 1) / 2)) := by
  have ht (a : ℕ) (ha : a ∈ Finset.range (n + 1)) :
      Tendsto (fun t : ℝ => t ^ (n + 1) *
        ∑' m : ℕ, (m.choose a : ℝ) * m.choose (n - a) * ((1 - t)^2)^m)
        (𝓝[>] 0) (𝓝 ((n.choose a : ℝ) / 2 ^ (n + 1))) := by
    have h : a + (n - a) = n := by have := Finset.mem_range.mp ha; omega
    simpa only [h] using scaled_composition_geometric a (n - a)
  have hs := tendsto_finsetSum (Finset.range (n + 1))
    (fun a ha => (ht a ha).const_mul ((n + 2).choose (a + 1) : ℝ))
  have h := (factor_limit n).mul hs
  convert h using 2 <;> try rfl
  rw [show (∑ a ∈ range (n + 1), ((n + 2).choose (a + 1) : ℝ) *
      ((n.choose a : ℝ) / 2 ^ (n + 1))) =
        (Nat.centralBinom (n + 1) : ℝ) / 2 ^ (n + 1) by
      simp_rw [mul_div_assoc']
      rw [← Finset.sum_div]
      exact congrArg (fun x : ℝ => x / 2 ^ (n + 1)) (by exact_mod_cast signedComposition_vandermonde n)]
  unfold central
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (n + 1) = n + n + 2 by omega]
  simp only [pow_add, pow_succ]
  field_simp

theorem countedLengthMass_limit (n : ℕ) :
    Tendsto (fun t => countedLengthMass t n) (𝓝[>] 0)
      (𝓝 (((n : ℝ) + 1) / ((n : ℝ) + 2) * (central (n + 1) / 2))) := by
  have ht (a : ℕ) (ha : a ∈ Finset.range (n + 1)) :
      Tendsto (fun t : ℝ => t ^ (n + 2) *
        ∑' m : ℕ, ((m : ℝ) + 1) * ((m.choose a : ℝ) * m.choose (n - a)) * ((1 - t)^2)^m)
        (𝓝[>] 0) (𝓝 (((n : ℝ) + 1) * (n.choose a : ℝ) / 2 ^ (n + 2))) := by
    have h : a + (n - a) = n := by have := Finset.mem_range.mp ha; omega
    simpa only [h, Nat.cast_succ] using scaled_composition_weighted_geometric a (n - a)
  have hs := tendsto_finsetSum (Finset.range (n + 1))
    (fun a ha => (ht a ha).const_mul ((n + 2).choose (a + 1) : ℝ))
  have h := ((factor_limit n).const_mul (2 / ((n : ℝ) + 2))).mul hs
  convert h using 2 <;> try rfl
  rw [show (∑ a ∈ range (n + 1), ((n + 2).choose (a + 1) : ℝ) *
      (((n : ℝ) + 1) * (n.choose a : ℝ) / 2 ^ (n + 2))) =
        ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) / 2 ^ (n + 2) by
      simp_rw [mul_div_assoc', mul_left_comm _ ((n : ℝ) + 1)]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      exact congrArg (fun x : ℝ => ((n : ℝ) + 1) * x / 2 ^ (n + 2))
        (by exact_mod_cast signedComposition_vandermonde n)]
  unfold central
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
    show 2 * (n + 1) = n + n + 2 by omega, pow_add (2 : ℝ) (n + n) 2]
  simp only [pow_add, pow_succ]
  field_simp

end

end LorentzMirror.Escape.Coefficient
