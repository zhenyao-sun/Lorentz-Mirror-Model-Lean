module

public import Lorentz.BackwardRankLaw
public import Lorentz.LocalCounts.GeometryInputs

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.ArmCollisionSums Lorentz.LocalCounts

/-- A uniform multiplicative backward cost is absorbed into one exponent
for all scales. At an equal pair of scales the comparison is exact. -/
theorem regularAt_all_of_backwardPackingBound (q : ℝ) (hq : 0 < q ∧ q < 1) (B : ℝ)
    (hback : BackwardPackingBound q hq B) :
    ∃ exponent : ℕ, 1 ≤ exponent ∧ ∀ v, RegularAt q hq exponent v := by
  let N := ⌈B⌉₊
  have hB : B ≤ (2 : ℝ)^N :=
    (Nat.le_ceil B).trans ((Nat.cast_le (α := ℝ)).2 (Nat.lt_two_pow_self (n := N)).le |>.trans_eq (by
      exact_mod_cast (show (2 : ℕ)^N = 2^N from rfl)))
  refine ⟨N+1,by omega,?_⟩
  intro v u huv
  by_cases he : u = v
  · subst u
    simp
  have hpos : 1 ≤ v-u := by omega
  have hN : N ≤ N*(v-u) := by simpa using Nat.mul_le_mul_left N hpos
  have hB₂ : B ≤ (2 : ℝ)^(N*(v-u)) :=
    hB.trans (pow_le_pow_right₀ (by norm_num) hN)
  calc
    κ q hq u ≤ B * (2 : ℝ)^(v-u) * κ q hq v := hback u v huv
    _ ≤ ((2 : ℝ)^(N*(v-u)) * (2 : ℝ)^(v-u)) * κ q hq v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB₂ (by positivity))
        (zero_le_one.trans (one_le_κ q hq v))
    _ = (2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) * (v-u : ℕ)) * κ q hq v := by
      rw [← pow_add,show N*(v-u)+(v-u) = (N+1)*(v-u) by ring]
      rw [← Nat.cast_mul,Real.rpow_natCast]

end Lorentz.Geometry
