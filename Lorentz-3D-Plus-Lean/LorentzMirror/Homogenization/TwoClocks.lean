import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace LorentzMirror.Homogenization

/-- Mass of a positive geometric clock at time `n + 1`. -/
def clockMass (rate : ℝ) (n : ℕ) : ℝ :=
  rate * (1 - rate) ^ n

theorem clockMass_nonneg {rate : ℝ} (hr₀ : 0 ≤ rate) (hr₁ : rate ≤ 1) (n : ℕ) :
    0 ≤ clockMass rate n :=
  mul_nonneg hr₀ (pow_nonneg (sub_nonneg.mpr hr₁) _)

theorem clockMass_hasSum {rate : ℝ} (hr₀ : 0 < rate) (hr₁ : rate ≤ 1) :
    HasSum (clockMass rate) 1 := by
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hr₁) (sub_lt_self 1 hr₀)).mul_left rate
  change HasSum (fun n : ℕ => rate * (1 - rate) ^ n) 1
  convert h using 1
  rw [sub_sub_cancel, mul_inv_cancel₀ hr₀.ne']

/-- For independent positive geometric clocks the mass at total time
`n + 2` is a sum over its `n + 1` possible positive splits. -/
theorem two_clock_mass (rate : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), clockMass rate j * clockMass rate (n - j) =
      (n + 1 : ℝ) * rate ^ 2 * (1 - rate) ^ n := by
  have hterm : ∀ j ∈ Finset.range (n + 1),
      clockMass rate j * clockMass rate (n - j) = rate ^ 2 * (1 - rate) ^ n := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      _ = rate ^ 2 * (1 - rate) ^ (j + (n - j)) := by
        rw [clockMass, clockMass, pow_add]
        ring
      _ = _ := by rw [Nat.add_sub_of_le hjn]
  rw [Finset.sum_congr rfl hterm]
  simp [mul_assoc, Nat.cast_add]

/-- Recenter a fixed pair of clock times by stationarity before averaging over
the clocks. The input is the two-sided position cocycle after applying a
bounded phase payoff and taking expectation. -/
theorem two_clock_recenter {F : ℕ → ℝ} {pairPayoff : ℕ → ℕ → ℝ}
    (hstationary : ∀ j k, pairPayoff j k = F (j + k)) (rate : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
      clockMass rate j * clockMass rate (n - j) * pairPayoff (j + 1) (n - j + 1) =
      (n + 1 : ℝ) * rate ^ 2 * (1 - rate) ^ n * F (n + 2) := by
  rw [← two_clock_mass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hstationary]
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hidx : j + 1 + (n - j + 1) = n + 2 := by omega
  rw [hidx]

end LorentzMirror.Homogenization
