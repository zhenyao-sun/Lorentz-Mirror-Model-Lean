import LorentzMirror.Statements
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators

namespace LorentzMirror.Affine

/-- The coordinate of a signed unit port. -/
def portCoordinate {d : ℕ} (i : Fin d) (v : Port d) : ℝ := (v.displacement i : ℝ)

theorem sum_portCoordinate {d : ℕ} (i : Fin d) : ∑ v, portCoordinate i v = 0 := by
  unfold portCoordinate
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro j _
  rw [Fintype.sum_bool]
  by_cases h : i = j <;> simp [Port.displacement, h]

theorem sum_portCoordinate_sq {d : ℕ} (i : Fin d) : ∑ v, (portCoordinate i v)^2 = 2 := by
  classical
  unfold portCoordinate
  rw [Fintype.sum_prod_type]
  trans ∑ j : Fin d, if i = j then (2 : ℝ) else 0
  · apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_bool]
    by_cases h : i = j <;> norm_num [Port.displacement, h]
  · simp

theorem sum_forwardPortCoordinate {d : ℕ} (i : Fin d) (v : Port d) :
    (∑ next ∈ Finset.univ.erase v.opposite, portCoordinate i next) = portCoordinate i v := by
  have h := Finset.sum_erase_add (f := portCoordinate i) Finset.univ
    (Finset.mem_univ v.opposite)
  rw [sum_portCoordinate, show portCoordinate i v.opposite = -portCoordinate i v by
    simp [portCoordinate, Port.displacement_opposite]] at h
  linarith

/-- Uniform choice among the forward ports has conditional velocity
eigenvalue `1 / (2d - 1)` in every coordinate. -/
theorem mean_forwardPortCoordinate {d : ℕ} (i : Fin d) (v : Port d) :
    (∑ next ∈ Finset.univ.erase v.opposite, portCoordinate i next) /
      ((Finset.univ.erase v.opposite).card : ℝ) =
      (1 / (2 * (d : ℝ) - 1)) * portCoordinate i v := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  rw [sum_forwardPortCoordinate, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [Nat.cast_sub (by omega : 1 ≤ d * 2)]
  push_cast
  ring

/-- Exact finite geometric tail in the ideal energy calculation. -/
theorem ideal_affine_sum (d : ℕ) (hd : 3 ≤ d) (K : ℕ) (p : ℝ) :
    let rho : ℝ := 1 / (2 * (d : ℝ) - 1)
    (2 - p) + 2 * (∑ j ∈ Finset.range K, rho ^ (j + 1)) =
      (d : ℝ) * diluteVariance d - p - rho ^ K / ((d : ℝ) - 1) := by
  dsimp
  let D : ℝ := d
  let rho : ℝ := 1 / (2 * D - 1)
  have hd' : (3 : ℝ) ≤ D := by dsimp [D]; exact_mod_cast hd
  have hD : D ≠ 0 := by linarith
  have hD1 : D - 1 ≠ 0 := by linarith
  have hD2 : 2 * D - 1 ≠ 0 := by linarith
  have hsum : 2 * (∑ j ∈ Finset.range K, rho ^ (j + 1)) =
      (1 - rho ^ K) / (D - 1) := by
    induction K with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      dsimp only [rho]
      field_simp [hD1, hD2]
      ring
  change 2 - p + 2 * (∑ j ∈ Finset.range K, rho ^ (j + 1)) =
    D * ((2 * D - 1) / (D * (D - 1))) - p - rho ^ K / (D - 1)
  rw [hsum]
  field_simp [hD, hD1]
  ring

end LorentzMirror.Affine
