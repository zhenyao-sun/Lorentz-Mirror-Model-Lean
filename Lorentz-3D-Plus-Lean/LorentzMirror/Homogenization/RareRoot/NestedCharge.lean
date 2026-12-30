import LorentzMirror.Homogenization.RareRoot.LocalExclusionEnergy
import Mathlib.Algebra.Ring.GeomSum

open scoped BigOperators

namespace LorentzMirror.Homogenization

/-- Summing the nested-cube steps is uniform in the number of scales. -/
theorem nestedMean_norm_le (mean : ℕ → ℂ) (n : ℕ) (cost q : ℝ)
    (hc : 0 ≤ cost) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hstep : ∀ j < n, ‖mean (j+1) - mean j‖ ≤ cost * q^j) :
    ‖mean n - mean 0‖ ≤ cost / (1 - q) := by
  have htel (k : ℕ) (hk : k ≤ n) : ‖mean k - mean 0‖ ≤ cost * ∑ j ∈ Finset.range k, q^j := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, mul_add]
        have heq : mean (k+1) - mean 0 = (mean k - mean 0) + (mean (k+1) - mean k) := by ring
        rw [heq]
        exact (norm_add_le _ _).trans (add_le_add (ih (by omega)) (hstep k (by omega)))
  have hgeom : (∑ j ∈ Finset.range n, q^j) ≤ 1 / (1-q) := by
    have hpos := sub_pos.mpr hq₁
    apply (le_div_iff₀ hpos).2
    have h := geom_sum_mul_neg q n
    linarith [pow_nonneg hq n]
  exact (htel n le_rfl).trans (by simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hgeom hc)

/-- A high core value forces positive local squared charge whenever the
anchor-to-window difference obeys the nested comparison bound. -/
theorem charge_lower_of_high_core (core anchor mean : ℂ) (a C E : ℝ)
    (ha : 0 < a) (hC : 0 ≤ C) (hE : 0 ≤ E) (hcore : a < ‖core‖)
    (hmean : ‖mean‖ ≤ a/2)
    (hanchor : ‖anchor - mean‖ ≤ C * Real.sqrt E)
    (hlink : ‖core - anchor‖^2 ≤ E) :
    a^2 / (4 * (C+1)^2) ≤ E := by
  have hd : ‖core - anchor‖ ≤ Real.sqrt E := Real.le_sqrt_of_sq_le hlink
  have hadd : core = ((core - anchor) + (anchor - mean)) + mean := by ring
  have hub : ‖core‖ ≤ (C+1) * Real.sqrt E + a/2 := by
    conv_lhs => rw [hadd]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add hd hanchor)) hmean).trans (by ring_nf; rfl))
  have hx : a/2 ≤ (C+1) * Real.sqrt E := by linarith
  apply (div_le_iff₀ (by positivity : 0 < 4 * (C+1)^2)).2
  have hs := (sq_le_sq₀ (by positivity : 0 ≤ a/2)
    (by positivity : 0 ≤ (C+1) * Real.sqrt E)).2 hx
  rw [mul_pow, Real.sq_sqrt hE] at hs
  nlinarith

end LorentzMirror.Homogenization
