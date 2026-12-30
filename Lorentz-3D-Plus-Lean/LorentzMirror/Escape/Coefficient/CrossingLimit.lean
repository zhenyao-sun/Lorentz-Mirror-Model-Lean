import LorentzMirror.Escape.Coefficient.RunWeights
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set
open scoped Topology

namespace LorentzMirror.Escape.Coefficient

private theorem abs_log_one_sub_le (x : ℝ) (hx : |x| ≤ 1/2) :
    |Real.log (1 - x)| ≤ 2 * |x| := by
  have hx₀ : 0 < 1 - x := by linarith [le_abs_self x]
  rw [abs_le]
  constructor
  · have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hx₀)
    rw [Real.log_inv, inv_eq_one_div, div_sub_one hx₀.ne'] at hh
    have he : (1 - (1 - x)) / (1 - x) ≤ 2 * |x| := by
      rw [div_le_iff₀ hx₀]
      nlinarith [le_abs_self x, mul_nonneg (abs_nonneg x) (show 0 ≤ 1 - 2*x by linarith [le_abs_self x])]
    linarith
  · linarith [Real.log_le_sub_one_of_pos hx₀, neg_le_abs x, abs_nonneg x]

/-- The crossing correction tends to one even with a growing number of
crossings, as long as the number of crossings times the density vanishes. -/
theorem affine_crossing_pow_limit (a b : ℝ) (N : ℝ → ℕ)
    (hN : Tendsto (fun p => p * (N p : ℝ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun p => ((1 - b*p) / (1 - a*p)^2) ^ N p) (𝓝[>] 0) (𝓝 1) := by
  have hsmall (c : ℝ) : ∀ᶠ p : ℝ in 𝓝[>] 0, |c*p| < 1/2 := by
    have h : Tendsto (fun p : ℝ => |c*p|) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ => |c*p|) := by fun_prop
      simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact h.eventually (gt_mem_nhds (by norm_num))
  let g := fun p : ℝ => (N p : ℝ) * (Real.log (1 - b*p) - 2 * Real.log (1 - a*p))
  have hbound : ∀ᶠ p in 𝓝[>] (0 : ℝ), |g p| ≤ (2 * |b| + 4 * |a|) * (p * N p) := by
    filter_upwards [hsmall a, hsmall b, self_mem_nhdsWithin] with p ha hb hp
    have hp₀ : 0 ≤ p := (show p ∈ Ioi (0 : ℝ) from hp).le
    have h₁ := abs_log_one_sub_le _ ha.le
    have h₂ := abs_log_one_sub_le _ hb.le
    rw [abs_mul, abs_of_nonneg hp₀] at h₁ h₂
    unfold g
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (N p : ℝ) * (|Real.log (1 - b*p)| + 2 * |Real.log (1 - a*p)|) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)])
      _ ≤ (N p : ℝ) * (2*(|b| * p) + 2*(2*(|a| * p))) := by gcongr
      _ = _ := by ring
  have hgabs : Tendsto (fun p => |g p|) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbound
      (by simpa using hN.const_mul (2*|b|+4*|a|))
  have hg : Tendsto g (𝓝[>] 0) (𝓝 0) := (tendsto_zero_iff_abs_tendsto_zero g).mpr hgabs
  have he := Real.continuous_exp.continuousAt.tendsto.comp hg
  simp only [Real.exp_zero] at he
  apply he.congr'
  filter_upwards [hsmall a, hsmall b] with p ha hb
  have ha₀ : 0 < 1 - a*p := by linarith [le_abs_self (a*p)]
  have hb₀ : 0 < 1 - b*p := by linarith [le_abs_self (b*p)]
  have hz : 0 < (1 - b*p) / (1 - a*p)^2 := div_pos hb₀ (by positivity)
  change Real.exp (g p) = _
  rw [← Real.exp_log hz, ← Real.exp_nat_mul]
  congr 1
  unfold g
  rw [Real.log_div hb₀.ne' (pow_ne_zero _ ha₀.ne'), Real.log_pow]
  norm_num

/-- The logarithmic mark cap is compatible with the uniform correction bound. -/
theorem logarithmic_crossing_pow_limit (a b C : ℝ) (k : ℕ) (N : ℝ → ℕ)
    (hcap : ∀ᶠ p in 𝓝[>] (0 : ℝ), (N p : ℝ) ≤ C * |Real.log p|^k) :
    Tendsto (fun p => ((1 - b*p) / (1 - a*p)^2) ^ N p) (𝓝[>] 0) (𝓝 1) := by
  apply affine_crossing_pow_limit
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (k : ℝ)
    (by norm_num : (-1 : ℝ) < 0)).tendsto_div_nhds_zero
  simp only [Real.rpow_natCast, Real.rpow_neg_one, div_inv_eq_mul] at h
  apply squeeze_zero'
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact mul_nonneg (show 0 < p from hp).le (Nat.cast_nonneg _)
  · filter_upwards [self_mem_nhdsWithin, hcap] with p hp hc
    calc
      p * (N p : ℝ) ≤ p * (C * |Real.log p|^k) := mul_le_mul_of_nonneg_left hc (show 0 < p from hp).le
      _ = C * (|Real.log p|^k * p) := by ring
  · simpa using h.const_mul C

/-- The uniform correction with the exact physical crossing and straight
weights. In the short-circuit argument `k = 4` comes from two counts of
order log-squared, one on each of the transverse axes. -/
theorem physical_crossing_pow_limit (d : ℕ) (C : ℝ) (k : ℕ) (N : ℝ → ℕ)
    (hcap : ∀ᶠ p in 𝓝[>] (0 : ℝ), (N p : ℝ) ≤ C * |Real.log p|^k) :
    Tendsto (fun p => (crossingWeight d p / straightWeight d p ^ 2) ^ N p)
      (𝓝[>] 0) (𝓝 1) := by
  have h := logarithmic_crossing_pow_limit
    (1 - (2 * (d : ℝ) - 1)⁻¹)
    (1 - ((2 * (d : ℝ) - 1) * (2 * (d : ℝ) - 3))⁻¹) C k N hcap
  apply h.congr
  intro x
  rw [show crossingWeight d x = 1 - (1 - ((2 * (d : ℝ) - 1) * (2 * (d : ℝ) - 3))⁻¹)*x
      by unfold crossingWeight; ring,
    show straightWeight d x = 1 - (1 - (2 * (d : ℝ) - 1)⁻¹)*x
      by unfold straightWeight turnWeight; ring]

end LorentzMirror.Escape.Coefficient
