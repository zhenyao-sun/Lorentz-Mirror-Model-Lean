import LorentzMirror.Escape.Retention.ClippedProbeLogScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter Asymptotics
open scoped Topology

/-- A quadratic logarithmic exponential eventually beats every fixed
power of the density. -/
theorem exp_log_power_le_density_power {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 2 ≤ k)
    (n : ℕ) : ∀ᶠ p : ℝ in 𝓝[>] 0, Real.exp (-c*logDensity p ^ k) ≤ p^n := by
  filter_upwards [self_mem_nhdsWithin,logDensity_tendsto.eventually
    (eventually_ge_atTop (max 1 ((n:ℝ)/c)))] with p hp hH
  change 0 < p at hp
  let H := logDensity p
  have h1 : 1 ≤ H := (le_max_left _ _).trans hH
  have hb : (n:ℝ) ≤ H*c := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hH)
  have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ H by linarith)
  have hpow : H^2 ≤ H^k := pow_le_pow_right₀ h1 hk
  have h := mul_le_mul_of_nonneg_left hpow hc.le
  change Real.exp (-c*H^k) ≤ p^n
  rw [← Real.exp_log hp,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [show Real.log p = -H by simp [H,logDensity]]
  nlinarith only [hh,h]

/-- Logarithmic polynomial factors multiplying p are negligible
at the square-root scale. -/
theorem density_mul_log_power_isLittleO (n : ℕ) :
    (fun p : ℝ => p*logDensity p ^ n) =o[𝓝[>] 0] (fun p => Real.sqrt p) := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n:ℝ)
    (show (-(1/2) : ℝ) < 0 by norm_num)).mul_isBigO
      (isBigO_refl (fun p : ℝ => p) (𝓝[>] 0))
  refine h.congr' ?_ ?_
  · filter_upwards [logDensity_tendsto.eventually (eventually_ge_atTop (0:ℝ))] with p hp
    have hlog : Real.log p ≤ 0 := by
      change 0 ≤ -Real.log p at hp
      linarith
    simp only [abs_of_nonpos hlog,Real.rpow_natCast,logDensity,mul_comm]
  · filter_upwards [self_mem_nhdsWithin] with p hp
    change 0 < p at hp
    rw [Real.rpow_neg hp.le,← Real.sqrt_eq_rpow]
    have hs := Real.sqrt_pos.2 hp
    calc
      (Real.sqrt p)⁻¹ * p = (Real.sqrt p)⁻¹ * (Real.sqrt p)^2 := by rw [Real.sq_sqrt hp.le]
      _ = Real.sqrt p := by rw [pow_two,← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]

theorem density_log_power_small (C ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, C*(p*logDensity p ^ n) ≤ ε*Real.sqrt p := by
  have h := ((density_mul_log_power_isLittleO n).const_mul_left C).bound hε
  filter_upwards [h] with p hp
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using hp)

theorem half_pow_le_exp (n : ℕ) :
    (1/2 : ℝ)^n = Real.exp (-(Real.log 2)*(n:ℝ)) := by
  rw [show (1/2:ℝ) = Real.exp (-(Real.log 2)) by
    rw [Real.exp_neg,Real.exp_log (by norm_num)]
    norm_num,← Real.exp_nat_mul,mul_comm (n:ℝ)]

theorem straight_pow_le_exp {t : ℝ} (ht : t ≤ 1) (n : ℕ) :
    (1-t)^n ≤ Real.exp (-t*(n:ℝ)) := by
  rw [mul_comm (-t),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr ht) (by linarith [Real.add_one_le_exp (-t)]) n

end LorentzMirror.Retention.ClippedProbeScale
