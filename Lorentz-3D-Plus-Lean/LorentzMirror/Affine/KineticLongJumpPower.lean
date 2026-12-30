import LorentzMirror.Affine.Depth
import LorentzMirror.Escape.Retention.ClippedProbeLogScales

open Filter
open scoped Topology

namespace LorentzMirror.Affine

open Retention.ClippedProbeScale

/-- A tail cost at the original logarithmic kinetic scale is smaller
than every fixed power of the density, even after multiplying by a
fixed moment of the rescaled jump diameter. -/
theorem kinetic_long_moment_factor_eventually (t r : ℕ) (N κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      (p*((t*box p : ℕ) : ℝ))^r * Real.exp (-κ * logDensity p ^ 4) ≤
        (3*(t : ℝ))^r * p^N := by
  have hp1 : ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
  filter_upwards [hp1, self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)),
    logDensity_tendsto.eventually_ge_atTop (max 1 ((N+1)/κ)),
    eventually_log_rpow_le (((4*r : ℕ) : ℝ)) (by norm_num : (0 : ℝ) < 1)] with p hp1 hp hH hlog
  have hp0 : 0 < p := hp
  let H := logDensity p
  have hH1 : 1 ≤ H := (le_max_left _ _).trans hH
  have hH0 : 0 ≤ H := by linarith
  have hbox : p*(box p : ℝ) ≤ 3*H^4 := by
    have h := (box_mul_bounds hp).2
    change p*(box p : ℝ) ≤ H^4+2*p at h
    linarith [one_le_pow₀ hH1 (n := 4)]
  have hpow : (p*((t*box p : ℕ) : ℝ))^r ≤ (3*(t : ℝ))^r*H^(4*r) := by
    have h := mul_le_mul_of_nonneg_left hbox (show (0 : ℝ) ≤ t by positivity)
    calc
      _ = ((t : ℝ)*(p*(box p : ℝ)))^r := by push_cast; ring
      _ ≤ ((t : ℝ)*(3*H^4))^r := pow_le_pow_left₀ (by positivity) h _
      _ = _ := by rw [show (t : ℝ)*(3*H^4) = (3*t)*H^4 by ring,mul_pow, ← pow_mul]
  have hexp : Real.exp (-κ * H^4) ≤ p^(N+1) := by
    have hh : N+1 ≤ H*κ := (div_le_iff₀ hκ).mp ((le_max_right _ _).trans hH)
    have hh3 : H ≤ H^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hH1 (show 1 ≤ 3 by decide)
    rw [Real.rpow_def_of_pos hp]
    apply Real.exp_le_exp.mpr
    rw [show Real.log p = -H by simp [H,logDensity]]
    have h₁ := mul_le_mul_of_nonneg_right hh hH0
    have h₂ := mul_le_mul_of_nonneg_right hh3 (mul_nonneg hκ.le hH0)
    nlinarith only [h₁,h₂]
  have hlog' : H^(4*r) ≤ p^(-1 : ℝ) := by
    rw [abs_of_nonpos (Real.log_nonpos hp.le hp1),Real.rpow_natCast] at hlog
    exact hlog
  calc
    _ ≤ ((3*(t : ℝ))^r*H^(4*r)) * Real.exp (-κ*H^4) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ ≤ ((3*(t : ℝ))^r*p^(-1 : ℝ)) * p^(N+1) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlog' (by positivity)) hexp
        (Real.exp_nonneg _) (mul_nonneg (by positivity) (Real.rpow_nonneg hp0.le _))
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hp]
      ring_nf

end LorentzMirror.Affine
