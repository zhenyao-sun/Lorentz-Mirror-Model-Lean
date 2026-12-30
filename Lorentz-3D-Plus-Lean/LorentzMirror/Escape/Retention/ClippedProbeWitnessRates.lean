import LorentzMirror.Escape.Retention.ClippedProbeLogErrors
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter
open scoped Topology BigOperators

/-- The Section 4 witness-family counting entropy is absorbed by the
two physical error exponents. Allowing a polynomial number of plane
specifications per witness does not change the resulting rate. -/
theorem witnessError_eventually_le {C c c' : ℝ} (hC : 0 < C) (hc : 0 < c) (hc' : 0 < c')
    (a rate : ℕ) :
    ∀ᶠ p in 𝓝[>] 0, ∀ s : ℕ, 0 < s →
      let H := logDensity p
      let B := box p
      let m := p*(B:ℝ)
      (C*(B:ℝ)^a)^s*(Real.exp (-c*s*m)+2*Real.exp (-c'*s*H^8/m)) ≤ p^(rate*s) := by
  let q := min c (c'/2)
  let K : ℝ := max 0 (Real.log C)+Real.log 3+2*(a:ℝ)+(rate:ℝ)+1
  have hq : 0 < q := lt_min hc (by positivity)
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    logDensity_tendsto.eventually (eventually_ge_atTop (max 2 (K/q))),
    density_log_power_small 2 1 (by norm_num) 4] with p hp hp1 hH hsmall
  change 0 < p at hp
  intro s hs H B m
  have hH2 : 2 ≤ H := (le_max_left _ _).trans hH
  have hH1 : 1 ≤ H := by linarith
  obtain ⟨_,_,hm,hm'⟩ := room hp hp1.2.le hH2
  have hmp : 0 < m := lt_of_lt_of_le (by positivity : 0 < H^4) hm
  have hBpos : 0 < (B:ℝ) := pos_of_mul_pos_right hmp hp.le
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hsq : Real.sqrt p ≤ 1 := by simpa using Real.sqrt_le_sqrt hp1.2.le
  have hBp : (B:ℝ)*p^2 ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hm' hp.le
    nlinarith only [hh,hsmall,hsq]
  have hlogp : Real.log p = -H := by simp [H,logDensity]
  have hlogB : Real.log B ≤ 2*H := by
    have hh := Real.log_nonpos (mul_nonneg hBpos.le (sq_nonneg p)) hBp
    rw [Real.log_mul hBpos.ne' (pow_ne_zero _ hp.ne'), Real.log_pow,hlogp] at hh
    norm_num at hh
    linarith
  have hqH : K ≤ q*H := by
    have hh := (div_le_iff₀ hq).mp ((le_max_right _ _).trans hH)
    linarith
  have hqH4 : K*H ≤ q*H^4 := by
    have hh := mul_le_mul_of_nonneg_right hqH (show 0 ≤ H by positivity)
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH1 (show 2 ≤ 4 by decide)) hq.le
    nlinarith only [hh,he]
  have hmark : Real.exp (-c*s*m) ≤ Real.exp (-q*s*H^4) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul (min_le_left c (c'/2)) hm (by positivity) hc.le
    have he := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg s)
    nlinarith only [he]
  have hprobe : Real.exp (-c'*s*H^8/m) ≤ Real.exp (-q*s*H^4) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ hmp).mpr
    have hh := mul_le_mul (min_le_right c (c'/2)) hm' hmp.le (by positivity : 0 ≤ c'/2)
    have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ (s:ℝ)*H^4 by positivity)
    nlinarith only [he,show H^4*H^4 = H^8 by ring]
  have hfactor : (C*(B:ℝ)^a)^s =
      Real.exp ((s:ℝ)*(Real.log C+(a:ℝ)*Real.log B)) := by
    rw [Real.exp_nat_mul,← Real.log_pow,← Real.log_mul hC.ne' (pow_ne_zero _ hBpos.ne'),Real.exp_log (by positivity)]
  have hthree : (3:ℝ) ≤ Real.exp ((s:ℝ)*Real.log 3) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hs
  calc
    _ ≤ (C*(B:ℝ)^a)^s*(3*Real.exp (-q*s*H^4)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hmark,hprobe]) (by positivity)
    _ ≤ (C*(B:ℝ)^a)^s*(Real.exp ((s:ℝ)*Real.log 3)*Real.exp (-q*s*H^4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hthree (Real.exp_nonneg _)) (by positivity)
    _ ≤ _ := by
      rw [hfactor,← Real.exp_add,← Real.exp_add,← Real.exp_log hp,← Real.exp_nat_mul,hlogp,Nat.cast_mul]
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left hlogB (Nat.cast_nonneg a)
      have h2 : Real.log C + Real.log 3 + (2*(a:ℝ)+(rate:ℝ))*H ≤ K*H := by
        have hh : Real.log C+Real.log 3 ≤ max 0 (Real.log C)+Real.log 3 := by
          linarith [le_max_right (0:ℝ) (Real.log C)]
        have hn : 0 ≤ max 0 (Real.log C)+Real.log 3 := by
          linarith [le_max_left (0:ℝ) (Real.log C),Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)]
        have he := le_mul_of_one_le_right hn hH1
        dsimp only [K]
        nlinarith only [hh,he,hH1]
      have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg s)
      have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg s)
      have h5 := mul_le_mul_of_nonneg_left hqH4 (Nat.cast_nonneg s)
      nlinarith only [h3,h4,h5]

end LorentzMirror.Retention.ClippedProbeScale
