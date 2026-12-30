import LorentzMirror.Escape.RootLate.RootScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology

namespace LorentzMirror.Escape.RootLate

/-- The number of half-decay blocks can grow only as the logarithm and
still dominate every fixed polynomial loss from the size of the cell. -/
theorem log_block_error_tends_zero (n : ℕ) :
    Tendsto (fun p : ℝ => (1/2:ℝ)^⌊-Real.log p⌋₊ * (-Real.log p)^n)
      (𝓝[>] 0) (𝓝 0) := by
  let b := Real.log 2
  have hb : 0 < b := Real.log_pos (by norm_num)
  have hh : Tendsto (fun p : ℝ => -Real.log p) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hs : Tendsto (fun x : ℝ => x^n * Real.exp (-b*x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) b hb
  have ht := ((hs.comp hh).const_mul (Real.exp b))
  simp only [mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [hh.eventually (eventually_ge_atTop (0:ℝ))] with p hp
    exact mul_nonneg (by positivity) (pow_nonneg hp _)
  · filter_upwards [hh.eventually (eventually_ge_atTop (0:ℝ))] with p hp
    let H := -Real.log p
    have hf : H < (⌊H⌋₊ : ℝ)+1 := Nat.lt_floor_add_one _
    have he : (1/2:ℝ)^⌊H⌋₊ = Real.exp (-b*(⌊H⌋₊ : ℝ)) := by
      rw [show (1/2:ℝ) = Real.exp (-b) by dsimp [b]; rw [Real.exp_neg,Real.exp_log (by norm_num),one_div],
        ← Real.exp_nat_mul]
      ring_nf
    change (1/2:ℝ)^⌊H⌋₊ * H^n ≤ Real.exp b * (H^n * Real.exp (-b*H))
    rw [he,show Real.exp b * (H^n * Real.exp (-b*H)) = Real.exp (b-b*H)*H^n by
      rw [show b-b*H = b+(-b*H) by ring,Real.exp_add]; ring]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_nonneg hp _)
    nlinarith [mul_le_mul_of_nonneg_left hf.le hb.le]

/-- If the odd cell width has its advertised logarithmic scale, the
window of H^14/p fits at least floor(H) half-decay blocks of the
kinetic estimate. -/
theorem continuation_block_budget
    (C : ℝ) (hC : 0 ≤ C) {p H : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (hH : 1024*C+2 ≤ H) (B : ℕ) (hm : p*B ≤ 2*H^4) :
    ⌊H⌋₊ * (2 * ⌈8*C*(p*B)^3/p⌉₊) ≤ ⌈H^14/p⌉₊ := by
  have hp₀ : 0 < p := hp.1
  have hH₁ : 1 ≤ H := by linarith
  have hH₀ : 0 ≤ H := by linarith
  let a := 8*C*(p*B)^3/p
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hc := (Nat.ceil_lt_add_one ha).le
  have hf := Nat.floor_le hH₀
  have he : ((⌊H⌋₊ * (2*⌈a⌉₊) : ℕ) : ℝ) ≤ H*(2*(a+1)) := by
    push_cast
    gcongr
  have hm' : (p*(B:ℝ))^3 ≤ 8*H^12 := by
    have h := pow_le_pow_left₀ (show 0 ≤ p*(B:ℝ) by positivity) hm 3
    convert h using 1 <;> ring
  have hb : a ≤ 64*C*H^12/p := by
    dsimp [a]
    apply div_le_div_of_nonneg_right _ hp₀.le
    have ht := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 8*C by positivity)
    nlinarith only [ht]
  have ht : H*(2*(a+1)) ≤ H^14/p := by
    apply (le_div_iff₀ hp₀).mpr
    have h := (le_div_iff₀ hp₀).mp hb
    have hb' : H ≤ H^13 := by
      calc
        _ ≤ H*H^12 := le_mul_of_one_le_right hH₀ (one_le_pow₀ hH₁)
        _ = _ := by ring
    have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*H by positivity)
    have h₂ : 2*H*p ≤ 2*H^13 := by
      exact (mul_le_mul_of_nonneg_left hp.2 (by positivity : 0 ≤ 2*H)).trans (by linarith)
    have h₃ := mul_le_mul_of_nonneg_right (show 128*C+2 ≤ H by linarith) (pow_nonneg hH₀ 13)
    nlinarith only [h₁,h₂,h₃]
  exact_mod_cast (he.trans (ht.trans (Nat.le_ceil _)))

end LorentzMirror.Escape.RootLate
