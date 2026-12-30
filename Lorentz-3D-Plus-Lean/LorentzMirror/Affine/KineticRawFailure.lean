import LorentzMirror.Affine.RawDilutionRate
import LorentzMirror.Affine.RetainedPairScale

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Retention.ClippedProbeScale

/-- The quarter-box cutoff makes the physical geometric timeout
smaller than p at the prescribed kinetic scale. -/
theorem kinetic_timeout_tail {p : ℝ} (hp : 0 < p) (hp8 : p ≤ 1/8)
    (hH : 3 ≤ logDensity p) : (1-p)^(box p/4-1) ≤ p := by
  let H := logDensity p
  let n := box p/4-1
  have hK := (kinetic_quarter_bounds hp hp8 (by linarith)).1
  have hₙ : (box p : ℝ) ≤ 4*(n : ℝ)+7 := by
    exact_mod_cast (show box p ≤ 4*n+7 by dsimp only [n]; omega)
  have hpn : p * (box p : ℝ) ≤ 4*(p*(n : ℝ))+7*p := by
    nlinarith only [mul_le_mul_of_nonneg_left hₙ hp.le]
  have hH4 : 27*H ≤ H^4 := by
    have hH3 : (3 : ℝ)^3 ≤ H^3 := pow_le_pow_left₀ (by norm_num) hH 3
    nlinarith only [mul_le_mul_of_nonneg_right hH3 (show 0 ≤ H by linarith)]
  have hexp : H ≤ p*(n : ℝ) := by
    have hB := (box_mul_bounds hp).1
    change H^4 ≤ p*(box p : ℝ) at hB
    linarith
  calc
    _ ≤ (Real.exp (-p))^n := pow_le_pow_left₀ (by linarith)
      (by linarith [Real.add_one_le_exp (-p)]) _
    _ = Real.exp (-(p*(n : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-H) := Real.exp_le_exp.mpr (neg_le_neg hexp)
    _ = p := by dsimp [H,logDensity]; rw [neg_neg, Real.exp_log hp]

/-- The actual two-window matching-free report failure is a positive
power at the same quarter-box cutoff as the retained-pair comparison.
The estimate holds uniformly for every choice of separated roots. -/
theorem eventually_kinetic_raw_geometric_power {d : ℕ}
    (c γ : ℝ) (hc : 0 ≤ c) (hγ : γ < 1 - c * Real.log ((2 * (d : ℝ) + 1) ^ 2)) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ q : I, (q : ℝ) = p →
      ∀ (lo₁ lo₂ : Site d) (normal tangent : Fin d), tangent ≠ normal → lo₁ tangent ≠ lo₂ tangent →
      let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true, false, q))
      (μ (geometricBad (box p/4) lo₁ lo₂ normal (Affine.depth c p))).toReal ≤
        (40 + 32 * (d : ℝ)) * p ^ γ := by
  let C : ℝ := (2 * (d : ℝ) + 1) ^ 2
  have hC : 1 ≤ C := by
    have hd : 0 ≤ (d : ℝ) := by positivity
    dsimp [C]
    nlinarith
  have hpw := Affine.eventually_exploration_power 0 hc hC hγ
  have hp8 : ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ 1/8 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num))
  filter_upwards [hpw, hp8, logDensity_tendsto.eventually_ge_atTop 3,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with p hpw hp8 hH hp
  intro q hq lo₁ lo₂ normal tangent ht hd
  have h := two_window_geometric_dilution_of_tail (box p/4)
    (kinetic_quarter_bounds hp hp8 (by linarith)).1 lo₁ lo₂ normal tangent ht hd (Affine.depth c p) q
    (by simpa [hq] using hp) (by simpa [hq] using kinetic_timeout_tail hp hp8 hH)
  rw [hq] at h
  refine h.trans ?_
  rw [pow_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [C] using hpw) (by positivity)

end LorentzMirror.Affine.Raw
