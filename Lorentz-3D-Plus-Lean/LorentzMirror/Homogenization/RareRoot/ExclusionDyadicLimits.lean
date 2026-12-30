import LorentzMirror.Homogenization.RareRoot.CubeExclusion
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LorentzMirror.Homogenization

/-- The subsequence is chosen from the deterministic sequence of
central dyadic means, so it is independent of the sampled geometry. -/
theorem exclusionCubeMean_exists_ae_dyadic_subseq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (g : Ω → Site d → ℂ) (Q : ℕ)
    (hL1 : Tendsto (fun k : ℕ =>
      eLpNorm (fun z => exclusionCubeMean (g z) 0 (2 * 2^(3*(Q*k)))) 1 μ) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ z ∂μ,
      Tendsto (fun k => exclusionCubeMean (g z) 0 (2 * 2^(3*(Q*s k)))) atTop (𝓝 0) := by
  have hf : TendstoInMeasure μ (fun k z => exclusionCubeMean (g z) 0 (2 * 2^(3*(Q*k))))
      atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    simpa only [show (fun _ : Ω => (0 : ℂ)) = 0 from rfl, sub_zero] using hL1
  exact hf.exists_seq_tendsto_ae

/-- The geometric height envelope from (27) is negligible even
at the width of the local cube, after a fixed dyadic dilation. -/
theorem anchoredCharge_div_dyadic_tendsto_zero (d b : ℕ) (U : ℝ) (hU : 0 ≤ U)
    (charge : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ charge k)
    (hcharge : ∀ᶠ k in atTop, charge k ≤ U * (b:ℝ)^(2*d*k)) :
    ∃ Q > 0, Tendsto (fun k => charge k / (2:ℝ)^(Q*k)) atTop (𝓝 0) := by
  let T : ℝ := (b:ℝ)^(2*d)
  obtain ⟨Q, hQ⟩ := pow_unbounded_of_one_lt T (by norm_num : (1:ℝ) < 2)
  let q : ℝ := T / (2:ℝ)^(Q+1)
  have hq₀ : 0 ≤ q := by dsimp [q, T]; positivity
  have hq₁ : q < 1 := by
    apply (div_lt_one (by positivity : (0:ℝ) < (2:ℝ)^(Q+1))).mpr
    exact hQ.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have hmodel : Tendsto (fun k : ℕ => U * q^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁)
  refine ⟨Q+1, by omega, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmodel ?_ ?_⟩
  · exact Eventually.of_forall fun k => div_nonneg (hnonneg k) (by positivity)
  · filter_upwards [hcharge] with k hk
    refine (div_le_div_of_nonneg_right hk (by positivity)).trans_eq ?_
    change U * (b:ℝ)^(2*d*k) / (2:ℝ)^((Q+1)*k) = U * (T / (2:ℝ)^(Q+1))^k
    change U * (b:ℝ)^(2*d*k) / (2:ℝ)^((Q+1)*k) = U * (((b:ℝ)^(2*d)) / (2:ℝ)^(Q+1))^k
    rw [div_pow, ← pow_mul, ← pow_mul]
    ring

end LorentzMirror.Homogenization
