import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace LorentzMirror.Homogenization

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

/-- The independent past-clock mask can be pulled out of the raw expectation.
Inside the revealed field, the same mask times the past test is measurable,
so the future payoff can be replaced by its conditional expectation. -/
theorem masked_clock_expectation {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {I J U : Ω → ℂ}
    (hI : AEStronglyMeasurable[m₀] I μ) (hJU : AEStronglyMeasurable[m₀] (J * U) μ)
    (hind : IndepFun I (J * U) μ) (hmask : AEStronglyMeasurable[m] (I * J) μ)
    (hU : Integrable U μ) (hprod : Integrable ((I * J) * U) μ) :
    (∫ ω, I ω ∂μ) * (∫ ω, J ω * U ω ∂μ) =
      ∫ ω, I ω * J ω * (μ[U | m]) ω ∂μ := by
  have h₁ := hind.integral_mul_eq_mul_integral hI hJU
  have h₂ := condExp_bilin_of_aestronglyMeasurable_left
    (μ := μ) (m := m) (ContinuousLinearMap.mul ℝ ℂ) hmask hprod hU
  have h₃ : (∫ ω, (μ[(I * J) * U | m]) ω ∂μ) =
      ∫ ω, I ω * J ω * (μ[U | m]) ω ∂μ := integral_congr_ae h₂
  rw [integral_condExp hm] at h₃
  exact h₁.symm.trans (by simpa [Pi.mul_apply, mul_assoc] using h₃)

/-- Vanishing mean square of the conditional payoff implies vanishing
correlation against any uniformly bounded revealed test. -/
theorem masked_expectation_tendsto_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J U : ℕ → Ω → ℂ}
    (hJ : ∀ n, ∀ᵐ ω ∂μ, ‖J n ω‖ ≤ 1)
    (hJM : ∀ n, AEStronglyMeasurable (J n) μ)
    (hUM : ∀ n, AEStronglyMeasurable (U n) μ)
    (hU : ∀ n, Integrable (fun ω => ‖U n ω‖ ^ 2) μ)
    (hlim : Tendsto (fun n => ∫ ω, ‖U n ω‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, J n ω * U n ω ∂μ) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  have hεs : 0 < ε * ε := mul_pos hε hε
  filter_upwards [(Metric.tendsto_nhds.mp hlim) (ε * ε) hεs] with n hn
  have hnonneg : 0 ≤ ∫ ω, ‖U n ω‖ ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hns : (∫ ω, ‖U n ω‖ ^ 2 ∂μ) < ε * ε := by
    simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hn
  let b (ω : Ω) := ε / 2 + ‖U n ω‖ ^ 2 / (2 * ε)
  have hbi : Integrable b μ := (integrable_const _).add ((hU n).div_const _)
  have hb (ω : Ω) : ‖U n ω‖ ≤ b ω := by
    change ‖U n ω‖ ≤ ε / 2 + ‖U n ω‖ ^ 2 / (2 * ε)
    have hh : ‖U n ω‖ * (2 * ε) ≤
        (ε / 2 + ‖U n ω‖ ^ 2 / (2 * ε)) * (2 * ε) := by
      rw [add_mul, div_mul_cancel₀ _ (by positivity : 2 * ε ≠ 0)]
      nlinarith [sq_nonneg (‖U n ω‖ - ε)]
    exact le_of_mul_le_mul_right hh (by positivity : 0 < 2 * ε)
  have hbprod : ∀ᵐ ω ∂μ, ‖J n ω * U n ω‖ ≤ b ω := by
    filter_upwards [hJ n] with ω hω
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hω).trans (hb ω)
  have hJUi : Integrable (fun ω => J n ω * U n ω) μ :=
    hbi.mono' ((hJM n).mul (hUM n)) hbprod
  have hh : ‖∫ ω, J n ω * U n ω ∂μ‖ < ε := by
    calc
      _ ≤ ∫ ω, ‖J n ω * U n ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, b ω ∂μ := integral_mono_ae hJUi.norm hbi hbprod
      _ = ε / 2 + (∫ ω, ‖U n ω‖ ^ 2 ∂μ) / (2 * ε) := by
        dsimp [b]
        rw [integral_add (integrable_const _) ((hU n).div_const _), integral_const, integral_div]
        simp
      _ < ε := by
        have hdiv := (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * ε)).mpr hns
        have hval : ε * ε / (2 * ε) = ε / 2 := by field_simp
        rw [hval] at hdiv
        linarith
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hh


/-- If the independently masked, bounded revealed tests have vanishing
correlation with the conditional future discrepancy, and mask probabilities
converge to a nonzero value, the unmasked correlations also vanish. -/
theorem unmask_clock_correlation {μ : Measure Ω} [IsProbabilityMeasure μ]
    (m : ℕ → MeasurableSpace Ω) (hm : ∀ n, m n ≤ m₀)
    {I J U : ℕ → Ω → ℂ} {prob : ℂ}
    (hI : ∀ n, AEStronglyMeasurable[m₀] (I n) μ)
    (hJU : ∀ n, AEStronglyMeasurable[m₀] (J n * U n) μ)
    (hind : ∀ n, IndepFun (I n) (J n * U n) μ)
    (hmask : ∀ n, AEStronglyMeasurable[m n] (I n * J n) μ)
    (hb : ∀ n, ∀ᵐ ω ∂μ, ‖I n ω * J n ω‖ ≤ 1)
    (hU : ∀ n, Integrable (U n) μ)
    (hprod : ∀ n, Integrable (I n * J n * U n) μ)
    (hsq : ∀ n, Integrable (fun ω => ‖(μ[U n | m n]) ω‖ ^ 2) μ)
    (hsqLim : Tendsto (fun n => ∫ ω, ‖(μ[U n | m n]) ω‖ ^ 2 ∂μ) atTop (𝓝 0))
    (hprob : Tendsto (fun n => ∫ ω, I n ω ∂μ) atTop (𝓝 prob))
    (hprob₀ : prob ≠ 0) :
    Tendsto (fun n => ∫ ω, J n ω * U n ω ∂μ) atTop (𝓝 0) := by
  have h := masked_expectation_tendsto_zero
    (J := fun n => I n * J n) (U := fun n => μ[U n | m n])
    hb (fun n => (hmask n).mono (hm n)) (fun _ => integrable_condExp.aestronglyMeasurable)
    hsq hsqLim
  have hdiv := h.div hprob hprob₀
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hprob.eventually_ne hprob₀] with n hn
  change (∫ ω, I n ω * J n ω * (μ[U n | m n]) ω ∂μ) / (∫ ω, I n ω ∂μ) = _
  rw [← masked_clock_expectation (hm n) (hI n) (hJU n) (hind n) (hmask n) (hU n) (hprod n)]
  exact mul_div_cancel_left₀ _ hn

end LorentzMirror.Homogenization
