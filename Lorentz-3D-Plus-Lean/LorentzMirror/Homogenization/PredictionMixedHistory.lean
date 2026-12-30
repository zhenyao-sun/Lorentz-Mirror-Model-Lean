import LorentzMirror.Homogenization.PredictionClockMask
import LorentzMirror.Homogenization.PredictionClockSurvival
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology ENNReal

namespace LorentzMirror.Homogenization

open Moments Retention
noncomputable section
variable {d b : ℕ} [NeZero b]

/-- An observed bounded history can test a future payoff through its
centered conditional mean. The test may also include the initial
velocity and the indicator that the past clock has reached it. -/
theorem mixedPrediction_le_conditional_L1 {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {P : MeasurableSpace Ω} (hP : P ≤ m₀)
    (J F : Ω → ℂ) (hJ : Measurable[P] J) (hJb : ∀ s, ‖J s‖ ≤ 1)
    (hF : Integrable F μ) (c : ℂ) :
    ‖∫ s, J s * (F s-c) ∂μ‖ ≤ ∫ s, ‖μ[F | P] s-c‖ ∂μ := by
  let U := fun s => F s-c
  have hU : Integrable U μ := hF.sub (integrable_const c)
  have hJu : Integrable (fun s => J s * U s) μ :=
    hU.bdd_mul ((hJ.mono hP le_rfl).aestronglyMeasurable) (ae_of_all _ hJb)
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (m := P)
    (ContinuousLinearMap.mul ℝ ℂ) hJ.aestronglyMeasurable hJu hU
  have he : (∫ s, J s * U s ∂μ) = ∫ s, J s * μ[U | P] s ∂μ := by
    rw [← integral_condExp (m := P) hP]
    exact integral_congr_ae hpull
  have hdiff : μ[U | P] =ᵐ[μ] (fun s => μ[F | P] s-c) := by
    have hh := condExp_sub hF (integrable_const c : Integrable (fun _ : Ω => c) μ) P
    change μ[F - (fun _ => c) | P] =ᵐ[μ] μ[F | P] - (fun _ => c)
    simpa only [condExp_const hP] using hh
  change ‖∫ s, J s * U s ∂μ‖ ≤ _
  rw [he,integral_congr_ae (hdiff.mono fun s hh => by rw [hh])]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_condExp.sub (integrable_const c) |>.norm)
  exact ae_of_all _ fun s => by
    change ‖J s * (μ[F | P] s-c)‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hJb s)

/-- Remove the independent past-clock mask on the actual original
signed escape law. This is uniform over all bounded joint functions
of the frozen trajectory and the future cut distance. -/
theorem predictionEscapingGate_pastMask_removeAt
    (p : ℝ) (q : State d) (rank : State d → ℕ)
    (hesc : environmentLaw d p {ω | Nonreturning ω q} ≠ 0) (s : ℝ) (hs : 0 < s)
    (a : ℝ) (ha : 0 ≤ a) (f : ℕ → Environment d × ℕ → ℂ)
    (hf : ∀ N, Measurable (f N)) (R : ℝ) (hfb : ∀ N z, ‖f N z‖ ≤ R) :
    let rate N := physicalWindowRate s N
    let μ N := cond (rootedSignedLaw b d p (rate N)) (predictionEscapingGate q rank)
    let read := physicalClockReadoutAt q ∘ predictionGeometry (b := b)
    Tendsto (fun N : ℕ => ∫ z, (Ici ⌊a*(N:ℝ)⌋₊).indicator (fun _ => (1 : ℂ)) (read z).2.1 *
      f N ((read z).1,(read z).2.2) ∂μ N) atTop (𝓝 0) →
    Tendsto (fun N : ℕ => ∫ z, f N ((read z).1,(read z).2.2) ∂μ N) atTop (𝓝 0) := by
  intro rate μ read hmask
  let c (N : ℕ) : ℂ := (((expMeasure s).map (exponentialCutSteps s (rate N))).real
    (Ici ⌊a*(N:ℝ)⌋₊) : ℝ)
  let A (N : ℕ) := ∫ z, f N ((read z).1,(read z).2.2) ∂μ N
  have hcR := exponentialCutSteps_pastMask_tendsto s hs a ha
  have hc : Tendsto c atTop (𝓝 ((Real.exp (-s*a) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hcR
  have he (N : ℕ) :
      (∫ z, (Ici ⌊a*(N:ℝ)⌋₊).indicator (fun _ => (1 : ℂ)) (read z).2.1 *
        f N ((read z).1,(read z).2.2) ∂μ N) = c N * A N :=
    predictionEscapingGate_integral_pastMaskAt p q (rate N) (physicalWindowRate_pos s N)
      (physicalWindowRate_lt_one s N) rank hesc s hs _ (f N) (hf N) R (hfb N)
  simp_rw [he] at hmask
  have hne : (((Real.exp (-s*a) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (Real.exp_pos (-s*a)).ne'
  have hz := hmask.div hc hne
  rw [zero_div] at hz
  apply hz.congr'
  filter_upwards [hc.eventually_ne hne] with N hN
  exact mul_div_cancel_left₀ (A N) hN

theorem predictionEscapingGate_pastMask_remove
    (p : ℝ) (hd : 0 < d) (rank : State d → ℕ)
    (hesc : environmentLaw d p (escapeEvent hd) ≠ 0) (s : ℝ) (hs : 0 < s)
    (a : ℝ) (ha : 0 ≤ a) (f : ℕ → Environment d × ℕ → ℂ)
    (hf : ∀ N, Measurable (f N)) (R : ℝ) (hfb : ∀ N z, ‖f N z‖ ≤ R) :
    let rate N := physicalWindowRate s N
    let μ N := cond (rootedSignedLaw b d p (rate N)) (predictionEscapingGate (root hd) rank)
    let read := physicalClockReadout hd ∘ predictionGeometry (b := b)
    Tendsto (fun N : ℕ => ∫ z, (Ici ⌊a*(N:ℝ)⌋₊).indicator (fun _ => (1 : ℂ)) (read z).2.1 *
      f N ((read z).1,(read z).2.2) ∂μ N) atTop (𝓝 0) →
    Tendsto (fun N : ℕ => ∫ z, f N ((read z).1,(read z).2.2) ∂μ N) atTop (𝓝 0) :=
  predictionEscapingGate_pastMask_removeAt p (root hd) rank hesc s hs a ha f hf R hfb

end
end LorentzMirror.Homogenization
