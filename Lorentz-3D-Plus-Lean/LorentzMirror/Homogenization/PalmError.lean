import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

open Filter MeasureTheory Set
open scoped Topology

namespace LorentzMirror.Homogenization

/-- Bounded convergence for the second-cut probability on a finite circuit
of length `length`. The measure can be the restriction to the finite-circuit
event. No moment of the circuit length is needed. -/
theorem additional_cut_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {length : Ω → ℕ} (hm : Measurable length) :
    Tendsto (fun rate : ℝ => ∫ ω, 1 - (1 - rate) ^ (length ω - 1) ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto
      (fun rate : ℝ => ∫ ω, 1 - (1 - rate) ^ (length ω - 1) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun rate =>
        ((measurable_of_countable (fun n : ℕ => 1 - (1 - rate) ^ (n - 1))).comp
          hm).aestronglyMeasurable
    · have hpos : ∀ᶠ rate : ℝ in 𝓝[>] (0 : ℝ), 0 < rate := self_mem_nhdsWithin
      have hle := (eventually_le_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      filter_upwards [hpos, hle] with rate hr₀ hr₁
      apply ae_of_all
      intro ω
      have hp : 0 ≤ (1 - rate) ^ (length ω - 1) := pow_nonneg (sub_nonneg.mpr hr₁) _
      have hq : (1 - rate) ^ (length ω - 1) ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr hr₁) (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hq)]
      exact sub_le_self 1 hp
    · exact integrable_const _
    · apply ae_of_all
      intro ω
      have hcont : Continuous (fun rate : ℝ => 1 - (1 - rate) ^ (length ω - 1)) := by
        fun_prop
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa only [integral_zero] using ht

/-- Under the two-source root law, the conditional finite-circuit fraction
from (23) vanishes when the uncut escape density is positive. -/
theorem finite_circuit_palm_fraction_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {length : Ω → ℕ} (hm : Measurable length)
    {theta : ℝ} (hθ : 0 < theta) :
    Tendsto (fun rate : ℝ =>
      let rho := ∫ ω, 1 - (1 - rate) ^ (length ω - 1) ∂μ
      rho / (theta + rho)) (𝓝[>] 0) (𝓝 0) := by
  have h := additional_cut_tendsto_zero μ hm
  have hc : Tendsto (fun _ : ℝ => theta) (𝓝[>] (0 : ℝ)) (𝓝 theta) := tendsto_const_nhds
  have hd := hc.add h
  let rho (rate : ℝ) := ∫ ω, 1 - (1 - rate) ^ (length ω - 1) ∂μ
  change Tendsto (rho / (fun rate => theta + rho rate)) (𝓝[>] 0) (𝓝 0)
  simpa only [add_zero, zero_div] using h.div hd (by simpa using hθ.ne')

end LorentzMirror.Homogenization
