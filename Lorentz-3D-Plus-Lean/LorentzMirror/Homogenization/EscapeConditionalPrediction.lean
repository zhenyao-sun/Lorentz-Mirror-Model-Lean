import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Analysis.Complex.Basic

open MeasureTheory Set
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

/-- Multiplying a finite measure by a finite scalar preserves each
conditional prediction on the scaled law. -/
theorem conditionalPrediction_smul_measure
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (f : Ω → ℂ) (hf : Integrable f μ) :
    (c • μ)[f | m] =ᵐ[c • μ] μ[f | m] := by
  haveI : IsFiniteMeasure (c • μ) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ _)⟩
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm (hf.smul_measure hc)
    (fun _ _ _ => (integrable_condExp.smul_measure hc).integrableOn) _
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro S hS _
  simp only [Measure.restrict_smul,integral_smul_measure]
  rw [setIntegral_condExp hm hf hS]

end LorentzMirror.Homogenization
