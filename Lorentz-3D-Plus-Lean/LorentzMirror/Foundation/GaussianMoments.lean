import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace LorentzMirror

/-- Fourth norm moment of a standard scalar normal, used as a finite constant. -/
noncomputable def gaussianFourth : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ‖x‖ₑ ^ (4 : ℕ) ∂gaussianReal 0 1

theorem gaussianFourth_lt_top : gaussianFourth < ∞ := by
  have h : MemLp (id : ℝ → ℝ) (4 : ℝ≥0∞) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' 4 (by simp)
  have hh := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := (4 : ℝ≥0∞))
    (by simp) (by simp) h.aestronglyMeasurable).mp h.eLpNorm_lt_top
  have h4 : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
  rw [h4] at hh
  simpa only [gaussianFourth, id, ENNReal.rpow_natCast] using hh

theorem gaussianReal_lintegral_fourth (v : ℝ≥0) :
    ∫⁻ x : ℝ, ‖x‖ₑ ^ (4 : ℕ) ∂gaussianReal 0 v =
      (v : ℝ≥0∞) ^ 2 * gaussianFourth := by
  let a := Real.sqrt (v : ℝ)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha₂ : a ^ 2 = (v : ℝ) := Real.sq_sqrt v.property
  have hm : (gaussianReal 0 1).map (fun x : ℝ => a * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact Subtype.ext ha₂
  rw [← hm, lintegral_map (by fun_prop) (by fun_prop)]
  simp only [enorm_mul, mul_pow]
  rw [lintegral_const_mul _ (by fun_prop)]
  have hae : ‖a‖ₑ ^ (4 : ℕ) = (v : ℝ≥0∞) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    congr 1
    rw [← enorm_pow, ha₂]
    simp
  rw [hae]
  rfl

end LorentzMirror
