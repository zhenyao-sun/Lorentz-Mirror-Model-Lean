import LorentzMirror.Moments.EndpointTrace
import Mathlib.Probability.Distributions.Gaussian.Fernique

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace LorentzMirror.Moments

variable {d : ℕ}

theorem brownian_eval_one_map {W : ProbabilityMeasure (Path d)} (hW : IsStandardBrownianLaw W) :
    (W : Measure (Path d)).map (fun w => w 1) = stdGaussian (Space d) := by
  have heq : (fun w : Path d => w 1) =ᵐ[(W : Measure (Path d))] fun w => w 1 - w 0 := by
    filter_upwards [hW.startsAtZero] with w hw
    rw [hw, sub_zero]
  rw [Measure.map_congr heq, hW.incrementLaw 0 1 (by norm_num)]
  simp

theorem stdGaussian_norm_sq :
    (∫ x : Space d, ‖x‖ ^ 2 ∂stdGaussian (Space d)) = d := by
  let γ := multivariateGaussian (0 : Space d) (1 : Matrix (Fin d) (Fin d) ℝ)
  have heq : γ = stdGaussian (Space d) := multivariateGaussian_zero_one
  have hp (i : Fin d) :
      MeasurePreserving (fun x : Space d => x i) γ (gaussianReal 0 1) := by
    simpa [γ] using (measurePreserving_eval_multivariateGaussian (μ := (0 : Space d))
      (S := (1 : Matrix (Fin d) (Fin d) ℝ)) Matrix.PosSemidef.one (i := i))
  have hreal : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    have hm := IsGaussian.memLp_two_id (μ := gaussianReal (0 : ℝ) (1 : ℝ≥0))
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using hm.integrable_norm_pow' (p := 2)
  have hcoord (i : Fin d) : Integrable (fun x : Space d => x i ^ 2) γ :=
    (hp i).integrable_comp_of_integrable hreal
  have hv : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    have h := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    simpa [integral_id_gaussianReal] using h
  rw [← heq]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => hcoord i)]
  have hi (i : Fin d) : (∫ x : Space d, x i ^ 2 ∂γ) = 1 := by
    rw [← integral_map (hp i).measurable.aemeasurable (by fun_prop : AEStronglyMeasurable
      (fun x : ℝ => x ^ 2) (γ.map (fun x : Space d => x i))), (hp i).map_eq, hv]
  simp [hi]

theorem brownian_scaled_norm_sq {W : ProbabilityMeasure (Path d)} (hW : IsStandardBrownianLaw W)
    {v : ℝ} (hv : 0 ≤ v) :
    (∫ w, ‖(Real.sqrt v • w : Path d) 1‖ ^ 2 ∂(W : Measure (Path d))) = v * d := by
  have hm : Measurable (fun w : Path d => w 1) := (continuous_eval_const 1).measurable
  simp only [ContinuousMap.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hv]
  rw [integral_const_mul, ← integral_map hm.aemeasurable (f := fun x : Space d => ‖x‖ ^ 2) (by fun_prop),
    brownian_eval_one_map hW, stdGaussian_norm_sq]

theorem integrable_brownian_scaled_norm_rpow {W : ProbabilityMeasure (Path d)}
    (hW : IsStandardBrownianLaw W) (v r : ℝ) (hr : 0 < r) :
    Integrable (fun w : Path d => ‖(Real.sqrt v • w : Path d) 1‖ ^ r) (W : Measure (Path d)) := by
  let γ := stdGaussian (Space d)
  have hm : MeasurePreserving (fun w : Path d => w 1) (W : Measure (Path d)) γ :=
    ⟨(continuous_eval_const 1).measurable, brownian_eval_one_map hW⟩
  have hl := IsGaussian.memLp_id γ (ENNReal.ofReal r) ENNReal.ofReal_ne_top
  have hi : Integrable (fun x : Space d => ‖x‖ ^ r) γ := by
    simpa only [id_eq, ENNReal.toReal_ofReal hr.le] using hl.integrable_norm_rpow'
  have hscaled := (hm.integrable_comp_of_integrable hi).const_mul (Real.sqrt v ^ r)
  simpa only [Function.comp_def, ContinuousMap.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
    using hscaled

/-- An interpolation FCLT plus the superquadratic cut-moment estimate yields
the exact trace limit appearing in `DiffusionStatement`. -/
theorem trace_tendsto_brownian (p : ℝ) (hp : 0 ≤ p) (hd : 0 < d)
    [IsProbabilityMeasure (escapeLaw p hd)] {W : ProbabilityMeasure (Path d)}
    (hW : IsStandardBrownianLaw W) {v : ℝ} (hv : 0 ≤ v)
    (hpath : TendstoInDistribution (interpolatedPath p hd) atTop
      (fun w : Path d => Real.sqrt v • w) (fun _ => escapeLaw p hd) (W : Measure (Path d)))
    {r C : ℝ} (hr : 2 < r)
    (hi : ∀ n, Integrable (fun ω => ‖interpolatedPath p hd n ω 1‖ ^ r) (escapeLaw p hd))
    (hb : ∀ n, (∫ ω, ‖interpolatedPath p hd n ω 1‖ ^ r ∂escapeLaw p hd) ≤ C) :
    Tendsto (scaledSecondMoment p hd) atTop (𝓝 v) := by
  let hI := integrable_brownian_scaled_norm_rpow hW v r (by linarith)
  let C' := max 0 (max C (∫ w, ‖(Real.sqrt v • w : Path d) 1‖ ^ r ∂(W : Measure (Path d))))
  have h := scaledSecondMoment_tendsto_of_path_moment p hp hd (W : Measure (Path d))
    (fun w => Real.sqrt v • w) (by fun_prop) hpath hr (le_max_left _ _) hi hI
    (fun n => (hb n).trans ((le_max_left _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans (le_max_right _ _))
  rwa [brownian_scaled_norm_sq hW hv, mul_div_cancel_right₀ _ (by positivity : (d : ℝ) ≠ 0)] at h

end LorentzMirror.Moments
