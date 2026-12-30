import LorentzMirror.Moments.PhysicalEndpointTrace

namespace LorentzMirror.Moments

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

variable {d : ℕ}

noncomputable section

theorem standardBrownian_timeOne_map (W : ProbabilityMeasure (Path d)) (hW : IsStandardBrownianLaw W) :
    (W : Measure (Path d)).map (fun w => w 1) =
      multivariateGaussian (0 : Space d) (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have ha : (fun w : Path d => w 1) =ᵐ[(W : Measure (Path d))] fun w => w 1 - w 0 := by
    filter_upwards [hW.startsAtZero] with w h
    rw [h,sub_zero]
  rw [Measure.map_congr ha]
  simpa using hW.incrementLaw 0 1 (by norm_num)

private theorem standardBrownian_normSq_integral (W : ProbabilityMeasure (Path d))
    (hW : IsStandardBrownianLaw W) :
    (∫ w : Path d, ‖w 1‖^2 ∂(W : Measure (Path d))) = d := by
  let G := multivariateGaussian (0 : Space d) (1 : Matrix (Fin d) (Fin d) ℝ)
  have hmap := standardBrownian_timeOne_map W hW
  have hm := (continuous_eval_const (1 : ℝ≥0) : Continuous (fun w : Path d => w 1)).measurable
  rw [← integral_map hm.aemeasurable (f := fun x : Space d => ‖x‖^2)
    (by fun_prop), hmap]
  change (∫ x : Space d, ‖x‖^2 ∂G) = _
  have hp (i : Fin d) : MeasurePreserving (fun x : Space d => x i) G (gaussianReal 0 1) := by
    simpa [G, Matrix.one_apply] using
      (measurePreserving_eval_multivariateGaussian (μ := (0 : Space d))
        (S := (1 : Matrix (Fin d) (Fin d) ℝ)) Matrix.PosSemidef.one (i := i))
  have hi : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_norm_rpow
      (by simp) (by simp)
    simpa [Real.norm_eq_abs, sq_abs, Real.rpow_two] using h
  have hval : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    simp only [id] at h
    simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using h
  have hg (i : Fin d) : (∫ x : Space d, (x i)^2 ∂G) = 1 := by
    have h := integral_map (μ := G) (hp i).measurable.aemeasurable
      (f := fun x : ℝ => x^2) (by fun_prop)
    rw [(hp i).map_eq,hval] at h
    exact h.symm
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  have hi' (i : Fin d) : Integrable (fun x : Space d => (x i)^2) G :=
    (hp i).integrable_comp_of_integrable hi
  rw [integral_finsetSum Finset.univ (fun i _ => hi' i)]
  simp [hg]

theorem standardBrownian_scaled_integrable (W : ProbabilityMeasure (Path d))
    (hW : IsStandardBrownianLaw W) (v : ℝ) :
    Integrable (fun w => ‖(Real.sqrt v • w) 1‖^(41/20 : ℝ)) (W : Measure (Path d)) := by
  let G := multivariateGaussian (0 : Space d) (1 : Matrix (Fin d) (Fin d) ℝ)
  have hp : MeasurePreserving (fun w : Path d => w 1) (W : Measure (Path d)) G :=
    ⟨(continuous_eval_const _).measurable, standardBrownian_timeOne_map W hW⟩
  have hg : Integrable (fun x : Space d => ‖x‖^(41/20 : ℝ)) G := by
    have h := (IsGaussian.memLp_id G (ENNReal.ofReal (41/20 : ℝ)) ENNReal.ofReal_ne_top).integrable_norm_rpow
      (by norm_num) ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 41/20), id] using h
  have he : (fun w : Path d => ‖(Real.sqrt v • w) 1‖^(41/20 : ℝ)) =
      fun w => (Real.sqrt v)^(41/20 : ℝ) * ‖w 1‖^(41/20 : ℝ) := by
    funext w
    change ‖Real.sqrt v • w 1‖^(41/20 : ℝ) = _
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
  rw [he]
  exact (hp.integrable_comp_of_integrable hg).const_mul _

/-- For the exact diffusion target's Brownian scaling, the trace limit
is precisely the diffusivity, via the verified uniform endpoint transfer. -/
theorem scaledSecondMoment_tendsto_brownian_of_uniformCutMoment {B b : ℕ}
    (hB : 0 < B) (hb : 1 < b) (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) (hd : 0 < d)
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0)
    (hM : UniformCutMomentEstimate d B b p)
    (W : ProbabilityMeasure (Path d)) (hW : IsStandardBrownianLaw W) {v : ℝ} (hv : 0 ≤ v)
    (hpath : letI := escapeLaw_isProbability p hd hA
      TendstoInDistribution (interpolatedPath p hd) atTop (fun w : Path d => Real.sqrt v • w)
        (fun _ => escapeLaw p hd) (W : Measure (Path d))) :
    Tendsto (scaledSecondMoment p hd) atTop (𝓝 v) := by
  have hθ := stationaryEscape_probability_pos p hd hA
  have hmeas : Measurable (fun w : Path d => Real.sqrt v • w) := by fun_prop
  have hlim := scaledSecondMoment_tendsto_of_uniformCutMoment hB hb p hp hp₁ hd hθ hA hM
    (W : Measure (Path d)) _ hmeas hpath (standardBrownian_scaled_integrable W hW v)
  have he : (∫ w : Path d, ‖(Real.sqrt v • w) 1‖^2 ∂(W : Measure (Path d))) = v * d := by
    change (∫ w : Path d, ‖Real.sqrt v • w 1‖^2 ∂(W : Measure (Path d))) = _
    simp_rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hv]
    rw [integral_const_mul,standardBrownian_normSq_integral W hW]
  rw [he, mul_div_cancel_right₀ v (Nat.cast_ne_zero.mpr hd.ne')] at hlim
  exact hlim

end
end LorentzMirror.Moments
