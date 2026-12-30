import LorentzMirror.Moments.FixedDirectionTightness
import LorentzMirror.Moments.EndpointTrace

namespace LorentzMirror.Moments

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ}

noncomputable section

theorem integrable_interpolated_endpoint (p : ℝ) (hd : 0 < d) (n : ℕ) :
    Integrable (fun ω => ‖interpolatedPath p hd n ω 1‖^(41/20 : ℝ)) (escapeLaw p hd) := by
  letI : IsFiniteMeasure (escapeLaw p hd) := by unfold escapeLaw; infer_instance
  have hm := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 41/20)).measurable.comp
    ((continuous_eval_const (1 : ℝ≥0)).measurable.comp (measurable_interpolatedPath p hd n)).norm
  refine (integrable_const ((Real.sqrt (p/(n : ℝ)) * n)^(41/20 : ℝ))).mono' hm.aestronglyMeasurable ?_
  filter_upwards with ω
  have he : interpolatedPath p hd n ω 1 =
      Real.sqrt (p/(n : ℝ)) • realSite (position ω hd n) := by
    change Real.sqrt (p/(n : ℝ)) • linearAt (fun j => realSite (position ω hd j)) ((n : ℝ≥0)*1) = _
    rw [mul_one,linearAt_natCast]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), he,
    norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left (norm_position_le ω hd n) (Real.sqrt_nonneg _)) (by norm_num)

theorem fixedEndpointMoment_41_20_of_uniformCutMoment {B b : ℕ}
    (hB : 0 < B) (hb : 1 < b) (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) (hd : 0 < d)
    (hθ : 0 < (stationaryLaw d p).real (centeredEscape d))
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0)
    (hM : UniformCutMomentEstimate d B b p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      (∫ ω, ‖interpolatedPath p hd n ω 1‖^(41/20 : ℝ) ∂escapeLaw p hd) ≤ K := by
  obtain ⟨c,_,hc,hdom⟩ := fixedRoot_pathLaw_le p hd hθ hA
  obtain ⟨K,hK,hinc⟩ :=
    centeredInterpolated_increment_le_of_uniformCutMoment hB hb p hp hp₁ hd hθ hM
  refine ⟨c.toReal*K, mul_nonneg ENNReal.toReal_nonneg hK, ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simp [interpolatedPath, Real.zero_rpow (by norm_num : (41/20 : ℝ) ≠ 0),
      mul_nonneg ENNReal.toReal_nonneg hK]
  let g (w : Path d) : ℝ≥0∞ := ENNReal.ofReal (‖w 1‖^(41/20 : ℝ))
  have hg : Measurable g := ENNReal.measurable_ofReal.comp
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 41/20)).measurable.comp
      (continuous_eval_const (1 : ℝ≥0)).measurable.norm)
  have h := lintegral_mono' (hdom n) (le_refl g)
  rw [lintegral_map hg (measurable_interpolatedPath p hd n), lintegral_smul_measure, smul_eq_mul,
    lintegral_map hg (measurable_centeredInterpolatedPath p n)] at h
  have hici : Integrable (fun z : CenteredState d =>
      ‖centeredInterpolatedPath p n z 1‖^(41/20 : ℝ)) (stationaryEscapeLaw d p) := by
    simpa only [centeredInterpolatedPath_zero, dist_zero_right] using
      integrable_centeredInterpolated_increment (d := d) p n 1 0
  have hh := hinc n (Nat.pos_of_ne_zero hn) 1 0
  simp only [centeredInterpolatedPath_zero, dist_zero_right, NNReal.dist_eq, NNReal.coe_one,
    NNReal.coe_zero, sub_zero, abs_one, Real.one_rpow, mul_one] at hh
  simp only [g] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_interpolated_endpoint p hd n)
      (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _),
    ← ofReal_integral_eq_lintegral_ofReal hici
      (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _),
    ← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
  have hnon : 0 ≤ ∫ z : CenteredState d,
      ‖centeredInterpolatedPath p n z 1‖^(41/20 : ℝ) ∂stationaryEscapeLaw d p :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  exact ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hnon)).mp h).trans
    (mul_le_mul_of_nonneg_left hh ENNReal.toReal_nonneg)

/-- The normalized second moment transfers to the continuous limit
under the actual fixed-direction path law, once the finite endpoint
bound and the distributional limit are available. -/
theorem scaledSecondMoment_tendsto_of_uniformCutMoment {B b : ℕ}
    (hB : 0 < B) (hb : 1 < b) (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) (hd : 0 < d)
    (hθ : 0 < (stationaryLaw d p).real (centeredEscape d))
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0)
    (hM : UniformCutMomentEstimate d B b p)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Y : Ω → Path d) (hY : Measurable Y)
    (hpath : letI := escapeLaw_isProbability p hd hA
      TendstoInDistribution (interpolatedPath p hd) atTop Y (fun _ => escapeLaw p hd) ν)
    (hiY : Integrable (fun z => ‖Y z 1‖^(41/20 : ℝ)) ν) :
    Tendsto (scaledSecondMoment p hd) atTop (𝓝 ((∫ a, ‖Y a 1‖^2 ∂ν) / d)) := by
  obtain ⟨K,hK,h⟩ := fixedEndpointMoment_41_20_of_uniformCutMoment hB hb p hp hp₁ hd hθ hA hM
  let D := max K (∫ a, ‖Y a 1‖^(41/20 : ℝ) ∂ν)
  letI := escapeLaw_isProbability p hd hA
  exact scaledSecondMoment_tendsto_of_path_moment p hp.le hd ν Y hY hpath
    (by norm_num : (2 : ℝ) < 41/20) (hK.trans (le_max_left _ _))
    (integrable_interpolated_endpoint p hd) hiY
    (fun n => (h n).trans (le_max_left _ _)) (le_max_right _ _)

end
end LorentzMirror.Moments
