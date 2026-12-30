import LorentzMirror.Homogenization.SourceSmoothCutoff
import LorentzMirror.Homogenization.SourceIsotropicMatrixTest
import LorentzMirror.Homogenization.PhysicalCommonWaveTests

open Filter MeasureTheory Set
open scoped Classical ContDiff Topology Laplacian SchwartzMap

namespace LorentzMirror.Homogenization

private theorem cutoffGradient_mul {d : ℕ} (f g : Space d → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d) :
    sourceFluxTestGradient (fun x => f x*g x) i = fun x =>
      f x*sourceFluxTestGradient g i x + g x*sourceFluxTestGradient f i x := by
  funext x
  unfold sourceFluxTestGradient
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem cutoffHessian_mul_diag {d : ℕ} (f g : Space d → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d) (x : Space d) :
    sourceFluxTestHessian (fun x => f x*g x) i i x =
      f x*sourceFluxTestHessian g i i x + g x*sourceFluxTestHessian f i i x +
      2*sourceFluxTestGradient f i x*sourceFluxTestGradient g i x := by
  let f₁ := sourceFluxTestGradient f i
  let g₁ := sourceFluxTestGradient g i
  have hf₁ := contDiff_sourceFluxTestGradient f hf i
  have hg₁ := contDiff_sourceFluxTestGradient g hg i
  unfold sourceFluxTestHessian
  rw [cutoffGradient_mul f g hf hg i, fderiv_fun_add ((hf.mul hg₁).differentiable (by simp) x)
    ((hg.mul hf₁).differentiable (by simp) x), ContinuousLinearMap.add_apply]
  change sourceFluxTestGradient (fun x => f x*g₁ x) i x + sourceFluxTestGradient (fun x => g x*f₁ x) i x = _
  rw [cutoffGradient_mul f g₁ hf hg₁ i,cutoffGradient_mul g f₁ hg hf₁ i]
  unfold f₁ g₁ sourceFluxTestGradient
  ring

/-- Dominated convergence for a scalar cutoff coefficient in an
integrable real test against a bounded complex field. -/
private theorem cutoffCoefficient_integral_tendsto {d : ℕ}
    (a : ℕ → Space d → ℝ) (ha : ∀ N, Measurable (a N)) (a₀ C : ℝ)
    (hb : ∀ N x, |a N x| ≤ C) (hl : ∀ x, Tendsto (fun N => a N x) atTop (𝓝 a₀))
    (f : Space d → ℝ) (hf : Integrable f) (U : Space d → ℂ)
    (hU : AEStronglyMeasurable U volume) (hUb : ∀ᵐ x ∂volume, ‖U x‖ ≤ 1) :
    Tendsto (fun N => ∫ x, ((a N x*f x:ℝ):ℂ)*U x) atTop (𝓝 (∫ x, ((a₀*f x:ℝ):ℂ)*U x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => C*|f x|) (fun N => ?_)
    (hf.abs.const_mul C) (fun N => ?_) ?_
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable ((ha N).aestronglyMeasurable.mul hf.aestronglyMeasurable)).mul hU
  · filter_upwards [hUb] with x hx
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) hx).trans (mul_le_mul_of_nonneg_right (hb N x) (abs_nonneg _))
  · exact ae_of_all _ fun x => ((Complex.continuous_ofReal.tendsto _).comp ((hl x).mul_const (f x))).mul_const (U x)

private theorem cutoffCoefficient_integrable {d : ℕ}
    (a : Space d → ℝ) (ha : Measurable a) (C : ℝ) (hb : ∀ x, |a x| ≤ C)
    (f : Space d → ℝ) (hf : Integrable f) (U : Space d → ℂ)
    (hU : AEStronglyMeasurable U volume) (hUb : ∀ᵐ x ∂volume, ‖U x‖ ≤ 1) :
    Integrable (fun x => ((a x*f x:ℝ):ℂ)*U x) := by
  refine (hf.abs.const_mul C).mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable (ha.aestronglyMeasurable.mul hf.aestronglyMeasurable)).mul hU) ?_
  filter_upwards [hUb] with x hx
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) hx).trans (mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _))

theorem sourceSchwartzCutoffIntegral_tendsto {d : ℕ} (f : Space d → ℝ) (hf : Integrable f)
    (U : Space d → ℂ) (hU : AEStronglyMeasurable U volume) (hUb : ∀ᵐ x ∂volume, ‖U x‖ ≤ 1) :
    Tendsto (fun N => ∫ x, ((sourceSmoothCutoff N x*f x:ℝ):ℂ)*U x) atTop (𝓝 (∫ x, (f x:ℂ)*U x)) := by
  have h := cutoffCoefficient_integral_tendsto sourceSmoothCutoff
    (fun N => (sourceSmoothCutoff_contDiff N).continuous.measurable) 1 1
    (fun N x => abs_le.2 ⟨(by linarith [sourceSmoothCutoff_nonneg N x]),sourceSmoothCutoff_le_one N x⟩)
    (fun x => tendsto_const_nhds.congr' ((sourceSmoothCutoff_eventually_one x).mono fun _ h => h.symm)) f hf U hU hUb
  simpa only [one_mul] using h

theorem sourceSchwartzCutoffHessian_tendsto {d : ℕ} (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfi : Integrable f) (i : Fin d) (hfg : Integrable (sourceFluxTestGradient f i))
    (hfh : Integrable (sourceFluxTestHessian f i i))
    (U : Space d → ℂ) (hU : AEStronglyMeasurable U volume) (hUb : ∀ᵐ x ∂volume, ‖U x‖ ≤ 1) :
    Tendsto (fun N => ∫ x, (sourceFluxTestHessian (fun y => sourceSmoothCutoff N y*f y) i i x : ℂ)*U x)
      atTop (𝓝 (∫ x, (sourceFluxTestHessian f i i x:ℂ)*U x)) := by
  obtain ⟨A,hA,hAb⟩ := sourceSmoothCutoff_gradient_bound (d := d)
  obtain ⟨C,hC,hCb⟩ := sourceSmoothCutoff_hessian_bound (d := d)
  have hI₁ := sourceSchwartzCutoffIntegral_tendsto _ hfh U hU hUb
  have hbg N x : |sourceFluxTestGradient (sourceSmoothCutoff N) i x| ≤ A :=
    (hAb N i x).trans (mul_le_of_le_one_right hA (sourceCutoffScale_le_one N))
  have hbh N x : |sourceFluxTestHessian (sourceSmoothCutoff N) i i x| ≤ C :=
    (hCb N i i x).trans (mul_le_of_le_one_right hC (pow_le_one₀ (sourceCutoffScale_pos N).le (sourceCutoffScale_le_one N)))
  have hmG N := (contDiff_sourceFluxTestGradient (sourceSmoothCutoff N) (sourceSmoothCutoff_contDiff N) i).continuous.measurable
  have hmH N := (contDiff_sourceFluxTestHessian (sourceSmoothCutoff N) (sourceSmoothCutoff_contDiff N) i i).continuous.measurable
  have hG₀ x : Tendsto (fun N => sourceFluxTestGradient (sourceSmoothCutoff N) i x) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun N => hAb N i x)
    simpa only [mul_zero] using sourceCutoffScale_tendsto.const_mul A
  have hH₀ x : Tendsto (fun N => sourceFluxTestHessian (sourceSmoothCutoff N) i i x) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun N => hCb N i i x)
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using (sourceCutoffScale_tendsto.pow 2).const_mul C
  have hI₂ := cutoffCoefficient_integral_tendsto _ hmH 0 C hbh hH₀ f hfi U hU hUb
  have hI₃ := (cutoffCoefficient_integral_tendsto _ hmG 0 A hbg hG₀ _ hfg U hU hUb).const_mul (2:ℂ)
  have hAll := (hI₁.add hI₂).add hI₃
  simp only [zero_mul,Complex.ofReal_zero,integral_zero,mul_zero,add_zero] at hAll
  refine hAll.congr fun N => ?_
  have e₁ : Integrable (fun x => ((sourceSmoothCutoff N x*sourceFluxTestHessian f i i x:ℝ):ℂ)*U x) :=
    cutoffCoefficient_integrable _ (sourceSmoothCutoff_contDiff N).continuous.measurable 1
      (fun x => by rw [abs_of_nonneg (sourceSmoothCutoff_nonneg N x)]; exact sourceSmoothCutoff_le_one N x)
      _ hfh U hU hUb
  have e₂ := cutoffCoefficient_integrable _ (hmH N) C (hbh N) f hfi U hU hUb
  have e₃ := (cutoffCoefficient_integrable _ (hmG N) A (hbg N) _ hfg U hU hUb).const_mul (2:ℂ)
  let S (x : Space d) := ((sourceSmoothCutoff N x*sourceFluxTestHessian f i i x:ℝ):ℂ)*U x +
    ((sourceFluxTestHessian (sourceSmoothCutoff N) i i x*f x:ℝ):ℂ)*U x
  have eS : Integrable S := e₁.add e₂
  rw [← integral_const_mul,← integral_add e₁ e₂]
  change (∫ x, S x) + (∫ x, 2 * (((sourceFluxTestGradient (sourceSmoothCutoff N) i x *
    sourceFluxTestGradient f i x:ℝ):ℂ) * U x)) = _
  rw [← integral_add eS e₃]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [S,Pi.add_apply]
    rw [cutoffHessian_mul_diag _ _ (sourceSmoothCutoff_contDiff N) hf]
    push_cast
    ring

end LorentzMirror.Homogenization
