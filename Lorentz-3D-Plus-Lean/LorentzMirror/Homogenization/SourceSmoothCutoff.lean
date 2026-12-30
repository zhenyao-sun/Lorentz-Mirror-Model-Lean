import LorentzMirror.Homogenization.SourceCompactFluxTests
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Filter Set
open scoped Classical ContDiff Topology

namespace LorentzMirror.Homogenization

private noncomputable def sourceUnitBump (d : ℕ) : ContDiffBump (0 : Space d) :=
  ⟨1,2,by norm_num,by norm_num⟩

noncomputable def sourceCutoffScale (N : ℕ) : ℝ := ((N:ℝ)+1)⁻¹

noncomputable def sourceSmoothCutoff {d : ℕ} (N : ℕ) (x : Space d) : ℝ :=
  sourceUnitBump d (sourceCutoffScale N • x)

theorem sourceCutoffScale_pos (N : ℕ) : 0 < sourceCutoffScale N := by
  unfold sourceCutoffScale
  positivity

theorem sourceCutoffScale_le_one (N : ℕ) : sourceCutoffScale N ≤ 1 := by
  unfold sourceCutoffScale
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg N))

theorem sourceCutoffScale_tendsto : Tendsto sourceCutoffScale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

theorem sourceSmoothCutoff_contDiff {d : ℕ} (N : ℕ) : ContDiff ℝ ∞ (sourceSmoothCutoff (d := d) N) :=
  (sourceUnitBump d).contDiff.comp ((sourceCutoffScale N • ContinuousLinearMap.id ℝ (Space d)).contDiff)

theorem sourceSmoothCutoff_compact {d : ℕ} (N : ℕ) : HasCompactSupport (sourceSmoothCutoff (d := d) N) := by
  apply (isCompact_closedBall (0 : Space d) (2*((N:ℝ)+1))).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra! hnot
  apply hx
  unfold sourceSmoothCutoff
  apply (sourceUnitBump d).zero_of_le_dist
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (sourceCutoffScale_pos N).le]
  have hnorm : 2*((N:ℝ)+1) < ‖x‖ := by simpa [Metric.mem_closedBall,dist_zero_right] using hnot
  change 2 ≤ ((N:ℝ)+1)⁻¹ * ‖x‖
  rw [mul_comm,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact hnorm.le

theorem sourceSmoothCutoff_nonneg {d : ℕ} (N : ℕ) (x : Space d) : 0 ≤ sourceSmoothCutoff N x :=
  (sourceUnitBump d).nonneg

theorem sourceSmoothCutoff_le_one {d : ℕ} (N : ℕ) (x : Space d) : sourceSmoothCutoff N x ≤ 1 :=
  (sourceUnitBump d).le_one

theorem sourceSmoothCutoff_eventually_one {d : ℕ} (x : Space d) :
    ∀ᶠ N in atTop, sourceSmoothCutoff N x = 1 := by
  have h₀ : Tendsto (fun N => sourceCutoffScale N * ‖x‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using sourceCutoffScale_tendsto.mul_const ‖x‖
  have ht := h₀.eventually_lt_const (show 0 < (1:ℝ) by norm_num)
  filter_upwards [ht] with N hN
  apply (sourceUnitBump d).one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (sourceCutoffScale_pos N).le]
  exact hN.le

private theorem sourceFluxTestGradient_comp_smul {d : ℕ} (f : Space d → ℝ) (hf : Differentiable ℝ f)
    (t : ℝ) (i : Fin d) (x : Space d) : sourceFluxTestGradient (fun y => f (t • y)) i x =
      t * sourceFluxTestGradient f i (t • x) := by
  let T : Space d →L[ℝ] Space d := t • ContinuousLinearMap.id ℝ (Space d)
  have h := (hf (T x)).hasFDerivAt.comp x T.hasFDerivAt
  unfold sourceFluxTestGradient
  rw [show fderiv ℝ (fun y => f (t • y)) x = (fderiv ℝ f (T x)).comp T from h.fderiv]
  simp [T]

theorem sourceSmoothCutoff_gradient_bound {d : ℕ} : ∃ C : ℝ, 0 ≤ C ∧
    ∀ N i (x : Space d), |sourceFluxTestGradient (sourceSmoothCutoff N) i x| ≤ C*sourceCutoffScale N := by
  let f : Space d → ℝ := sourceUnitBump d
  obtain ⟨T⟩ := exists_sourceCompactFluxBounds f (sourceUnitBump d).contDiff (sourceUnitBump d).hasCompactSupport
  refine ⟨T.B₁,T.hB₁,fun N i x => ?_⟩
  unfold sourceSmoothCutoff
  rw [sourceFluxTestGradient_comp_smul f (((sourceUnitBump d).contDiff (n := 1)).differentiable one_ne_zero),abs_mul,
    abs_of_nonneg (sourceCutoffScale_pos N).le,mul_comm T.B₁]
  exact mul_le_mul_of_nonneg_left (by simpa using T.hψBound i (sourceCutoffScale N • x)) (sourceCutoffScale_pos N).le

theorem sourceSmoothCutoff_hessian_bound {d : ℕ} : ∃ C : ℝ, 0 ≤ C ∧
    ∀ N i j (x : Space d), |sourceFluxTestHessian (sourceSmoothCutoff N) i j x| ≤ C*(sourceCutoffScale N)^2 := by
  let f : Space d → ℝ := sourceUnitBump d
  obtain ⟨T⟩ := exists_sourceCompactFluxBounds f (sourceUnitBump d).contDiff (sourceUnitBump d).hasCompactSupport
  refine ⟨T.B₂,T.hB₂,fun N i j x => ?_⟩
  let t := sourceCutoffScale N
  have h₁ : sourceFluxTestGradient (sourceSmoothCutoff N) i =
      fun x => t * sourceFluxTestGradient f i (t • x) :=
    funext (sourceFluxTestGradient_comp_smul f (((sourceUnitBump d).contDiff (n := 1)).differentiable one_ne_zero) t i)
  have hF : Differentiable ℝ (fun y => sourceFluxTestGradient f i (t • y)) :=
    ((contDiff_sourceFluxTestGradient f (sourceUnitBump d).contDiff i).comp
      ((t • ContinuousLinearMap.id ℝ (Space d)).contDiff)).differentiable (by simp)
  unfold sourceFluxTestHessian
  rw [h₁,fderiv_const_mul (hF x)]
  change |t * sourceFluxTestGradient (fun y => sourceFluxTestGradient f i (t • y)) j x| ≤ _
  rw [sourceFluxTestGradient_comp_smul _ ((contDiff_sourceFluxTestGradient f (sourceUnitBump d).contDiff i).differentiable (by simp)),
    ← mul_assoc,← pow_two,abs_mul,abs_of_nonneg (sq_nonneg t),mul_comm T.B₂]
  exact mul_le_mul_of_nonneg_left (by simpa [sourceFluxTestHessian,sourceFluxTestGradient] using T.hessianBound i j (t • x)) (sq_nonneg t)

end LorentzMirror.Homogenization
