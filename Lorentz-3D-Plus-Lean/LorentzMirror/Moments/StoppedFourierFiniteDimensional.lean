import LorentzMirror.Moments.StoppedFourierIdentification
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Integration

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal BigOperators RealInnerProductSpace Matrix

namespace LorentzMirror.Moments

variable {d : ℕ} {ι : Type*} {l : Filter ι}

/-- Fourier modes of the increments on an ordered physical time grid. -/
theorem incrementGrid_fourier_of_stoppedFourier [l.NeBot] (p : ℝ) (hd : 0 < d) (v : ℝ) (hv : 0 ≤ v)
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0)
    (hstop : PhysicalStoppedFourier p hd v)
    (j : ι → ℕ) (hj : Tendsto j l atTop) (μ : ProbabilityMeasure (Path d))
    (hμ : Tendsto (fun k => fixedEscapePathLaw p hd hA (j k)) l (𝓝 μ))
    (m : ℕ) (t : Fin (m+1) → ℝ≥0) (ht : Monotone t) (hzero : t 0 = 0)
    (ξ : Fin m → Space d) :
    (∫ w, historyPhase t ξ w ∂(μ : Measure (Path d))) =
      ∏ i, (↑(Real.exp (-(v*‖ξ i‖^2/2) *
        ((t i.succ : ℝ) - t i.castSucc))) : ℂ) := by
  induction m with
  | zero => simp [historyPhase]
  | succ m ih =>
    let u : Fin (m+1) → ℝ≥0 := t ∘ Fin.castSucc
    let η : Fin m → Space d := ξ ∘ Fin.castSucc
    let ζ := ξ (Fin.last m)
    let r := t (Fin.last (m+1)) - u (Fin.last m)
    have hu : Monotone u := fun a b hab => ht (show a.castSucc ≤ b.castSucc from hab)
    have hlast : u (Fin.last m) ≤ t (Fin.last (m+1)) := ht (Fin.le_last _)
    have hr : u (Fin.last m)+r = t (Fin.last (m+1)) := by
      dsimp [r]
      exact add_tsub_cancel_of_le hlast
    have he (w : Path d) : historyPhase t ξ w =
        historyPhase u η w *
          spatialPhase ζ (w (u (Fin.last m)+r) - w (u (Fin.last m))) := by
      rw [hr]
      simp only [historyPhase, Fin.prod_univ_castSucc, u, η, ζ, Function.comp_apply,
        Fin.castSucc_succ, Fin.succ_last]
    simp_rw [he]
    rw [deterministicHistory_of_stoppedFourier p hd v hv hA hstop j hj μ hμ
      u hu (by simpa [u] using hzero) η ζ r,
      ih u hu (by simpa [u] using hzero) η,
      Fin.prod_univ_castSucc]
    have hrReal : (r : ℝ) = (t (Fin.last (m+1)) : ℝ) - u (Fin.last m) :=
      NNReal.coe_sub hlast
    rw [hrReal]
    simp only [u, η, ζ, Function.comp_apply, Fin.castSucc_succ, Fin.succ_last]
    exact mul_comm _ _

/-- Increment vector associated to an ordered grid. -/
def gridIncrements {m : ℕ} (t : Fin (m+1) → ℝ≥0) (w : Path d) : Fin m → Space d :=
  fun i => w (t i.succ) - w (t i.castSucc)

theorem continuous_gridIncrements {m : ℕ} (t : Fin (m+1) → ℝ≥0) :
    Continuous (gridIncrements (d := d) t) :=
  continuous_pi fun i => (continuous_eval_const _).sub (continuous_eval_const _)

private theorem measure_map_gridIncrements_ext {m : ℕ} (t : Fin (m+1) → ℝ≥0)
    (μ ν : ProbabilityMeasure (Path d))
    (h : ∀ ξ : Fin m → Space d, (∫ w, historyPhase t ξ w ∂(μ : Measure (Path d))) =
      ∫ w, historyPhase t ξ w ∂(ν : Measure (Path d))) :
    (μ : Measure (Path d)).map (gridIncrements t) =
      (ν : Measure (Path d)).map (gridIncrements t) := by
  classical
  let F := gridIncrements (d := d) t
  have hf : Measurable F := (continuous_gridIncrements t).measurable
  haveI : IsFiniteMeasure ((μ : Measure (Path d)).map F) := Measure.isFiniteMeasure_map _ _
  haveI : IsFiniteMeasure ((ν : Measure (Path d)).map F) := Measure.isFiniteMeasure_map _ _
  apply Measure.ext_of_charFunDual
  funext L
  let ξ (i : Fin m) : Space d :=
    (InnerProductSpace.toDual ℝ (Space d)).symm (L.comp (.single ℝ (fun _ : Fin m => Space d) i))
  have he (w : Path d) : Complex.exp (↑(L (F w)) * Complex.I) = historyPhase t ξ w := by
    have hl (i : Fin m) : ⟪ξ i, F w i⟫ =
        (L.comp (.single ℝ (fun _ : Fin m => Space d) i)) (F w i) := by
      change (InnerProductSpace.toDual ℝ (Space d) (ξ i)) (F w i) = _
      simp only [ξ, LinearIsometryEquiv.apply_symm_apply]
    rw [← L.sum_comp_single]
    simp only [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, historyPhase, spatialPhase]
    apply Finset.prod_congr rfl
    intro i _
    rw [← hl i]
    rfl
  have hemeas : Measurable (fun x => Complex.exp (↑(L x) * Complex.I)) := by fun_prop
  rw [charFunDual_apply, charFunDual_apply, integral_map hf.aemeasurable hemeas.aestronglyMeasurable,
    integral_map hf.aemeasurable hemeas.aestronglyMeasurable]
  simp_rw [he]
  exact h ξ

private theorem scaledGaussian_increment_phase
    (W : ProbabilityMeasure (Path d)) (hW : IsStandardBrownianLaw W)
    (v : ℝ) (hv : 0 ≤ v) {a b : ℝ≥0} (hab : a ≤ b) (ξ : Space d) :
    (∫ w, spatialPhase ξ (Real.sqrt v • (w b - w a)) ∂(W : Measure (Path d))) =
      (↑(Real.exp (-(v*‖ξ‖^2/2)*((b:ℝ)-a))) : ℂ) := by
  let τ : ℝ := (b:ℝ)-a
  let η := Real.sqrt v • ξ
  have hτ : 0 ≤ τ := sub_nonneg.mpr (by exact_mod_cast hab)
  have hS : (τ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hτ
  have he : (∫ w, spatialPhase ξ (Real.sqrt v • (w b - w a)) ∂(W : Measure (Path d))) =
      charFun (multivariateGaussian (0 : Space d) (τ • (1 : Matrix (Fin d) (Fin d) ℝ))) η := by
    rw [← hW.incrementLaw a b hab, charFun_apply, integral_map]
    · apply integral_congr_ae
      apply ae_of_all
      intro w
      simp only [spatialPhase, η, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (w b - w a) ξ]
    · exact ((continuous_eval_const b).sub (continuous_eval_const a)).measurable.aemeasurable
    · fun_prop
  rw [he, charFun_multivariateGaussian hS]
  have hdot : η ⬝ᵥ (τ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ η =
      τ * ‖η‖^2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.real_norm_sq_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hdot, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
    norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hv,
    Complex.ofReal_exp]
  congr 1
  dsimp [τ]
  push_cast
  ring

noncomputable def scaledBrownianPathLaw (W : ProbabilityMeasure (Path d)) (v : ℝ) :
    ProbabilityMeasure (Path d) :=
  W.map (fun w : Path d => Real.sqrt v • w)

set_option maxHeartbeats 180000 in
private theorem scaledBrownian_grid_fourier (W : ProbabilityMeasure (Path d))
    (hW : IsStandardBrownianLaw W) (v : ℝ) (hv : 0 ≤ v)
    {m : ℕ} (t : Fin (m+1) → ℝ≥0) (ht : Monotone t) (ξ : Fin m → Space d) :
    (∫ w, historyPhase t ξ w ∂(scaledBrownianPathLaw W v : Measure (Path d))) =
      ∏ i, (↑(Real.exp (-(v*‖ξ i‖^2/2) *
        ((t i.succ : ℝ) - t i.castSucc))) : ℂ) := by
  have hmap : AEMeasurable (fun w : Path d => Real.sqrt v • w) W := by fun_prop
  rw [scaledBrownianPathLaw, ProbabilityMeasure.toMeasure_map,
    integral_map hmap (continuous_historyPhase _ _).aestronglyMeasurable]
  let X := gridIncrements (d := d) t
  have hind : iIndepFun (fun i w => X w i) (W : Measure (Path d)) :=
    hW.independentIncrements m t ht
  have hmeas (i : Fin m) : Measurable (fun w => X w i) :=
    ((continuous_pi_iff.mp (continuous_gridIncrements t)) i).measurable
  simp only [historyPhase, ContinuousMap.smul_apply, ← smul_sub]
  let test (i : Fin m) (x : Space d) := spatialPhase (ξ i) (Real.sqrt v • x)
  let Y (i : Fin m) (w : Path d) := test i (X w i)
  have htest (i : Fin m) : Measurable (test i) :=
    ((continuous_spatialPhase _).comp ((continuous_const (y := Real.sqrt v)).smul continuous_id)).measurable
  have hY : iIndepFun Y (W : Measure (Path d)) := hind.comp test htest
  have hYi (i : Fin m) : AEStronglyMeasurable (Y i) (W : Measure (Path d)) :=
    ((htest i).comp (hmeas i)).aestronglyMeasurable
  change (∫ w, ∏ i, Y i w ∂(W : Measure (Path d))) = _
  rw [hY.integral_fun_prod_eq_prod_integral hYi]
  apply Finset.prod_congr rfl
  intro i _
  exact scaledGaussian_increment_phase W hW v hv (ht (Fin.castSucc_le_succ i)) (ξ i)

/-- Every subsequential limit has the same ordered finite increment law
as the Brownian scaling from the diffusion statement. -/
theorem gridIncrements_law_of_stoppedFourier [l.NeBot] (p : ℝ) (hd : 0 < d) (v : ℝ) (hv : 0 ≤ v)
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0) (hstop : PhysicalStoppedFourier p hd v)
    (j : ι → ℕ) (hj : Tendsto j l atTop) (μ : ProbabilityMeasure (Path d))
    (hμ : Tendsto (fun k => fixedEscapePathLaw p hd hA (j k)) l (𝓝 μ))
    (W : ProbabilityMeasure (Path d)) (hW : IsStandardBrownianLaw W)
    {m : ℕ} (t : Fin (m+1) → ℝ≥0) (ht : Monotone t) (hzero : t 0 = 0) :
    (μ : Measure (Path d)).map (gridIncrements t) =
      (scaledBrownianPathLaw W v : Measure (Path d)).map (gridIncrements t) :=
  measure_map_gridIncrements_ext t μ (scaledBrownianPathLaw W v) fun ξ =>
    (incrementGrid_fourier_of_stoppedFourier p hd v hv hA hstop j hj μ hμ m t ht hzero ξ).trans
      (scaledBrownian_grid_fourier W hW v hv t ht ξ).symm

end LorentzMirror.Moments
