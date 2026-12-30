import LorentzMirror.Foundation.BrownianMarginals
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal Topology ProbabilityTheory

namespace LorentzMirror

namespace BrownianDyadic

private theorem projective_map_increments {I : Finset ℝ≥0} {n : ℕ}
    (f : Fin (n + 1) → I) (hf : Monotone fun i => (f i : ℝ≥0)) :
    (BrownianReal.projectiveFamily I).map
        (fun x : I → ℝ => fun i : Fin n => x (f i.succ) - x (f i.castSucc)) =
      Measure.pi (fun i : Fin n => gaussianReal 0 (nndist (f i.succ : ℝ≥0) (f i.castSucc))) := by
  let D (i : Fin n) (x : I → ℝ) := x (f i.succ) - x (f i.castSucc)
  let L : (I → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin n =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) (f i.succ)) -
        ContinuousLinearMap.proj (f i.castSucc)
  have hG : HasGaussianLaw (fun x i => D i x) (BrownianReal.projectiveFamily I) :=
    (IsGaussian.hasGaussianLaw_id (μ := BrownianReal.projectiveFamily I)).map_fun L
  have hi : iIndepFun D (BrownianReal.projectiveFamily I) := by
    apply hG.iIndepFun_of_covariance_eq_zero
    intro i j hne
    wlog hlt : i < j generalizing i j
    · rw [covariance_comm]
      exact this j i hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
    have h₁ : i.succ ≤ j.succ := Fin.succ_le_succ_iff.mpr hlt.le
    have h₂ : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact Nat.succ_le_of_lt hlt
    have h₃ : i.castSucc ≤ j.succ := by
      change i.val ≤ j.val + 1
      exact (show i.val ≤ j.val from hlt.le).trans (Nat.le_succ _)
    have h₄ : i.castSucc ≤ j.castSucc := hlt.le
    simp only [D]
    rw [covariance_fun_sub_fun_sub]
    · simp only [BrownianReal.covariance_eval_projectiveFamily,
        min_eq_left (hf h₁), min_eq_left (hf h₂), min_eq_left (hf h₃), min_eq_left (hf h₄)]
      ring
    all_goals exact (IsGaussian.hasGaussianLaw_id.eval _).memLp_two
  have hm (i : Fin n) : Measurable (D i) := (measurable_pi_apply _).sub (measurable_pi_apply _)
  change (BrownianReal.projectiveFamily I).map (fun x i => D i x) = _
  rw [hi.map_fun_eq_pi_map (fun i => (hm i).aemeasurable)]
  refine congrArg Measure.pi (funext fun i => ?_)
  exact (BrownianReal.measurePreserving_eval_sub_eval_projectiveFamily
    I (f i.succ) (f i.castSucc)).map_eq

theorem continuousLaw_map_dyadic_increments (m n : ℕ) (j : Fin (n + 1) → ℕ)
    (hj : Monotone j) :
    continuousLaw.map (fun w : C(ℝ≥0, ℝ) => fun i : Fin n =>
        w (time m (j i.succ)) - w (time m (j i.castSucc))) =
      Measure.pi (fun i : Fin n => gaussianReal 0
        (nndist (time m (j i.succ)) (time m (j i.castSucc)))) := by
  let q (i : Fin (n + 1)) := Nat.pair m (j i)
  let N := Finset.univ.sup q
  have hq (i : Fin (n + 1)) : q i ≤ N := Finset.le_sup (Finset.mem_univ i)
  let f (i : Fin (n + 1)) : BrownianSkeleton.times clock N :=
    ⟨clock (q i), Finset.mem_image_of_mem _ (mem_Iic.2 (hq i))⟩
  have hf : Monotone fun i => (f i : ℝ≥0) := by
    intro i k hik
    change clock (Nat.pair m (j i)) ≤ clock (Nat.pair m (j k))
    simp only [clock_pair, time]
    exact mul_le_mul_left (Nat.cast_le (α := ℝ≥0).mpr (hj hik)) _
  let D (x : Fin (n + 1) → ℝ) (i : Fin n) := x i.succ - x i.castSucc
  have hm : Measurable D := measurable_pi_iff.2 fun _ =>
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  let evals (w : C(ℝ≥0, ℝ)) (i : Fin (n + 1)) := w (time m (j i))
  have hme : Measurable evals := measurable_pi_iff.2 fun _ => ContinuousMap.measurable_eval _
  have hcmp : evals ∘ continuousPath =ᵐ[law] (fun x i => x (q i)) :=
    ae_continuousPath_time.mono fun x hx => funext fun i => hx m (j i)
  change continuousLaw.map (D ∘ evals) = _
  rw [← Measure.map_map hm hme, continuousLaw, Measure.map_map hme measurable_continuousPath,
    Measure.map_congr hcmp]
  change ((BrownianSkeleton.law clock).map (fun x i => x (q i))).map D = _
  rw [BrownianSkeleton.law_map_tuple clock q N hq, Measure.map_map hm
    (measurable_pi_iff.2 fun _ => measurable_pi_apply _)]
  have h := projective_map_increments f hf
  simpa only [D, Function.comp_def, f, q, clock_pair] using h

private theorem map_scaled_independent_normals {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map
      (fun x i => Real.sqrt (v i : ℝ) * x i) = Measure.pi fun i => gaussianReal 0 (v i) := by
  rw [← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi,
    Measure.infinitePi_map_pi _ (fun _ => by fun_prop)]
  simp only [gaussianReal_zero_map_sqrt]

theorem continuousLaw_map_increments {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) :
    continuousLaw.map (fun w : C(ℝ≥0, ℝ) => fun i : Fin n =>
      w (t i.succ) - w (t i.castSucc)) =
        Measure.pi (fun i => gaussianReal 0 (nndist (t i.succ) (t i.castSucc))) := by
  let X (k : ℕ) (w : C(ℝ≥0, ℝ)) (i : Fin n) :=
    w (approximateTime k (t i.succ)) - w (approximateTime k (t i.castSucc))
  let Z (w : C(ℝ≥0, ℝ)) (i : Fin n) := w (t i.succ) - w (t i.castSucc)
  let v (k : ℕ) (i : Fin n) :=
    nndist (approximateTime k (t i.succ)) (approximateTime k (t i.castSucc))
  let V (i : Fin n) := nndist (t i.succ) (t i.castSucc)
  let G := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have hm (k : ℕ) : Measurable (X k) := measurable_pi_iff.2 fun _ =>
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hZ : Measurable Z := measurable_pi_iff.2 fun _ =>
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hlim : TendstoInDistribution X atTop Z (fun _ => continuousLaw) continuousLaw := by
    refine tendstoInDistribution_of_ae_tendsto (fun k => (hm k).aemeasurable) hZ.aemeasurable
      (ae_of_all _ fun w => tendsto_pi_nhds.2 fun i => ?_)
    exact ((w.continuous.tendsto _).comp (tendsto_approximateTime _)).sub
      ((w.continuous.tendsto _).comp (tendsto_approximateTime _))
  let scale (a : Fin n → ℝ≥0) (y : Fin n → ℝ) (i : Fin n) := Real.sqrt (a i : ℝ) * y i
  have hscale (a : Fin n → ℝ≥0) : Measurable (scale a) :=
    measurable_pi_iff.2 fun _ => measurable_const.mul (measurable_pi_apply _)
  have hG : TendstoInDistribution (fun k => scale (v k)) atTop (scale V) (fun _ => G) G := by
    refine tendstoInDistribution_of_ae_tendsto (fun k => (hscale (v k)).aemeasurable)
      (hscale V).aemeasurable (ae_of_all _ fun y => tendsto_pi_nhds.2 fun i => ?_)
    have hv : Tendsto (fun k => v k i) atTop (𝓝 (V i)) :=
      (tendsto_approximateTime _).nndist (tendsto_approximateTime _)
    exact ((Real.continuous_sqrt.tendsto _).comp (NNReal.tendsto_coe.2 hv)).mul_const (y i)
  have he (k : ℕ) : continuousLaw.map (X k) = G.map (scale (v k)) := by
    rw [map_scaled_independent_normals]
    apply continuousLaw_map_dyadic_increments k n (fun i => floorIndex k (t i))
    intro i j hij
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (ht hij)) (by positivity))
  have hlim' : TendstoInDistribution X atTop (scale V) (fun _ => continuousLaw) G := by
    refine ⟨fun k => (hm k).aemeasurable, hG.aemeasurable_limit, ?_⟩
    simpa only [← he] using hG.tendsto
  exact (tendstoInDistribution_unique X hlim hlim').trans (map_scaled_independent_normals V)

theorem continuousLaw_starts_zero : ∀ᵐ w ∂continuousLaw, w 0 = 0 := by
  have hm : Measurable (fun w : C(ℝ≥0, ℝ) => w 0) := ContinuousMap.measurable_eval 0
  have h := continuousLaw_map_dyadic_eval 0 0
  simp [time, gaussianReal_zero_var] at h
  apply ae_of_ae_map (p := fun y : ℝ => y = 0) (μ := continuousLaw) hm.aemeasurable
  rw [h]
  simp

theorem continuousLaw_isBrownianReal :
    IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) => w t) continuousLaw := by
  have hI : HasIndepIncrements (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) => w t)
      continuousLaw := by
    intro n t ht
    have hm (i : Fin n) : Measurable (fun w : C(ℝ≥0, ℝ) => w (t i.succ) - w (t i.castSucc)) :=
      (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
    refine (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).2 ?_
    simp_rw [continuousLaw_map_increment]
    exact continuousLaw_map_increments t ht
  have hL (t : ℝ≥0) : HasLaw (fun w : C(ℝ≥0, ℝ) => w t) (gaussianReal 0 t) continuousLaw := by
    refine ⟨(ContinuousMap.measurable_eval _).aemeasurable, ?_⟩
    have he : (fun w : C(ℝ≥0, ℝ) => w t) =ᵐ[continuousLaw] (fun w => w t - w 0) :=
      continuousLaw_starts_zero.mono fun w hw => by simp [hw]
    rw [Measure.map_congr he, continuousLaw_map_increment]
    congr 1
    exact Subtype.ext (by simp)
  exact ⟨hI.isPreBrownianReal_of_hasLaw hL, ae_of_all _ ContinuousMap.continuous⟩

end BrownianDyadic

end LorentzMirror
