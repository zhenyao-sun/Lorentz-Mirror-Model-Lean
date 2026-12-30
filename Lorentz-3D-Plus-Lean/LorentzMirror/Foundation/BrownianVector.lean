import LorentzMirror.Foundation.BrownianIncrements
import LorentzMirror.Statements

open MeasureTheory ProbabilityTheory
open scoped NNReal Matrix ProbabilityTheory

namespace LorentzMirror

namespace BrownianVector

private theorem continuous_coordinates (d : ℕ) :
    Continuous (WithLp.toLp 2 : (Fin d → ℝ) → Space d) :=
  PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)

/-- Assemble independent coordinate paths in the Euclidean path space used in the target. -/
noncomputable def assemble {d : ℕ} (w : Fin d → C(ℝ≥0, ℝ)) : Path d where
  toFun t := WithLp.toLp 2 (fun i => w i t)
  continuous_toFun := (continuous_coordinates d).comp (continuous_pi fun i => (w i).continuous)

theorem measurable_assemble {d : ℕ} : Measurable (@assemble d) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (continuous_coordinates d).measurable.comp
    (measurable_pi_iff.2 fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))

/-- The product of independent real Brownian path laws, viewed as a Euclidean path law. -/
noncomputable def law (d : ℕ) : ProbabilityMeasure (Path d) :=
  ⟨(Measure.infinitePi (fun _ : Fin d => BrownianDyadic.continuousLaw)).map assemble,
    (Measure.isProbabilityMeasure_map_iff measurable_assemble.aemeasurable).2 inferInstance⟩

theorem startsAtZero (d : ℕ) : ∀ᵐ w ∂(law d : Measure (Path d)), w 0 = 0 := by
  change ∀ᵐ w ∂(Measure.infinitePi (fun _ : Fin d => BrownianDyadic.continuousLaw)).map
    assemble, w 0 = 0
  have hm : MeasurableSet {w : Path d | w 0 = 0} :=
    (ContinuousMap.measurable_eval 0) (measurableSet_singleton _)
  refine (ae_map_iff measurable_assemble.aemeasurable hm).2 ?_
  have h (i : Fin d) : ∀ᵐ w ∂Measure.infinitePi (fun _ : Fin d =>
      BrownianDyadic.continuousLaw), w i 0 = 0 := by
    have hme : Measurable (fun (w : Fin d → C(ℝ≥0, ℝ)) => w i) := measurable_pi_apply i
    apply ae_of_ae_map (p := fun w : C(ℝ≥0, ℝ) => w 0 = 0) hme.aemeasurable
    rw [Measure.infinitePi_map_eval]
    exact BrownianDyadic.continuousLaw_starts_zero
  filter_upwards [ae_all_iff.2 h] with w hw
  ext i
  simpa only [assemble, ContinuousMap.coe_mk, WithLp.ofLp_toLp, PiLp.zero_apply] using hw i

/-- Independent scalar centered normals of variance `v` give the isotropic vector Gaussian. -/
theorem map_pi_gaussianReal (d : ℕ) (v : ℝ≥0) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 v)).map (WithLp.toLp 2) =
      multivariateGaussian (0 : Space d) ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  apply Measure.ext_of_charFun (E := Space d)
  ext t
  have hS : ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul v.property
  rw [charFun_multivariateGaussian hS, charFun_pi]
  simp only [charFun_gaussianReal, ← Complex.exp_sum, inner_zero_right,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  push_cast
  congr 1
  simp only [mul_zero, zero_mul, zero_sub]
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The law of a single vector increment, including zero-length time intervals. -/
theorem map_increment (d : ℕ) (s t : ℝ≥0) :
    (law d : Measure (Path d)).map (fun w => w t - w s) =
      multivariateGaussian (0 : Space d)
        ((↑(nndist t s) : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  change ((Measure.infinitePi (fun _ : Fin d => BrownianDyadic.continuousLaw)).map
    assemble).map (fun w => w t - w s) = _
  have hm : Measurable (fun w : Path d => w t - w s) :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  let D (w : C(ℝ≥0, ℝ)) := w t - w s
  have hD : Measurable D := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  rw [Measure.map_map hm measurable_assemble]
  have he : (fun w : Path d => w t - w s) ∘ assemble =
      (WithLp.toLp 2) ∘ (fun w i => D (w i)) := by
    funext w
    apply PiLp.ext
    intro i
    simp only [Function.comp_apply, PiLp.sub_apply, assemble, ContinuousMap.coe_mk,
      WithLp.ofLp_toLp, D]
  rw [he]
  have hDs : Measurable (fun (w : Fin d → C(ℝ≥0, ℝ)) i => D (w i)) :=
    measurable_pi_iff.2 fun i => hD.comp (measurable_pi_apply i)
  rw [← Measure.map_map (continuous_coordinates d).measurable hDs,
    Measure.infinitePi_map_pi _ (fun _ => hD)]
  simp_rw [D, BrownianDyadic.continuousLaw_map_increment]
  rw [Measure.infinitePi_eq_pi, map_pi_gaussianReal]

private theorem map_transpose {ι κ : Type*} (μ : κ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] :
    (Measure.infinitePi (fun _ : ι => Measure.infinitePi μ)).map
        (fun (x : ι → κ → ℝ) j i => x i j) =
      Measure.infinitePi (fun j => Measure.infinitePi (fun _ : ι => μ j)) := by
  let flatten := (MeasurableEquiv.curry ι κ ℝ).symm
  let swap := MeasurableEquiv.piCongrLeft (fun _ : κ × ι => ℝ) (Equiv.prodComm ι κ)
  let group := MeasurableEquiv.curry κ ι ℝ
  change (Measure.infinitePi (fun _ : ι => Measure.infinitePi μ)).map
    ((group ∘ swap) ∘ flatten) = _
  rw [← Measure.map_map (group.measurable.comp swap.measurable) flatten.measurable,
    ← Measure.map_map group.measurable swap.measurable]
  change (((Measure.infinitePi (fun _ : ι => Measure.infinitePi μ)).map
    (MeasurableEquiv.curry ι κ ℝ).symm).map (MeasurableEquiv.piCongrLeft _ _)).map
      (MeasurableEquiv.curry κ ι ℝ) = _
  rw [Measure.infinitePi_map_curry_symm (fun _ : ι => μ)]
  have hs := Measure.infinitePi_map_piCongrLeft
    (fun q : κ × ι => μ q.1) (Equiv.prodComm ι κ)
  change (Measure.infinitePi (fun q : ι × κ => μ q.2)).map
    (MeasurableEquiv.piCongrLeft (fun _ : κ × ι => ℝ) (Equiv.prodComm ι κ)) =
      Measure.infinitePi (fun q : κ × ι => μ q.1) at hs
  rw [hs, Measure.infinitePi_map_curry (fun j (_ : ι) => μ j)]

/-- All increments on consecutive intervals in a finite ordered time list have the
joint product law, including in dimensions zero and one. -/
theorem map_increments (d : ℕ) {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) :
    (law d : Measure (Path d)).map (fun w (i : Fin n) => w (t i.succ) - w (t i.castSucc)) =
      Measure.pi (fun i : Fin n => multivariateGaussian (0 : Space d)
        ((↑(nndist (t i.succ) (t i.castSucc)) : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  let D (w : C(ℝ≥0, ℝ)) (i : Fin n) := w (t i.succ) - w (t i.castSucc)
  have hD : Measurable D := measurable_pi_iff.2 fun i =>
    (ContinuousMap.measurable_eval (t i.succ)).sub (ContinuousMap.measurable_eval (t i.castSucc))
  have hT : Measurable (fun (x : Fin d → Fin n → ℝ) j i => x i j) :=
    measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun i =>
      (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hL : Measurable (fun (x : Fin n → Fin d → ℝ) i => WithLp.toLp 2 (x i)) :=
    measurable_pi_iff.2 fun i => (continuous_coordinates d).measurable.comp (measurable_pi_apply i)
  have hX : Measurable (fun (w : Path d) (i : Fin n) => w (t i.succ) - w (t i.castSucc)) :=
    measurable_pi_iff.2 fun i =>
      (ContinuousMap.measurable_eval (t i.succ)).sub (ContinuousMap.measurable_eval (t i.castSucc))
  change ((Measure.infinitePi (fun _ : Fin d => BrownianDyadic.continuousLaw)).map
    assemble).map _ = _
  rw [Measure.map_map hX measurable_assemble]
  have hDs : Measurable (fun (w : Fin d → C(ℝ≥0, ℝ)) i => D (w i)) :=
    measurable_pi_iff.2 fun i => hD.comp (measurable_pi_apply i)
  have he : (fun (w : Path d) (i : Fin n) => w (t i.succ) - w (t i.castSucc)) ∘ assemble =
      (((fun (x : Fin n → Fin d → ℝ) i => WithLp.toLp 2 (x i)) ∘
        (fun (x : Fin d → Fin n → ℝ) j i => x i j)) ∘ (fun w i => D (w i))) := by
    funext w i
    apply PiLp.ext
    intro j
    simp only [Function.comp_apply, PiLp.sub_apply, assemble, ContinuousMap.coe_mk,
      WithLp.ofLp_toLp, D]
  rw [he]
  rw [← Measure.map_map (hL.comp hT) hDs, ← Measure.map_map hL hT,
    Measure.infinitePi_map_pi _ (fun _ => hD)]
  simp_rw [D, BrownianDyadic.continuousLaw_map_increments t ht, ← Measure.infinitePi_eq_pi]
  rw [map_transpose, Measure.infinitePi_map_pi _ (fun _ =>
    (continuous_coordinates d).measurable)]
  simp_rw [Measure.infinitePi_eq_pi, map_pi_gaussianReal]

theorem independentIncrements (d : ℕ) :
    HasIndepIncrements (fun (t : ℝ≥0) (w : Path d) => w t) (law d : Measure (Path d)) := by
  intro n t ht
  have hm (i : Fin n) : Measurable (fun w : Path d => w (t i.succ) - w (t i.castSucc)) :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).2 ?_
  simp_rw [map_increment]
  exact map_increments d t ht

/-- Existence for the exact standard Brownian path predicate in the diffusion target. -/
theorem isStandardBrownianLaw (d : ℕ) : IsStandardBrownianLaw (law d) where
  startsAtZero := startsAtZero d
  independentIncrements := independentIncrements d
  incrementLaw s t h := by
    rw [map_increment]
    congr 2
    exact abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))

/-- The exact covariance of Cartesian components of a vector increment. -/
theorem covariance_increment (d : ℕ) (s t : ℝ≥0) (hst : s ≤ t) (i j : Fin d) :
    cov[fun w : Path d => (w t - w s) i, fun w : Path d => (w t - w s) j;
      (law d : Measure (Path d))] = if i = j then (t : ℝ) - (s : ℝ) else 0 := by
  have hm : Measurable (fun w : Path d => w t - w s) :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hi : AEStronglyMeasurable (fun x : Space d => x i)
      ((law d : Measure (Path d)).map (fun w => w t - w s)) := (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).aestronglyMeasurable
  have hj : AEStronglyMeasurable (fun x : Space d => x j)
      ((law d : Measure (Path d)).map (fun w => w t - w s)) := (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).aestronglyMeasurable
  rw [← covariance_map_fun hi hj hm.aemeasurable, (isStandardBrownianLaw d).incrementLaw s t hst]
  have hS : (((t : ℝ) - (s : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sub_nonneg.mpr (NNReal.coe_le_coe.2 hst))
  rw [covariance_eval_multivariateGaussian hS]
  simp [Matrix.one_apply, mul_ite]

end BrownianVector

end LorentzMirror
