import LorentzMirror.Homogenization.SignedErgodicity.LatticeHilbertAverage
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

open Moments.CutVolume

variable {α : Type*} [MeasurableSpace α] {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]

noncomputable def latticeMeasureAverage (T : Site d → α → α)
    (S : Finset (Site d)) (f : α → ℝ) (x : α) : ℝ :=
  ((S.card : ℝ)⁻¹) * ∑ q ∈ S, f (T q x)

private theorem integrable_latticeMeasureAverage (T : Site d → α → α)
    (hT : ∀ q, MeasurePreserving (T q) μ μ) (S : Finset (Site d)) {f : α → ℝ}
    (hf : Integrable f μ) : Integrable (latticeMeasureAverage T S f) μ :=
  (integrable_finsetSum _ (fun q _ => (hT q).integrable_comp_of_integrable hf)).const_mul _

private theorem latticeMeasureAverage_integral (T : Site d → α → α)
    (hT : ∀ q, MeasurePreserving (T q) μ μ) (S : Finset (Site d)) (hS : S.Nonempty)
    {f : α → ℝ} (hf : Integrable f μ) :
    (∫ x, latticeMeasureAverage T S f x ∂μ) = ∫ x, f x ∂μ := by
  unfold latticeMeasureAverage
  have hi (q : Site d) : Integrable (fun z => f (T q z)) μ :=
    (hT q).integrable_comp_of_integrable hf
  rw [integral_const_mul,integral_finsetSum _ (fun q _ => hi q)]
  have he (q : Site d) : (∫ x, f (T q x) ∂μ) = ∫ x, f x ∂μ := by
    have hfm : AEStronglyMeasurable f (μ.map (T q)) := by
      rw [(hT q).map_eq]
      exact hf.aestronglyMeasurable
    rw [← integral_map (hT q).measurable.aemeasurable hfm,(hT q).map_eq]
  simp_rw [he,Finset.sum_const,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hS)).ne',one_mul]

private theorem integral_abs_Lp2_le_norm (g : Lp ℝ 2 μ) :
    (∫ z, |g z| ∂μ) ≤ ‖g‖ := by
  simp only [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable g),←
    eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable g),Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top g).ne
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

/-- Square-integrable observables converge to their mean in
quadratic block average, and hence also in mean absolute error. -/
theorem tendsto_latticeMeasureAverage_L2
    (T : Site d → α → α) (hT : ∀ q, MeasurePreserving (T q) μ μ)
    (hadd : ∀ q r x, T r (T q x) = T (q+r) x)
    (herg : ∀ E : Set α, MeasurableSet E → (∀ q, T q ⁻¹' E =ᵐ[μ] E) →
      ((∀ᵐ x ∂μ, x ∈ E) ∨ (∀ᵐ x ∂μ, x ∉ E)))
    (corner : ℕ → Site d) (f : α → ℝ) (hf : MemLp f 2 μ) :
    Tendsto (fun k => eLpNorm (fun x => latticeMeasureAverage T
      (cellSites (corner (k+1)) (k+1)) f x-∫ y, f y ∂μ) 2 μ) atTop (𝓝 0) := by
  let g : Lp ℝ 2 μ := hf.toLp f
  let L (q : Site d) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℝ (T q) (hT q)
  have hL (q r : Site d) (v : Lp ℝ 2 μ) : L q (L r v) = L (r+q) v := by
    have he : T r ∘ T q = T (r+q) := funext fun x => by rw [Function.comp_apply,hadd,add_comm]
    change Lp.compMeasurePreserving (T q) (hT q) (Lp.compMeasurePreserving (T r) (hT r) v) = _
    rw [← Lp.compMeasurePreserving_comp_apply]
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving v ((hT r).comp (hT q))).trans
      ((congrArg (fun t => v ∘ t) he).eventuallyEq.trans
        (Lp.coeFn_compMeasurePreserving v (hT (r+q))).symm)
  obtain ⟨w,hw,ht⟩ := tendsto_latticeLinearAverage_to_fixed L hL corner g
  let w' := (Lp.aestronglyMeasurable w).mk w
  have hwm : Measurable w' := (Lp.aestronglyMeasurable w).stronglyMeasurable_mk.measurable
  have he : (w : α → ℝ) =ᵐ[μ] w' := (Lp.aestronglyMeasurable w).ae_eq_mk
  have hfix (q) : w' ∘ T q =ᵐ[μ] w' := by
    have hq := Lp.coeFn_compMeasurePreserving w (hT q)
    change (L q w : α → ℝ) =ᵐ[μ] _ at hq
    rw [hw q] at hq
    have hc : (fun z => w (T q z)) =ᵐ[μ] w' ∘ T q :=
      (hT q).quasiMeasurePreserving.ae he
    exact hc.symm.trans (hq.symm.trans he)
  obtain ⟨c,hc₀⟩ := exists_eventuallyEq_const_of_forall_separating (l := ae μ) MeasurableSet
    (f := w') (fun E hE => herg (w' ⁻¹' E) (hwm hE) (fun q =>
      (hfix q).mono fun z hz => congrArg (fun x => x ∈ E) hz))
  have hc : (w : α → ℝ) =ᵐ[μ] fun _ => c := he.trans hc₀
  let A (k : ℕ) := latticeLinearAverage L (cellSites (corner (k+1)) (k+1)) g
  have hA (k : ℕ) : (A k : α → ℝ) =ᵐ[μ]
      latticeMeasureAverage T (cellSites (corner (k+1)) (k+1)) f := by
    dsimp only [A]
    rw [latticeLinearAverage_apply]
    refine (Lp.coeFn_smul _ _).trans ?_
    have hsum := Lp.coeFn_finsetSum (cellSites (corner (k+1)) (k+1)) (fun q => L q g)
    have hcoef (q : Site d) : (L q g : α → ℝ) =ᵐ[μ] fun z => f (T q z) :=
      (Lp.coeFn_compMeasurePreserving g (hT q)).trans
        ((hT q).quasiMeasurePreserving.ae hf.coeFn_toLp)
    filter_upwards [hsum.trans (eventuallyEq_sum fun q _ => hcoef q)] with z hz
    simp only [Finset.sum_apply] at hz
    simp only [Pi.smul_apply,smul_eq_mul,latticeMeasureAverage,hz]
  have hx (k : ℕ) : ((A k-w : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ]
      fun z => latticeMeasureAverage T (cellSites (corner (k+1)) (k+1)) f z-c :=
    (Lp.coeFn_sub _ _).trans ((hA k).sub hc)
  have hnorm : Tendsto (fun k => ‖A k-w‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (ht.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => w) atTop (𝓝 w))).norm
  have hfi : Integrable f μ := hf.integrable one_le_two
  have hmean (k : ℕ) : |(∫ z, f z ∂μ)-c| ≤ ‖A k-w‖ := by
    let S := cellSites (corner (k+1)) (k+1)
    have hne : S.Nonempty := by
      refine ⟨corner (k+1),Retention.mem_cellSites_iff_coordinates.mpr (fun i => ?_)⟩
      simp
    have hcInt : (∫ _z : α, c ∂μ) = c := by simp
    rw [← latticeMeasureAverage_integral μ T hT S hne hfi,← hcInt]
    rw [← integral_sub (integrable_latticeMeasureAverage μ T hT S hfi) (integrable_const c),
      ← integral_congr_ae (hx k),← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (by simpa only [Real.norm_eq_abs] using integral_abs_Lp2_le_norm μ (A k-w))
  have hzero : |(∫ z, f z ∂μ)-c| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm hmean
  have heq : (∫ z, f z ∂μ) = c := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))
  have hen : Tendsto (fun k => ‖A k-w‖ₑ) atTop (𝓝 0) := by
    simpa only [Function.comp_def,enorm_zero,sub_self] using
      (continuous_enorm.tendsto (w-w)).comp
        (ht.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => w) atTop (𝓝 w)))
  rw [heq]
  apply hen.congr
  intro k
  rw [Lp.enorm_def]
  exact eLpNorm_congr_ae (hx k)

private theorem latticeMeasureAverage_abs_pointwise
    (T : Site d → α → α) (S : Finset (Site d)) (f : α → ℝ) (x : α) :
    |latticeMeasureAverage T S f x| ≤ latticeMeasureAverage T S (fun z => |f z|) x := by
  unfold latticeMeasureAverage
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The same averages converge in mean absolute error for every
integrable real observable. Simple-function approximation is uniform
in the observation window because the averages are contractions. -/
theorem tendsto_latticeMeasureAverage_L1
    (T : Site d → α → α) (hT : ∀ q, MeasurePreserving (T q) μ μ)
    (hadd : ∀ q r x, T r (T q x) = T (q+r) x)
    (herg : ∀ E : Set α, MeasurableSet E → (∀ q, T q ⁻¹' E =ᵐ[μ] E) →
      ((∀ᵐ x ∂μ, x ∈ E) ∨ (∀ᵐ x ∂μ, x ∉ E)))
    (corner : ℕ → Site d) (f : α → ℝ) (hf : Integrable f μ) :
    Tendsto (fun k => ∫ z, |latticeMeasureAverage T (cellSites (corner (k+1)) (k+1)) f z -
      ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0) := by
  let S (k : ℕ) := cellSites (corner (k+1)) (k+1)
  have hS (k : ℕ) : (S k).Nonempty := by
    refine ⟨corner (k+1),Retention.mem_cellSites_iff_coordinates.mpr (fun i => ?_)⟩
    simp
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨g,hg,_⟩ := (memLp_one_iff_integrable.mpr hf).exists_simpleFunc_eLpNorm_sub_lt
    (by norm_num : (1 : ℝ≥0∞) ≠ ∞) (ENNReal.ofReal_pos.mpr (show 0 < ε/4 by positivity)).ne'
  have hgi : Integrable (g : α → ℝ) μ := (g.memLp_of_isFiniteMeasure 1 μ).integrable le_rfl
  let e (z : α) := f z-g z
  have hei : Integrable e μ := hf.sub hgi
  have hsmall : (∫ z, |e z| ∂μ) ≤ ε/4 := by
    simp only [← Real.norm_eq_abs]
    rw [integral_norm_eq_lintegral_enorm hei.aestronglyMeasurable,←
      eLpNorm_one_eq_lintegral_enorm hei.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg.le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hdecay := tendsto_latticeMeasureAverage_L2 μ T hT hadd herg corner
    (g : α → ℝ) (g.memLp_of_isFiniteMeasure 2 μ)
  have hdecay' := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp hdecay
  simp only [ENNReal.toReal_zero] at hdecay'
  obtain ⟨k,hk⟩ := Metric.tendsto_atTop.mp hdecay' (ε/2) (by positivity)
  refine ⟨k,fun j hj => ?_⟩
  let gf (z : α) := latticeMeasureAverage T (S j) (g : α → ℝ) z-∫ y, g y ∂μ
  have hgf : Integrable gf μ :=
    (integrable_latticeMeasureAverage μ T hT (S j) hgi).sub (integrable_const _)
  have hgsmall : (∫ z, |gf z| ∂μ) < ε/2 := by
    have h := hk j hj
    simp only [Real.dist_eq,sub_zero,Function.comp_def,abs_of_nonneg ENNReal.toReal_nonneg] at h
    simp only [← Real.norm_eq_abs]
    rw [integral_norm_eq_lintegral_enorm hgf.aestronglyMeasurable,←
      eLpNorm_one_eq_lintegral_enorm hgf.aestronglyMeasurable]
    exact (ENNReal.toReal_mono (by
      have hmem : MemLp gf 2 μ :=
        ((memLp_finsetSum _ fun q _ => (g.memLp_of_isFiniteMeasure 2 μ).comp_measurePreserving (hT q)).const_mul _).sub
          (memLp_const _)
      exact hmem.eLpNorm_ne_top)
      (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)).trans_lt h
  have hePlus (z : α) :
      latticeMeasureAverage T (S j) f z =
        latticeMeasureAverage T (S j) (g : α → ℝ) z + latticeMeasureAverage T (S j) e z := by
    unfold latticeMeasureAverage
    simp_rw [e,Finset.sum_sub_distrib]
    ring
  have hmean : (∫ z, f z ∂μ) = (∫ z, g z ∂μ)+(∫ z, e z ∂μ) := by
    rw [integral_sub hf hgi]
    ring
  have hpoint (z : α) :
      |latticeMeasureAverage T (S j) f z-∫ y, f y ∂μ| ≤
        |gf z|+latticeMeasureAverage T (S j) (fun z => |e z|) z+(∫ z, |e z| ∂μ) := by
    rw [hePlus,hmean]
    rw [show latticeMeasureAverage T (S j) (g : α → ℝ) z + latticeMeasureAverage T (S j) e z -
      ((∫ z, g z ∂μ)+(∫ z, e z ∂μ)) =
      gf z+(latticeMeasureAverage T (S j) e z-∫ y, e y ∂μ) by dsimp [gf]; ring]
    have heBound := latticeMeasureAverage_abs_pointwise T (S j) e z
    have hnorm := norm_integral_le_integral_norm (μ := μ) e
    simp only [Real.norm_eq_abs] at hnorm
    exact (abs_add_le _ _).trans (by linarith only [abs_sub (latticeMeasureAverage T (S j) e z) (∫ y, e y ∂μ),
      heBound,hnorm])
  have heAbs : Integrable (fun z => |e z|) μ := hei.abs
  have hEa := integrable_latticeMeasureAverage μ T hT (S j) heAbs
  have hh := integral_mono_of_nonneg (Eventually.of_forall (fun _ => abs_nonneg _))
    ((hgf.abs.add hEa).add (integrable_const _)) (Eventually.of_forall hpoint)
  simp only [Pi.add_apply] at hh
  let F (z : α) := |gf z|+latticeMeasureAverage T (S j) (fun z => |e z|) z
  have hFi : Integrable F μ := hgf.abs.add hEa
  change _ ≤ ∫ z, F z+(∫ y, |e y| ∂μ) ∂μ at hh
  rw [integral_add hFi (integrable_const _)] at hh
  unfold F at hh
  rw [integral_add hgf.abs hEa,
    latticeMeasureAverage_integral μ T hT (S j) (hS j) heAbs,
    integral_const,probReal_univ,one_smul] at hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  linarith only [hh,hgsmall,hsmall]

end LorentzMirror.Homogenization
