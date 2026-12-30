import LorentzMirror.Moments.BrownianTraceFromMoments
import LorentzMirror.Homogenization.PredictionOrderedEnergy
import LorentzMirror.Homogenization.PredictionMidpointMesh
import LorentzMirror.Foundation.Symmetry

open Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology NNReal ENNReal

namespace LorentzMirror.Homogenization

open Moments
noncomputable section
variable {d : ℕ}

private theorem brownianCoordinateSq_integral (W : ProbabilityMeasure (Path d))
    (hW : IsStandardBrownianLaw W) (i : Fin d) (v : ℝ) (hv : 0 ≤ v) :
    (∫ w : Path d, (((Real.sqrt v • w) 1) i)^2 ∂(W : Measure (Path d))) = v := by
  let G := multivariateGaussian (0 : Space d) (1 : Matrix (Fin d) (Fin d) ℝ)
  have hp : MeasurePreserving (fun x : Space d => x i) G (gaussianReal 0 1) := by
    simpa [G,Matrix.one_apply] using
      (measurePreserving_eval_multivariateGaussian (μ := (0 : Space d))
        (S := (1 : Matrix (Fin d) (Fin d) ℝ)) Matrix.PosSemidef.one (i := i))
  have hm : Measurable (fun w : Path d => w 1) := (continuous_eval_const _).measurable
  have hs : Measurable (fun x : ℝ => v*x^2) := by fun_prop
  have he (w : Path d) : (((Real.sqrt v • w) 1) i)^2 = v * (w 1 i)^2 := by
    change (Real.sqrt v * (w 1 i))^2 = _
    rw [mul_pow,Real.sq_sqrt hv]
  simp_rw [he]
  rw [← integral_map hm.aemeasurable (f := fun x : Space d => v*(x i)^2)
    (hs.comp hp.measurable).aestronglyMeasurable,standardBrownian_timeOne_map W hW]
  rw [← integral_map hp.measurable.aemeasurable hs.aestronglyMeasurable,hp.map_eq,integral_const_mul]
  have hval : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    simp only [id] at h
    simpa only [integral_id_gaussianReal,sub_zero,NNReal.coe_one] using h
  rw [hval,mul_one]

/-- Superquadratic endpoint control transfers each physical coordinate
second moment at the same variance as the fixed-direction path limit. -/
theorem fixedDirection_coordinateMoment_tendsto {B b : ℕ}
    (hB : 0 < B) (hb : 1 < b) (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) (hd : 0 < d)
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0)
    (hM : UniformCutMomentEstimate d B b p)
    (W : ProbabilityMeasure (Path d)) (hW : IsStandardBrownianLaw W) {v : ℝ} (hv : 0 ≤ v)
    (hpath : letI := escapeLaw_isProbability p hd hA
      TendstoInDistribution (interpolatedPath p hd) atTop
        (fun w : Path d => Real.sqrt v • w) (fun _ => escapeLaw p hd) (W : Measure (Path d)))
    (i : Fin d) :
    Tendsto (fun N => ∫ ω, (interpolatedPath p hd N ω 1 i)^2 ∂escapeLaw p hd) atTop (𝓝 v) := by
  letI := escapeLaw_isProbability p hd hA
  let X (N : ℕ) (ω : Environment d) := interpolatedPath p hd N ω 1 i
  let Y (w : Path d) := ((Real.sqrt v • w) 1) i
  have hc : Continuous (fun w : Path d => w 1 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp (continuous_eval_const _)
  have hX (N : ℕ) : AEStronglyMeasurable (X N) (escapeLaw p hd) :=
    (hc.measurable.comp (measurable_interpolatedPath p hd N)).aestronglyMeasurable
  have hY : AEStronglyMeasurable Y (W : Measure (Path d)) :=
    by
      have hscale : Continuous (fun w : Path d => Real.sqrt v • w) :=
        continuous_const_smul (Real.sqrt v)
      exact (hc.comp hscale).aestronglyMeasurable
  have hpower (x : Space d) : ‖x i‖^(41/20 : ℝ) ≤ ‖x‖^(41/20 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) (PiLp.norm_apply_le x i) (by norm_num)
  have hi (N : ℕ) : Integrable (fun ω => ‖X N ω‖^(41/20 : ℝ)) (escapeLaw p hd) :=
    (integrable_interpolated_endpoint p hd N).mono' ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 41/20)).comp_aestronglyMeasurable (hX N).norm)
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hpower _)
  have hiBV : Integrable (fun w : Path d => ‖(Real.sqrt v • w) 1‖^(41/20 : ℝ)) (W : Measure (Path d)) :=
    standardBrownian_scaled_integrable W hW v
  have hiY : Integrable (fun w => ‖Y w‖^(41/20 : ℝ)) (W : Measure (Path d)) :=
    hiBV.mono' ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 41/20)).comp_aestronglyMeasurable hY.norm) (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hpower _)
  obtain ⟨K,hK,hbound⟩ := fixedEndpointMoment_41_20_of_uniformCutMoment hB hb p hp hp₁ hd
    (stationaryEscape_probability_pos p hd hA) hA hM
  let C := max K (∫ w, ‖Y w‖^(41/20 : ℝ) ∂(W : Measure (Path d)))
  have hbX (N : ℕ) : (∫ ω, ‖X N ω‖^(41/20 : ℝ) ∂escapeLaw p hd) ≤ C :=
    ((integral_mono (hi N) (integrable_interpolated_endpoint p hd N) fun _ => hpower _).trans
      (hbound N)).trans (le_max_left _ _)
  have ht := secondMoment_tendsto_of_distribution (hpath.continuous_comp hc)
    (by norm_num : (2:ℝ) < 41/20) (hK.trans (le_max_left _ _)) hX hY hi hiY hbX (le_max_right _ _)
  simpa only [Function.comp_apply,Real.norm_eq_abs,sq_abs,brownianCoordinateSq_integral W hW i v hv] using ht

/-- The fixed-direction midpoint endpoint has the same coordinate
second-moment limit as the continuous vertex interpolation. -/
theorem fixedDirection_midpointCoordinateMoment_tendsto {B b : ℕ}
    (hB : 0 < B) (hb : 1 < b) (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) (hd : 0 < d)
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0) (hM : UniformCutMomentEstimate d B b p)
    (W : ProbabilityMeasure (Path d)) (hW : IsStandardBrownianLaw W) {v : ℝ} (hv : 0 ≤ v)
    (hpath : letI := escapeLaw_isProbability p hd hA
      TendstoInDistribution (interpolatedPath p hd) atTop
        (fun w : Path d => Real.sqrt v • w) (fun _ => escapeLaw p hd) (W : Measure (Path d)))
    (i : Fin d) :
    Tendsto (fun N : ℕ => (p/(N:ℝ)) *
      ∫ ω, midpointCoordinateSq i (root hd) N ω ∂escapeLaw p hd) atTop (𝓝 v) := by
  letI := escapeLaw_isProbability p hd hA
  let X (N : ℕ) (ω : Environment d) := interpolatedPath p hd N ω 1 i
  let Y (w : Path d) := ((Real.sqrt v • w) 1) i
  let Z (N : ℕ) (ω : Environment d) :=
    Real.sqrt (p/(N:ℝ)) * (midpointDisplacement N (fixedRootEmbedding hd ω)) i
  let r := (41/20 : ℝ)
  have hc : Continuous (fun w : Path d => w 1 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp (continuous_eval_const _)
  have hX (N : ℕ) : Measurable (X N) := hc.measurable.comp (measurable_interpolatedPath p hd N)
  have hZ (N : ℕ) : Measurable (Z N) := measurable_const.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.comp
      ((measurable_midpointDisplacement N).comp (measurable_id.prodMk measurable_const)))
  have hY : AEStronglyMeasurable Y (W : Measure (Path d)) :=
    by
      have hscale : Continuous (fun w : Path d => Real.sqrt v • w) :=
        continuous_const_smul (Real.sqrt v)
      exact (hc.comp hscale).aestronglyMeasurable
  have hdiff (N : ℕ) (ω : Environment d) : ‖Z N ω-X N ω‖ ≤ Real.sqrt (p/(N:ℝ)) := by
    let z := fixedRootEmbedding hd ω
    let sc := Real.sqrt (p/(N:ℝ))
    have he : interpolatedPath p hd N ω 1 = sc • stationaryVertex z N := by
      change sc • linearAt (stationaryVertex z) ((N:ℝ≥0)*1) = _
      rw [mul_one,linearAt_natCast]
    unfold Z X
    rw [he]
    change ‖sc * (midpointDisplacement N z) i - sc * stationaryVertex z N i‖ ≤ sc
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _),← mul_one sc]
    refine mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (midpointDisplacement N z - stationaryVertex z N) i).trans ?_)
      (Real.sqrt_nonneg _)
    rw [norm_sub_rev]
    simpa [stationaryVertex, midpointDisplacement, stateAt] using
      norm_vertex_sub_midpoint_increment_le z 0 N
  have hsc : Tendsto (fun N : ℕ => Real.sqrt (p/(N:ℝ))) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ => Real.sqrt (p/(N:ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_div_atTop_nhds_zero_nat p)
    simpa only [Real.sqrt_zero] using h
  have hprob : TendstoInMeasure (escapeLaw p hd) (Z-X) atTop 0 := by
    apply tendstoInMeasure_of_tendsto_ae (fun N => ((hZ N).sub (hX N)).aestronglyMeasurable)
    apply ae_of_all
    intro ω
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsc
      (fun N => norm_nonneg _) (fun N => hdiff N ω)
  have hxdist : TendstoInDistribution X atTop Y (fun _ => escapeLaw p hd) (W : Measure (Path d)) :=
    hpath.continuous_comp hc
  have hdist := tendstoInDistribution_of_tendstoInMeasure_sub Z Y hxdist
    hprob (fun N => (hZ N).aemeasurable)
  obtain ⟨K,hK,hbound⟩ := fixedEndpointMoment_41_20_of_uniformCutMoment hB hb p hp hp₁ hd
    (stationaryEscape_probability_pos p hd hA) hA hM
  have hsc₁ (N : ℕ) : Real.sqrt (p/(N:ℝ)) ≤ 1 := by
    cases N with
    | zero => simp
    | succ n =>
      apply Real.sqrt_le_one.mpr
      exact (div_le_one (by positivity : 0 < ((n+1:ℕ):ℝ))).mpr
        (hp₁.trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)))
  have hpoint (N : ℕ) (ω : Environment d) :
      ‖Z N ω‖^r ≤ (2:ℝ)^r * (1+‖interpolatedPath p hd N ω 1‖^r) := by
    have hZX := (norm_add_le (Z N ω-X N ω) (X N ω))
    rw [sub_add_cancel] at hZX
    have hx : ‖X N ω‖ ≤ ‖interpolatedPath p hd N ω 1‖ := PiLp.norm_apply_le _ _
    have hz := hZX.trans (add_le_add ((hdiff N ω).trans (hsc₁ N)) hx)
    let A := ‖interpolatedPath p hd N ω 1‖
    have hm : 1+A ≤ 2 * max 1 A := by
      linarith [(le_max_left 1 A), (le_max_right 1 A)]
    refine (Real.rpow_le_rpow (norm_nonneg _) (hz.trans hm) (by norm_num [r])).trans ?_
    rw [Real.mul_rpow (by norm_num) (le_trans zero_le_one (le_max_left _ _))]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
    rcases le_total A 1 with h | h
    · rw [max_eq_left h,Real.one_rpow]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [max_eq_right h]
      linarith
  have hiZ (N : ℕ) : Integrable (fun ω => ‖Z N ω‖^r) (escapeLaw p hd) := by
    have h := ((integrable_const (1:ℝ)).add (integrable_interpolated_endpoint p hd N)).const_mul (2^r)
    refine h.mono' ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 41/20)).comp_aestronglyMeasurable (hZ N).aestronglyMeasurable.norm) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hpoint N ω
  have hboundZ (N : ℕ) : (∫ ω, ‖Z N ω‖^r ∂escapeLaw p hd) ≤ 2^r*(1+K) := by
    have H := integral_mono (hiZ N)
      (((integrable_const (1:ℝ)).add (integrable_interpolated_endpoint p hd N)).const_mul (2^r)) (hpoint N)
    change _ ≤ ∫ ω, 2^r*(1+‖interpolatedPath p hd N ω 1‖^r) ∂escapeLaw p hd at H
    rw [integral_const_mul,integral_add (integrable_const _) (integrable_interpolated_endpoint p hd N),
      integral_const] at H
    simp only [probReal_univ,one_smul] at H
    exact H.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hbound N) 1)
      (Real.rpow_nonneg (by norm_num) _))
  have hiY : Integrable (fun w => ‖Y w‖^r) (W : Measure (Path d)) :=
    (standardBrownian_scaled_integrable W hW v).mono' ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 41/20)).comp_aestronglyMeasurable hY.norm)
      (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (PiLp.norm_apply_le _ _) (by norm_num [r]))
  let C := max (2^r*(1+K)) (∫ w, ‖Y w‖^r ∂(W : Measure (Path d)))
  have ht := secondMoment_tendsto_of_distribution hdist (by norm_num [r] : 2 < r)
    ((by positivity : 0 ≤ 2^r*(1+K)).trans (le_max_left _ _)) (fun N => (hZ N).aestronglyMeasurable)
    hY hiZ hiY (fun N => (hboundZ N).trans (le_max_left _ _)) (le_max_right _ _)
  rw [show (∫ w, ‖Y w‖^2 ∂(W : Measure (Path d))) = v by
    simpa only [Y,Real.norm_eq_abs,sq_abs] using brownianCoordinateSq_integral W hW i v hv] at ht
  refine ht.congr fun N => ?_
  simp only [Z,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (div_nonneg hp.le (Nat.cast_nonneg N)),
    integral_const_mul]
  rfl

private theorem midpointCoordinate_integral_shift (p : ℝ) (i : Fin d)
    (q : State d) (x : Site d) (N : ℕ) :
    (∫ ω in {ω | Nonreturning ω (shiftState x q)},
      midpointCoordinateSq i (shiftState x q) N ω ∂environmentLaw d p) =
    ∫ ω in {ω | Nonreturning ω q}, midpointCoordinateSq i q N ω ∂environmentLaw d p := by
  let S := {ω | Nonreturning ω q}
  let T := {ω | Nonreturning ω (shiftState x q)}
  have hpre : translate x ⁻¹' S = T := Set.ext (fun ω => nonreturning_translate_iff ω x q)
  have hp := translate_preserves p x
  have hmap : ((environmentLaw d p).restrict T).map (translate x) =
      (environmentLaw d p).restrict S := by
    rw [← hpre,← Measure.restrict_map hp.measurable (measurableSet_nonreturning q),hp.map_eq]
  change (∫ ω, midpointCoordinateSq i (shiftState x q) N ω ∂(environmentLaw d p).restrict T) =
    ∫ ω, midpointCoordinateSq i q N ω ∂(environmentLaw d p).restrict S
  rw [← hmap,integral_map hp.measurable.aemeasurable (measurable_midpointCoordinateSq i q N).aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  unfold midpointCoordinateSq
  rw [← stateAt_shiftState ω x q N,bondMidpoint_shiftState,bondMidpoint_shiftState,add_sub_add_left_eq_sub]

private theorem midpointCoordinate_integral_relabel (p : ℝ) (g : LatticeSymmetry d)
    (i j : Fin d) (ε : ℝ) (hε : ε^2 = 1)
    (hcoord : ∀ x, realSite (g.site x) i = ε*realSite x j) (q : State d) (N : ℕ) :
    (∫ ω in {ω | Nonreturning ω (g.moveState q)}, midpointCoordinateSq i (g.moveState q) N ω
      ∂environmentLaw d p) =
    ∫ ω in {ω | Nonreturning ω q}, midpointCoordinateSq j q N ω ∂environmentLaw d p := by
  let S := {ω | Nonreturning ω q}
  let T := {ω | Nonreturning ω (g.moveState q)}
  have hp := g.relabel_preserves p
  have hpre : g.relabel ⁻¹' T = S := Set.ext (fun ω => g.nonreturning_relabel_iff ω q)
  have hmap : ((environmentLaw d p).restrict S).map g.relabel =
      (environmentLaw d p).restrict T := by
    rw [← hpre,← Measure.restrict_map hp.measurable (measurableSet_nonreturning (g.moveState q)),hp.map_eq]
  have hrev (w : State d) : reverseState (g.moveState w) = g.moveState (reverseState w) := by
    rcases w with ⟨x,u⟩
    change (g.site x + (g.port u).displacement, (g.port u).opposite) =
      (g.site (x+u.displacement),g.port u.opposite)
    rw [← g.opposite,← g.displacement,map_add]
  have hmid (w : State d) : bondMidpoint (g.moveState w) i = ε*bondMidpoint w j := by
    unfold bondMidpoint
    rw [hrev]
    simp only [PiLp.smul_apply,PiLp.add_apply,LatticeSymmetry.moveState,hcoord,smul_eq_mul]
    ring
  change (∫ ω, midpointCoordinateSq i (g.moveState q) N ω ∂(environmentLaw d p).restrict T) =
    ∫ ω, midpointCoordinateSq j q N ω ∂(environmentLaw d p).restrict S
  rw [← hmap,integral_map hp.measurable.aemeasurable
    (measurable_midpointCoordinateSq i (g.moveState q) N).aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  unfold midpointCoordinateSq
  simp only [Function.comp_apply]
  rw [g.stateAt_moveState]
  simp only [PiLp.sub_apply,hmid,← mul_sub,mul_pow,hε,one_mul]

/-- Move the actual terminal orientation to a centred directed port,
then transport its coordinate square to the prescribed direction.
Neither operation changes the original frozen law. -/
theorem escapedTerminalCoordinateMoment_eq_fixed (p : ℝ) (hd : 0 < d)
    (i : Fin d) (v : Port d) :
    ∃ j : Fin d, ∀ N : ℕ, escapedTerminalCoordinateMoment p i v N =
      p / ((N:ℝ)+1) *
        ∫ ω in escapeEvent hd, midpointCoordinateSq j (root hd) (N+1) ω ∂environmentLaw d p := by
  let e := Equiv.swap (root hd).2.1 (Port.opposite v).1
  let g := LatticeSymmetry.permuteAxes e
  have hcoord (x : Site d) : realSite (g.site x) i = 1 * realSite x (e.symm i) := by
    simp [g,LatticeSymmetry.permuteAxes,realSite]
  let q : State d := (0,v.opposite)
  have hshift : shiftState v.displacement q = reverseState (0,v) := by simp [q,shiftState,reverseState]
  let w := g.moveState (root hd)
  have hw₀ : w.1 = 0 := map_zero g.site
  have hw₁ : w.2.1 = v.opposite.1 := by
    change e ((root hd).2.1) = (v.opposite).1
    exact Equiv.swap_apply_left _ _
  have hw : w = q ∨ (LatticeSymmetry.invertAxes d).moveState w = q := by
    have he : w.2 = v.opposite ∨ w.2.opposite = v.opposite := by
      rcases hw₂ : w.2 with ⟨i₀,b₀⟩
      rcases hv : v.opposite with ⟨i₁,b₁⟩
      have h : i₀ = i₁ := by simpa only [hw₂,hv] using hw₁
      subst i₁
      cases b₀ <;> cases b₁ <;> simp [Port.opposite]
    rcases he with h | h
    · left
      exact Prod.ext hw₀ h
    · right
      exact Prod.ext (by simp [LatticeSymmetry.moveState,hw₀,q]) h
  refine ⟨e.symm i,fun N => ?_⟩
  unfold escapedTerminalCoordinateMoment
  rw [← hshift,midpointCoordinate_integral_shift]
  change p / ((N:ℝ)+1) * (∫ ω in {ω | Nonreturning ω q}, _ ∂environmentLaw d p) = _
  rcases hw with hw | hw
  · rw [← hw,midpointCoordinate_integral_relabel p g i (e.symm i) 1 (by norm_num) hcoord]
    rfl
  · have hneg (x : Site d) : realSite ((LatticeSymmetry.invertAxes d).site x) i =
        (-1:ℝ)*realSite x i := by simp [LatticeSymmetry.invertAxes,realSite]
    rw [← hw,midpointCoordinate_integral_relabel p (LatticeSymmetry.invertAxes d) i i (-1)
      (by norm_num) hneg,midpointCoordinate_integral_relabel p g i (e.symm i) 1 (by norm_num) hcoord]
    rfl

/-- The original incoming port trace has the exact unnormalized
coordinate limit, with the escape mass multiplying the same path
variance. -/
theorem escapedTerminalCoordinateMoment_tendsto_of_path {B b : ℕ}
    (hB : 0 < B) (hb : 1 < b) (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) (hd : 0 < d)
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0) (hM : UniformCutMomentEstimate d B b p)
    (W : ProbabilityMeasure (Path d)) (hW : IsStandardBrownianLaw W) {v : ℝ} (hv : 0 ≤ v)
    (hpath : letI := escapeLaw_isProbability p hd hA
      TendstoInDistribution (interpolatedPath p hd) atTop
        (fun w : Path d => Real.sqrt v • w) (fun _ => escapeLaw p hd) (W : Measure (Path d)))
    (i : Fin d) (u : Port d) :
    Tendsto (escapedTerminalCoordinateMoment p i u) atTop
      (𝓝 ((environmentLaw d p).real (escapeEvent hd)*v)) := by
  obtain ⟨j,hj⟩ := escapedTerminalCoordinateMoment_eq_fixed p hd i u
  let θ := (environmentLaw d p).real (escapeEvent hd)
  have hθ : θ ≠ 0 := (ENNReal.toReal_pos hA (measure_ne_top _ _)).ne'
  have ht := (fixedDirection_midpointCoordinateMoment_tendsto hB hb p hp hp₁ hd hA hM W hW hv hpath j).const_mul θ
  refine (ht.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
  rw [hj]
  change θ * (p/((N+1:ℕ):ℝ) * ∫ ω, midpointCoordinateSq j (root hd) (N+1) ω ∂escapeLaw p hd) = _
  rw [escapeLaw,ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv]
  change θ * (p/((N+1:ℕ):ℝ) * (θ⁻¹ * ∫ ω in escapeEvent hd,
    midpointCoordinateSq j (root hd) (N+1) ω ∂environmentLaw d p)) = _
  rw [Nat.cast_add,Nat.cast_one]
  field_simp

end
end LorentzMirror.Homogenization
