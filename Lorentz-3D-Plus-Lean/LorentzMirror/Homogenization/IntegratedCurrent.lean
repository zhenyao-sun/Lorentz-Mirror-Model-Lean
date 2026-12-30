import LorentzMirror.Homogenization.CurrentPolynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory NormedSpace
open scoped Matrix Matrix.Norms.Operator Interval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {I T E : Type*} [Fintype I] [Fintype E] [DecidableEq I]

/-- Integration of the finite grounded heat operator over a bounded
time window. -/
noncomputable def integratedGroundedHeat (G : DirectedNetwork I T E) (T₀ : ℝ) :
    Matrix I I ℝ :=
  ∫ t in 0..T₀, G.groundedHeat t

/-- Coefficients of the single polynomial used on every finite graph. -/
noncomputable def integratedHeatCoeff (T₀ : ℝ) (n : ℕ) : ℝ :=
  ∫ t in 0..T₀, ((n.factorial : ℝ)⁻¹) * (-t) ^ n

theorem continuous_groundedHeat (G : DirectedNetwork I T E) :
    Continuous G.groundedHeat := by
  unfold DirectedNetwork.groundedHeat
  exact NormedSpace.exp_continuous.comp (continuous_id.neg.smul continuous_const)

theorem integrated_groundedPolynomial_eq (G : DirectedNetwork I T E) (T₀ : ℝ)
    (N : ℕ) :
    (∫ t in 0..T₀, ∑ n ∈ Finset.range N,
      (((n.factorial : ℝ)⁻¹) * (-t) ^ n) • G.groundedMatrix ^ n) =
      ∑ n ∈ Finset.range N, integratedHeatCoeff T₀ n • G.groundedMatrix ^ n := by
  rw [intervalIntegral.integral_finsetSum]
  · simp [integratedHeatCoeff]
  · intro n _
    exact ((continuous_const.mul (continuous_id.neg.pow n)).smul
      continuous_const).intervalIntegrable 0 T₀

/-- A bounded heat window has a local polynomial approximation of one
order for all finite physical grounded graphs with bounded degrees. -/
theorem integratedGroundedHeat_uniform {D T₀ ε : ℝ} (hD : 0 ≤ D)
    (hT : 0 ≤ T₀) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {I T E : Type*} [Fintype I] [Nonempty I] [Fintype E] [DecidableEq I]
      (G : DirectedNetwork I T E), (∀ x, G.outDegree x + G.inDegree x ≤ D) →
      ‖integratedGroundedHeat G T₀ -
        ∑ n ∈ Finset.range N, integratedHeatCoeff T₀ n • G.groundedMatrix ^ n‖ < ε := by
  let δ := ε / (T₀ + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := groundedHeat_uniform_polynomial (B := 2 * D) hT hδ
  refine ⟨N, ?_⟩
  intro I T E _ _ _ _ G hG
  let P (t : ℝ) := ∑ n ∈ Finset.range N,
    (((n.factorial : ℝ)⁻¹) * (-t) ^ n) • G.groundedMatrix ^ n
  have hP : Continuous P := continuous_finsetSum _ fun n _ =>
    (continuous_const.mul (continuous_id.neg.pow n)).smul continuous_const
  rw [integratedGroundedHeat, ← integrated_groundedPolynomial_eq,
    ← intervalIntegral.integral_sub ((continuous_groundedHeat G).intervalIntegrable 0 T₀)
      (hP.intervalIntegrable 0 T₀)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T₀)
    (f := fun t => G.groundedHeat t - P t) (C := δ) (fun t ht => by
      rw [Set.uIoc_of_le hT] at ht
      exact (hN G (groundedMatrix_norm_le_of_degree G hD hG) t ⟨ht.1.le, ht.2⟩).le)
  rw [sub_zero, abs_of_nonneg hT] at hb
  refine hb.trans_lt ?_
  dsimp [δ]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < T₀ + 1)]
  linarith

set_option backward.isDefEq.respectTransparency false in
/-- The integrated finite heat potential solves the grounded equation with
the remaining heat at the upper time endpoint as its exact residual. -/
theorem groundedMatrix_mul_integratedHeat (G : DirectedNetwork I T E) (T₀ : ℝ) :
    G.groundedMatrix * integratedGroundedHeat G T₀ = 1 - G.groundedHeat T₀ := by
  letI : NormedAddCommGroup (Matrix I I ℝ) := Matrix.linftyOpNormedAddCommGroup
  let A := G.groundedMatrix
  let L := ContinuousLinearMap.mul ℝ (Matrix I I ℝ) A
  have he : G.groundedHeat = fun t : ℝ => exp (t • (-A)) := by
    funext t
    simp [DirectedNetwork.groundedHeat, A, neg_smul, smul_neg]
  have hd (t : ℝ) : HasDerivAt G.groundedHeat (-(A * G.groundedHeat t)) t := by
    rw [he]
    exact neg_mul A _ ▸ (hasDerivAt_exp_smul_const' (-A) t)
  have hf := (continuous_groundedHeat G).intervalIntegrable (μ := volume) 0 T₀
  have hi : IntervalIntegrable (fun t : ℝ => -(L (G.groundedHeat t))) volume 0 T₀ :=
    (L.continuous.comp (continuous_groundedHeat G)).neg.intervalIntegrable 0 T₀
  change IntervalIntegrable (fun t : ℝ => -(A * G.groundedHeat t)) volume 0 T₀ at hi
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  rw [intervalIntegral.integral_neg] at ht
  have hm : (∫ t in 0..T₀, A * G.groundedHeat t) =
      A * integratedGroundedHeat G T₀ :=
    L.intervalIntegral_comp_comm hf
  rw [hm] at ht
  have hzero : G.groundedHeat 0 = 1 := by simp [DirectedNetwork.groundedHeat]
  rw [hzero] at ht
  exact (neg_eq_iff_eq_neg.mp ht).trans (neg_sub _ _)

/-- The actual finite heat current has divergence equal to the applied
forcing minus its heat-smoothed remainder. -/
theorem groundedHeat_current_divergence (G : DirectedNetwork I T E)
    (T₀ : ℝ) (g : I → ℝ) (x : I) :
    let u := integratedGroundedHeat G T₀ *ᵥ g
    let J := G.gradient (DirectedNetwork.zeroExtend u)
    G.inFlux J x - G.outFlux J x = g x - (G.groundedHeat T₀ *ᵥ g) x := by
  dsimp only
  rw [grounded_gradient_divergence, Matrix.mulVec_mulVec, groundedMatrix_mul_integratedHeat,
    Matrix.sub_mulVec, Matrix.one_mulVec]
  rfl

/-- Finite-volume weak current identity with the exact heat remainder, for
every terminal-zero test and the actual directed arrows. -/
theorem groundedHeat_current_weak (G : DirectedNetwork I T E)
    (T₀ : ℝ) (g test : I → ℝ) :
    let u := integratedGroundedHeat G T₀ *ᵥ g
    let J := G.gradient (DirectedNetwork.zeroExtend u)
    (∑ e, J e * G.gradient (DirectedNetwork.zeroExtend test) e) =
      ∑ x, (g x - (G.groundedHeat T₀ *ᵥ g) x) * test x := by
  let u := integratedGroundedHeat G T₀ *ᵥ g
  let J := G.gradient (DirectedNetwork.zeroExtend u)
  change (∑ e, J e * G.gradient (DirectedNetwork.zeroExtend test) e) =
    ∑ x, (g x - (G.groundedHeat T₀ *ᵥ g) x) * test x
  simp_rw [← groundedHeat_current_divergence G T₀ g]
  change _ = ∑ x, (G.inFlux J x - G.outFlux J x) * test x
  simp_rw [mul_comm (_ - _) (test _), mul_sub, Finset.sum_sub_distrib,
    G.sum_mul_inFlux, G.sum_mul_outFlux]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold DirectedNetwork.gradient
  ring

end LorentzMirror.Homogenization
