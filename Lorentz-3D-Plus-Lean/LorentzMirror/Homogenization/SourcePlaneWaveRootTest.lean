import LorentzMirror.Homogenization.SourcePlaneWaveCalculus
import LorentzMirror.Homogenization.SourceLocalMassiveEquation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open MeasureTheory Set Filter
open scoped Classical ContDiff InnerProductSpace BigOperators

namespace LorentzMirror.Homogenization

/-- A nonnegative smooth physical test can detect every angular mode
with a nonzero pairing. This permits cancellation of the test when
identifying the common root equation. -/
theorem exists_sourcePlaneWaveRootTest {d : ℕ} (k : Space d) :
    ∃ φ : Space d → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, |φ x| ≤ 1) ∧ (∫ x, (φ x:ℂ)*terminalMassPlaneWave k x) ≠ 0 := by
  let P := terminalMassPlaneWave k
  have hP : Continuous P := (lipschitz_terminalMassPlaneWave k).continuous
  have hs : IsOpen {x | 0 < (P x).re} := isOpen_lt continuous_const (Complex.continuous_re.comp hP)
  have hzero : (0 : Space d) ∈ {x | 0 < (P x).re} := by simp [P,terminalMassPlaneWave]
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hzero)
  let φ : ContDiffBump (0 : Space d) := ⟨r/2,r,by positivity,by linarith⟩
  refine ⟨φ,φ.contDiff,φ.hasCompactSupport,fun x => by rw [abs_of_nonneg φ.nonneg]; exact φ.le_one,?_⟩
  have hi : Integrable (fun x => (φ x:ℂ)*P x) := by
    apply (Complex.continuous_ofReal.comp φ.continuous |>.mul hP).integrable_of_hasCompactSupport
    have hb : HasCompactSupport (Complex.ofReal ∘ φ) := φ.hasCompactSupport.comp_left Complex.ofReal_zero
    exact hb.mul_right
  have h₁ : Continuous (fun x => (φ x:ℝ) * (P x).re) := φ.continuous.mul (Complex.continuous_re.comp hP)
  have h₂ (x : Space d) : 0 ≤ (φ x:ℝ)*(P x).re := by
    by_cases hx : x ∈ Metric.ball (0 : Space d) r
    · exact mul_nonneg φ.nonneg (hR hx).le
    · have hz : φ x = 0 := φ.zero_of_le_dist (by simpa [Metric.mem_ball,φ] using hx)
      simp [hz]
  have h₃ : ((φ (0 : Space d):ℝ)*(P 0).re) ≠ 0 := by
    rw [φ.one_of_mem_closedBall (by simp [φ]; linarith)]
    simp [P,terminalMassPlaneWave]
  have hiRe : Integrable (fun x => (φ x:ℝ) * (P x).re) := by
    simpa [Complex.mul_re] using Complex.reCLM.integrable_comp hi
  have ht := integral_pos_of_integrable_nonneg_nonzero h₁ hiRe h₂ h₃
  have he : (∫ x, (φ x:ℂ)*P x).re = ∫ x, (φ x:ℝ)*(P x).re := by
    simpa [Complex.mul_re] using (integral_re hi).symm
  intro h
  change (∫ x, (φ x:ℂ)*P x) = 0 at h
  rw [h,Complex.zero_re] at he
  exact ht.ne' he.symm

/-- Testing the matrix of physical second derivatives against one
plane wave recovers precisely its quadratic flux symbol. -/
theorem integral_sourceMatrixSecondDerivative_planeWave {d : ℕ}
    (Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d) (k : Space d)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ x, (sourceMatrixSecondDerivative Q φ x : ℂ) * terminalMassPlaneWave k x) =
      -(physicalFluxSymbol Q (WithLp.ofLp k) : ℂ) * (∫ x, (φ x:ℂ) * terminalMassPlaneWave k x) := by
  let P := terminalMassPlaneWave k
  have hP : Continuous P := (lipschitz_terminalMassPlaneWave k).continuous
  have hI (i j : Fin d) : Integrable (fun x => (sourceFluxTestHessian φ i j x : ℂ) * P x) := by
    let S (x : Space d) := (sourceFluxTestHessian φ i j x : ℂ)
    have hc : HasCompactSupport (sourceFluxTestHessian φ i j) :=
      hφc.of_isClosed_subset (isClosed_tsupport _) (sourceFluxTestHessian_tsupport_subset φ i j)
    have hS : HasCompactSupport S := hc.comp_left Complex.ofReal_zero
    have ht := (Complex.continuous_ofReal.comp (contDiff_sourceFluxTestHessian φ hφ i j).continuous).mul hP
    exact ht.integrable_of_hasCompactSupport hS.mul_right
  have hcast (f : Space d → ℝ) (hf : Differentiable ℝ f) (x v : Space d) :
      fderiv ℝ (fun x => (f x:ℂ)) x v = (fderiv ℝ f x v : ℂ) :=
    congrArg (fun F : Space d →L[ℝ] ℂ => F v)
      (Complex.ofRealCLM.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv
  have hei (i : Fin d) : ⟪k,PiLp.single 2 i (1:ℝ)⟫_ℝ = k i := by
    simp [PiLp.inner_apply,PiLp.single_apply,one_mul]
  have hFirst (i : Fin d) : (∫ x, (sourceFluxTestGradient φ i x : ℂ) * P x) =
      -((k i:ℂ)*Complex.I) * (∫ x, (φ x:ℂ)*P x) := by
    have h₁ : ContDiff ℝ 1 (fun x => (φ x:ℂ)) := Complex.ofRealCLM.contDiff.comp (hφ.of_le (by simp))
    have h₂ : HasCompactSupport (Complex.ofReal ∘ φ) := hφc.comp_left Complex.ofReal_zero
    have he := integral_terminalMassPlaneWave_mul_fderiv k (PiLp.single 2 i 1) (fun x => (φ x:ℂ)) h₁ h₂
    simpa only [P,hcast φ (hφ.differentiable (by simp)),hei,sourceFluxTestGradient,mul_comm (terminalMassPlaneWave k _)] using he
  have hSecond (i j : Fin d) : (∫ x, (sourceFluxTestHessian φ i j x : ℂ) * P x) =
      -((k j:ℂ)*(k i:ℂ)) * (∫ x, (φ x:ℂ)*P x) := by
    have hG := contDiff_sourceFluxTestGradient φ hφ i
    have hc : HasCompactSupport (sourceFluxTestGradient φ i) :=
      hφc.of_isClosed_subset (isClosed_tsupport _) (sourceFluxTestGradient_tsupport_subset φ i)
    have h₁ : ContDiff ℝ 1 (fun x => (sourceFluxTestGradient φ i x:ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hG.of_le (by simp))
    have h₂ : HasCompactSupport (Complex.ofReal ∘ sourceFluxTestGradient φ i) := hc.comp_left Complex.ofReal_zero
    have he := integral_terminalMassPlaneWave_mul_fderiv k (PiLp.single 2 j 1)
      (fun x => (sourceFluxTestGradient φ i x:ℂ)) h₁ h₂
    simp only [hcast _ (hG.differentiable (by simp)),hei] at he
    simp_rw [mul_comm (terminalMassPlaneWave k _)] at he
    rw [show (∫ x, (sourceFluxTestHessian φ i j x : ℂ) * P x) = _ from he,
      hFirst i]
    rw [show -(↑(k j)*Complex.I) * (-(↑(k i)*Complex.I) * (∫ x, (φ x:ℂ)*P x)) =
      -(↑(k j)*↑(k i)) * (∫ x, (φ x:ℂ)*P x) by
        rw [show -(↑(k j)*Complex.I) * (-(↑(k i)*Complex.I) * (∫ x, (φ x:ℂ)*P x)) =
          Complex.I^2 * (↑(k j)*↑(k i)*(∫ x, (φ x:ℂ)*P x)) by ring,Complex.I_sq]
        ring]
  unfold sourceMatrixSecondDerivative physicalFluxSymbol
  push_cast
  have hSum : (∫ x, (∑ i : Fin d, ∑ j : Fin d, (Q (physicalSlopeUnit j) i:ℂ) *
      (sourceFluxTestHessian φ i j x:ℂ)) * P x) =
    ∑ i, ∑ j, (Q (physicalSlopeUnit j) i:ℂ) * (∫ x, (sourceFluxTestHessian φ i j x:ℂ)*P x) := by
    simp_rw [Finset.sum_mul,mul_assoc]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hI i j).const_mul _))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => (hI i j).const_mul _)]
    simp only [integral_const_mul]
  rw [hSum]
  simp_rw [hSecond]
  simp_rw [← mul_assoc,← Finset.sum_mul]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hExpand : Q (WithLp.ofLp k) i = ∑ j, (k j) * Q (physicalSlopeUnit j) i := by
    have he : WithLp.ofLp k = ∑ j, (k j) • physicalSlopeUnit j := by
      ext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp [physicalSlopeUnit]
      · intro l _ hl
        simp [physicalSlopeUnit,Pi.single_eq_of_ne hl.symm]
      · simp
    conv_lhs => rw [he]
    simp [map_sum,Pi.smul_apply,Finset.sum_apply]
  rw [hExpand,Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

end LorentzMirror.Homogenization
