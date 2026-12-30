import LorentzMirror.Homogenization.TerminalMassPlaneWave
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open MeasureTheory Set
open scoped InnerProductSpace

namespace LorentzMirror.Homogenization

/-- Differentiating the literal physical midpoint phase gives the
angular wave vector, with no lattice length or Fourier normalization. -/
theorem fderiv_terminalMassPlaneWave {d : ℕ} (k x v : Space d) :
    fderiv ℝ (terminalMassPlaneWave k) x v =
      (⟪k,v⟫_ℝ : ℂ) * Complex.I * terminalMassPlaneWave k x := by
  let A : Space d →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k))
  have h := A.hasFDerivAt.cexp (x := x)
  have he : (fun x => Complex.exp (A x)) = terminalMassPlaneWave k := rfl
  rw [he] at h
  rw [h.fderiv]
  change Complex.exp (Complex.I * (⟪k,x⟫_ℝ : ℂ)) * (Complex.I * (⟪k,v⟫_ℝ : ℂ)) = _
  unfold terminalMassPlaneWave
  ring

/-- The exact integration by parts needed by the tested anchor slope.
It pairs the angular wave with a compact smooth physical test. -/
theorem integral_terminalMassPlaneWave_mul_fderiv {d : ℕ} (k v : Space d)
    (φ : Space d → ℂ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x, terminalMassPlaneWave k x * fderiv ℝ φ x v) =
      -((⟪k,v⟫_ℝ : ℂ) * Complex.I) * (∫ x, terminalMassPlaneWave k x * φ x) := by
  let F := terminalMassPlaneWave k
  have hF : Continuous F := (lipschitz_terminalMassPlaneWave k).continuous
  have hFd : ∀ x, DifferentiableAt ℝ F x := by
    intro x
    let A : Space d →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k))
    exact A.hasFDerivAt.cexp.differentiableAt
  have hφd : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h₁ : Integrable (fun x => F x * φ x) :=
    (hF.mul hφ.continuous).integrable_of_hasCompactSupport (hc.mul_left)
  have h₂ : Integrable (fun x => F x * fderiv ℝ φ x v) :=
    (hF.mul hφd).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ v).mul_left)
  have h₃ : Integrable (fun x => fderiv ℝ F x v * φ x) := by
    simp_rw [F,fderiv_terminalMassPlaneWave,mul_assoc]
    exact (h₁.const_mul ((⟪k,v⟫_ℝ : ℂ) * Complex.I)).congr (ae_of_all _ fun x => by simp [F,mul_assoc])
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) h₃ h₂ h₁
    (fun x _ => hFd x) (fun x _ => hφ.differentiable (by norm_num) x)
  simp_rw [F,fderiv_terminalMassPlaneWave,mul_assoc] at h
  simpa only [integral_const_mul,neg_mul,mul_assoc] using h

end LorentzMirror.Homogenization
