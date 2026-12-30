import LorentzMirror.Homogenization.TerminalMassMidpoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory Set
open scoped Classical BigOperators InnerProductSpace

namespace LorentzMirror.Homogenization
open Moments Retention
noncomputable section
variable {d b : ℕ} [NeZero b]

/-- Continuum plane wave whose restrictions to the literal midpoints
are the physical Fourier payoffs. -/
def terminalMassPlaneWave (k : Space d) (x : Space d) : ℂ :=
  Complex.exp (Complex.I * (↑⟪k,x⟫_ℝ : ℂ))

theorem norm_terminalMassPlaneWave (k x : Space d) : ‖terminalMassPlaneWave k x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem lipschitz_terminalMassPlaneWave (k : Space d) :
    LipschitzWith ‖k‖₊ (terminalMassPlaneWave k) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  have h : terminalMassPlaneWave k x - terminalMassPlaneWave k y =
      terminalMassPlaneWave k y * (Complex.exp (Complex.I * (↑⟪k,x-y⟫_ℝ : ℂ))-1) := by
    simp only [terminalMassPlaneWave,mul_sub,mul_one,← Complex.exp_add,inner_sub_right,
      Complex.ofReal_sub,mul_sub]
    congr 2
    ring
  rw [h,norm_mul,norm_terminalMassPlaneWave,one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (norm_inner_le_norm k (x-y))

theorem terminalAnchorAverageField_zero (U : Site d → ℂ) (mesh : ℝ) :
    terminalAnchorAverageField U mesh 0 = terminalAnchorField U mesh := by
  funext x
  have hz (q : Site d) : terminalAnchorWindow 0 q = {q} := by
    ext y
    rw [mem_terminalAnchorWindow,Finset.mem_singleton]
    simp only [Nat.cast_zero,abs_nonpos_iff,sub_eq_zero]
    exact ⟨fun h => funext h,fun h i => congrFun h i⟩
  simp only [terminalAnchorAverageField,zero_div,Nat.floor_zero,terminalAnchorAverage,Nat.cast_zero,
    mul_zero,zero_add,one_pow,inv_one,hz,Finset.sum_singleton,one_smul,terminalAnchorField]

end
end LorentzMirror.Homogenization
