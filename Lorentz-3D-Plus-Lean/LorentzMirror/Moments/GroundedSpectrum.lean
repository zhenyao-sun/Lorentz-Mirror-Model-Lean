import LorentzMirror.Moments.GroundedHeat
import LorentzMirror.Moments.HeatTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.Sigma

open NormedSpace Unitary
open scoped BigOperators Matrix Matrix.Norms.Operator

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] [DecidableEq I]
variable (G : DirectedNetwork I T E)

theorem groundedMatrix_hermitian : G.groundedMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.groundedMatrix_symm

theorem groundedMatrix_posSemidef : G.groundedMatrix.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨G.groundedMatrix_hermitian, fun u => ?_⟩
  rw [G.groundedMatrix_mulVec]
  simpa [dotProduct, star_trivial, G.grounded_green, energy] using G.energy_nonneg u

/-- Eigenvalues of the actual grounded cut graph's operator. -/
noncomputable def groundedEigenvalues : I → ℝ := G.groundedMatrix_hermitian.eigenvalues

theorem groundedEigenvalues_nonneg (i : I) : 0 ≤ G.groundedEigenvalues i :=
  G.groundedMatrix_posSemidef.eigenvalues_nonneg i

/-- Identify the analytic sum of exponentials with the matrix trace of
the same grounded heat kernel that acts on the physical core potentials. -/
theorem groundedHeat_trace_eq (t : ℝ) :
    (G.groundedHeat t).trace = ∑ i, Real.exp (-(t * G.groundedEigenvalues i)) := by
  let U := G.groundedMatrix_hermitian.eigenvectorUnitary
  let D := Matrix.diagonal G.groundedEigenvalues
  let A := (conjStarAlgAut ℝ _ U).toAlgEquiv
  have hd : A D = G.groundedMatrix := by
    simpa [A, U, D, groundedEigenvalues, RCLike.ofReal_real_eq_id] using
      G.groundedMatrix_hermitian.spectral_theorem.symm
  have he : exp ((-t) • G.groundedMatrix) = A (exp ((-t) • D)) := by
    rw [← hd, ← map_smul]
    exact (map_exp A A.toLinearMap.continuous_of_finiteDimensional _).symm
  rw [groundedHeat, he]
  change (conjStarAlgAut ℝ _ U _).trace = _
  rw [conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  rw [show (-t) • D = Matrix.diagonal (fun i => -(t * G.groundedEigenvalues i)) by
    rw [show D = Matrix.diagonal G.groundedEigenvalues from rfl, ← Matrix.diagonal_smul]
    congr 1
    ext i
    simp [neg_mul], Matrix.exp_diagonal, Matrix.trace_diagonal]
  simp [Real.exp_eq_exp_ℝ]

/-- Transfer any checked low-eigenvalue count for the grounded cut graph
to its heat trace, with the same time and scale parameters. -/
theorem groundedHeat_trace_le_of_lowCount {α A t : ℝ} (hα : -1 < α) (ht : 0 < t)
    (hc : ∀ s > 0, (lowCount G.groundedEigenvalues s : ℝ) ≤ A * s ^ α) :
    (G.groundedHeat t).trace ≤ A * Real.Gamma (α + 1) * (1 / t) ^ α := by
  rw [G.groundedHeat_trace_eq]
  exact trace_le_of_lowCount G.groundedEigenvalues G.groundedEigenvalues_nonneg hα ht hc

/-- Finite weighted samples of the actual operators may have different
interior vertex sets. Their averaged counting function goes directly
into the same trace estimate. -/
theorem weighted_groundedHeat_trace_le {Ω : Type*} [Fintype Ω]
    {J S F : Ω → Type*} [∀ ω, Fintype (J ω)] [∀ ω, DecidableEq (J ω)]
    [∀ ω, Fintype (F ω)] (N : ∀ ω, DirectedNetwork (J ω) (S ω) (F ω))
    (weight : Ω → ℝ) {α A t : ℝ} (hα : -1 < α) (ht : 0 < t)
    (hc : ∀ s > 0, (∑ ω, weight ω * (lowCount (N ω).groundedEigenvalues s : ℝ)) ≤ A * s ^ α) :
    (∑ ω, weight ω * ((N ω).groundedHeat t).trace) ≤ A * Real.Gamma (α + 1) * (1 / t) ^ α := by
  classical
  let eigen (i : Σ ω, J ω) := (N i.1).groundedEigenvalues i.2
  let mass (i : Σ ω, J ω) := weight i.1
  have hmass (s : ℝ) :
      lowMass mass eigen s = ∑ ω, weight ω * (lowCount (N ω).groundedEigenvalues s : ℝ) := by
    unfold lowMass lowCount
    simp only [Finset.sum_filter, Fintype.sum_sigma, mass, eigen]
    apply Finset.sum_congr rfl
    intro ω _
    rw [← Finset.sum_filter]
    simp [mul_comm]
  have htrace := trace_le_of_lowMass mass eigen
    (fun i => (N i.1).groundedEigenvalues_nonneg i.2) hα ht
    (fun s hs => by rw [hmass]; exact hc s hs)
  simpa only [Fintype.sum_sigma, eigen, mass, ← Finset.mul_sum, groundedHeat_trace_eq] using htrace

end LorentzMirror.Moments.DirectedNetwork
