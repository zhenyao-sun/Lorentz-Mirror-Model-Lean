import LorentzMirror.Moments.HeatKernel
import LorentzMirror.Moments.Dirichlet
import Mathlib.LinearAlgebra.Matrix.ToLin

open NormedSpace
open scoped BigOperators Matrix

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] [DecidableEq I]
variable (G : DirectedNetwork I T E)

noncomputable section

/-- The grounded matrix in the coordinate basis of physical core sites. -/
def groundedMatrix : Matrix I I ℝ := G.groundedLinear.toMatrix'

theorem groundedMatrix_mulVec (u : I → ℝ) :
    G.groundedMatrix *ᵥ u = G.grounded u := by
  simp [groundedMatrix]

theorem groundedMatrix_offdiag (i j : I) (hij : i ≠ j) : G.groundedMatrix i j ≤ 0 := by
  have hn (z : I ⊕ T) : 0 ≤ zeroExtend (Pi.single j (1 : ℝ)) z := by
    cases z <;> simp [Pi.single_apply]
    split <;> norm_num
  have hzero : zeroExtend (Pi.single j (1 : ℝ)) (.inl (β := T) i) = 0 := by
    simp [Pi.single_apply, hij]
  simp only [groundedMatrix, LinearMap.toMatrix'_apply, groundedLinear_apply, grounded]
  apply add_nonpos
  · unfold dirichlet outFlux
    refine Finset.sum_nonpos fun e _ => ?_
    by_cases he : G.tail e = .inl i
    · simp only [he, if_true, gradient, hzero, sub_zero, neg_nonpos]
      exact hn _
    · simp [he]
  · unfold reverseDirichlet inFlux
    refine Finset.sum_nonpos fun e _ => ?_
    by_cases he : G.head e = .inl i
    · simp only [he, if_true, gradient, hzero, zero_sub, neg_nonpos]
      exact hn _
    · simp [he]

theorem groundedMatrix_rows (i : I) : 0 ≤ ∑ j, G.groundedMatrix i j := by
  have h := congrFun (G.groundedMatrix_mulVec (fun _ => 1)) i
  simp only [Matrix.mulVec, dotProduct, mul_one] at h
  rw [h, grounded]
  have hle (z : I ⊕ T) : zeroExtend (fun _ => (1 : ℝ)) z ≤ 1 := by
    cases z <;> simp
  apply add_nonneg
  · unfold dirichlet outFlux
    refine Finset.sum_nonneg fun e _ => ?_
    by_cases he : G.tail e = .inl i
    · simp only [he, if_true, gradient, zeroExtend_inl, neg_sub, sub_nonneg]
      exact hle _
    · simp [he]
  · unfold reverseDirichlet inFlux
    refine Finset.sum_nonneg fun e _ => ?_
    by_cases he : G.head e = .inl i
    · simp only [he, if_true, gradient, zeroExtend_inl, sub_nonneg]
      exact hle _
    · simp [he]

theorem sum_pair_grounded (u v : I → ℝ) :
    (∑ x, u x * G.grounded v x) = G.energyPair u v := by
  simp only [grounded, mul_add, dirichlet, reverseDirichlet, energyPair]
  rw [Finset.sum_add_distrib, G.sum_mul_outFlux, G.sum_mul_inFlux, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold gradient
  ring

theorem groundedMatrix_symm : G.groundedMatrix.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply]
  have hj := G.sum_pair_grounded (Pi.single j 1) (Pi.single i 1)
  have hi := G.sum_pair_grounded (Pi.single i 1) (Pi.single j 1)
  have he (u v : I → ℝ) : G.energyPair u v = G.energyPair v u :=
    Finset.sum_congr rfl (fun e _ => mul_comm _ _)
  rw [he] at hj
  rw [← hi] at hj
  simpa [groundedMatrix, Pi.single_apply, ite_mul] using hj

/-- The actual cut graph's symmetric grounded heat kernel. -/
def groundedHeat (t : ℝ) : Matrix I I ℝ := exp ((-t) • G.groundedMatrix)

theorem groundedHeat_subMarkov {t : ℝ} (ht : 0 ≤ t) : SubMarkov (G.groundedHeat t) :=
  heat_subMarkov_of_generator G.groundedMatrix G.groundedMatrix_offdiag G.groundedMatrix_rows ht

theorem groundedHeat_symm (t : ℝ) : (G.groundedHeat t).IsSymm := by
  apply Matrix.IsSymm.exp
  show ((-t) • G.groundedMatrix)ᵀ = _
  rw [Matrix.transpose_smul, G.groundedMatrix_symm.eq]

theorem groundedHeat_diag {t : ℝ} (ht : 0 ≤ t) (i : I) :
    G.groundedHeat t i i ∈ Set.Icc 0 1 := by
  have h := G.groundedHeat_subMarkov ht
  exact ⟨h.1 i i, (Finset.single_le_sum (fun j _ => h.1 i j) (Finset.mem_univ i)).trans (h.2 i)⟩

theorem groundedHeat_rpow_contraction {t r : ℝ} (ht : 0 ≤ t) (hr : 1 ≤ r)
    (u : I → ℝ) :
    (∑ i, |(G.groundedHeat t *ᵥ u) i| ^ r) ≤ ∑ i, |u i| ^ r :=
  (G.groundedHeat_subMarkov ht).rpow_contraction (G.groundedHeat_symm t) hr u

end

end LorentzMirror.Moments.DirectedNetwork
