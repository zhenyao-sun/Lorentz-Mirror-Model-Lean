import LorentzMirror.Homogenization.SourceLocalMassiveEquation
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open scoped Classical ContDiff Laplacian BigOperators

namespace LorentzMirror.Homogenization

theorem sourceFluxTestHessian_eq_second {d : ℕ} (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (i j : Fin d) (x : Space d) :
    sourceFluxTestHessian φ i j x = (fderiv ℝ (fderiv ℝ φ) x (PiLp.single 2 j 1)) (PiLp.single 2 i 1) := by
  let A : (Space d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (PiLp.single 2 i 1)
  have hf : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hAt := A.hasFDerivAt.comp x ((hf.differentiable (by norm_num) x).hasFDerivAt)
  exact congrArg (fun f : Space d →L[ℝ] ℝ => f (PiLp.single 2 j 1)) hAt.fderiv

theorem sourceFluxTestHessian_symm {d : ℕ} (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (i j : Fin d) (x : Space d) : sourceFluxTestHessian φ i j x = sourceFluxTestHessian φ j i x := by
  rw [sourceFluxTestHessian_eq_second φ hφ,sourceFluxTestHessian_eq_second φ hφ]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- Only the symmetric part of the constitutive matrix acts on the
physical second-derivative test. The isotropic symbol therefore gives
the Euclidean Laplacian with exactly the same scalar. -/
theorem sourceMatrixSecondDerivative_eq_laplacian {d : ℕ}
    (Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d) (D : ℝ)
    (hQ : ∀ k, physicalFluxSymbol Q k = D * ∑ i, (k i)^2)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : Space d) :
    sourceMatrixSecondDerivative Q φ x = D * (Δ φ) x := by
  let q (i j : Fin d) := Q (physicalSlopeUnit j) i
  let H (i j : Fin d) := sourceFluxTestHessian φ i j x
  have hdiag i : q i i = D := by
    have hi := hQ (physicalSlopeUnit i)
    have he : physicalFluxSymbol Q (physicalSlopeUnit i) = q i i := by
      unfold physicalFluxSymbol
      rw [Finset.sum_eq_single i]
      · simp [q,physicalSlopeUnit]
      · intro j _ hj
        simp [physicalSlopeUnit,Pi.single_eq_of_ne hj]
      · simp
    rw [he] at hi
    simpa [q,physicalSlopeUnit,Pi.single_apply] using hi
  have Hoff (i j : Fin d) (hij : i ≠ j) : q i j + q j i = 0 := by
    have hp := hQ (physicalSlopeUnit i + physicalSlopeUnit j)
    have he (l : Fin d) : (physicalSlopeUnit i + physicalSlopeUnit j) l =
        if l = i then 1 else if l = j then 1 else 0 := by
      by_cases hl : l = i
      · subst l
        simp [physicalSlopeUnit,Pi.single_eq_of_ne hij]
      · by_cases hk : l = j
        · subst l
          simp [physicalSlopeUnit,Pi.single_eq_of_ne hij.symm,hij.symm]
        · simp [physicalSlopeUnit,Pi.single_eq_of_ne hl,Pi.single_eq_of_ne hk,hl,hk]
    have htwo (f : Fin d → ℝ) :
        (∑ l, (if l = i then f l else if l = j then f l else 0)) = f i+f j := by
      have hsum (l : Fin d) : (if l = i then f l else if l = j then f l else 0) =
          (if l = i then f i else 0) + (if l = j then f j else 0) := by
        by_cases hl : l = i
        · subst l; simp [hij]
        · by_cases hs : l = j <;> simp [hl,hs,hij.symm]
      simp_rw [hsum,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    unfold physicalFluxSymbol at hp
    simp only [he] at hp
    have hl (l : Fin d) : (if l = i then (1:ℝ) else if l = j then 1 else 0) *
        Q (physicalSlopeUnit i + physicalSlopeUnit j) l =
        if l = i then Q (physicalSlopeUnit i + physicalSlopeUnit j) l else
          if l = j then Q (physicalSlopeUnit i + physicalSlopeUnit j) l else 0 := by
      split_ifs <;> simp
    have hs (l : Fin d) : (if l = i then (1:ℝ) else if l = j then 1 else 0)^2 =
        if l = i then 1 else if l = j then 1 else 0 := by split_ifs <;> norm_num
    simp only [hl,hs,htwo] at hp
    simp only [map_add,Pi.add_apply] at hp
    change q i i + q i j + (q j i + q j j) = D*(1+1) at hp
    linarith [hdiag i,hdiag j]
  have hSym (i j) : H i j = H j i := sourceFluxTestHessian_symm φ hφ i j x
  have hswap : (∑ i, ∑ j, q j i * H i j) = ∑ i, ∑ j, q i j * H i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hSym i j]
  have h₂ : 2*(∑ i, ∑ j, q i j * H i j) = ∑ i, ∑ j, (q i j + q j i)*H i j := by
    simp only [add_mul,Finset.sum_add_distrib,hswap,two_mul]
  have hsum (i : Fin d) : (∑ j, (q i j + q j i)*H i j) = 2*D*H i i := by
    rw [Finset.sum_eq_single i]
    · rw [hdiag]
      ring
    · intro j _ hj
      rw [Hoff i j hj.symm,zero_mul]
    · simp
  have hLap : (Δ φ) x = ∑ i, H i i := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ (EuclideanSpace.basisFun (Fin d) ℝ)]
    apply Finset.sum_congr rfl
    intro i _
    rw [EuclideanSpace.basisFun_apply,iteratedFDeriv_two_apply]
    simpa [H] using (sourceFluxTestHessian_eq_second φ hφ i i x).symm
  change (∑ i, ∑ j, q i j * H i j) = D * (Δ φ) x
  rw [hLap]
  simp_rw [hsum,← Finset.mul_sum] at h₂
  linarith

end LorentzMirror.Homogenization
