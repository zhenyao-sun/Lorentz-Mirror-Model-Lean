import LorentzMirror.Moments.GroundedSpectrum
import LorentzMirror.Moments.LowModes

open scoped BigOperators ENNReal Matrix

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] [DecidableEq I]
variable (G : DirectedNetwork I T E)

/-- Count the actual grounded eigenvalues below a threshold by the
number of constraints needed to enforce a coercive energy estimate.
Eigenvalues are counted with multiplicity from the checked
orthonormal basis. -/
theorem groundedLowCount_le_constraints {n : ℕ}
    (test : (I → ℝ) →ₗ[ℝ] (Fin n → ℝ)) {a C : ℝ}
    (hC : 0 ≤ C) (hsmall : C * a < 1)
    (hground : ∀ u, test u = 0 → sqMass u ≤ C * G.energy u) :
    lowCount G.groundedEigenvalues a ≤ n := by
  classical
  let low := {i : I // G.groundedEigenvalues i < a}
  let _ : Fintype low := Fintype.ofFinite _
  let v (i : low) : EuclideanSpace ℝ I := G.groundedMatrix_hermitian.eigenvectorBasis i.val
  let W : (low → ℝ) →ₗ[ℝ] (I → ℝ) :=
    ∑ i : low, (LinearMap.proj i).smulRight (v i).ofLp
  let combine (c : low → ℝ) := ∑ i, c i • v i
  have hW (c : low → ℝ) : W c = (combine c).ofLp := by
    simp [W, combine, LinearMap.sum_apply]
  have horth : Orthonormal ℝ v :=
    G.groundedMatrix_hermitian.eigenvectorBasis.orthonormal.comp Subtype.val Subtype.val_injective
  have hdot (c e : low → ℝ) : (∑ x, W c x * W e x) = ∑ i, c i * e i := by
    have h := horth.inner_sum e c Finset.univ
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      RCLike.star_def, RCLike.conj_to_real, combine, ← hW, mul_comm] using h
  have hmass (c : low → ℝ) : sqMass (W c) = ∑ i, (c i) ^ 2 := by
    simpa only [sqMass, pow_two] using hdot c c
  have heigen (i : low) :
      G.grounded (v i).ofLp = G.groundedEigenvalues i.val • (v i).ofLp := by
    rw [← G.groundedMatrix_mulVec]
    exact G.groundedMatrix_hermitian.mulVec_eigenvectorBasis i.val
  have happly (c : low → ℝ) :
      G.grounded (W c) = W (fun i => G.groundedEigenvalues i.val * c i) := by
    simp only [W, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    rw [← G.groundedLinear_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, G.groundedLinear_apply, heigen, smul_smul, mul_comm]
  have helow (c : low → ℝ) : G.energy (W c) ≤ a * sqMass (W c) := by
    rw [show G.energy (W c) = ∑ x, W c x * G.grounded (W c) x from
      (G.grounded_green (W c) (W c)).symm, happly, hdot, hmass, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show c i * (G.groundedEigenvalues i.val * c i) = G.groundedEigenvalues i.val * (c i) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right i.property.le (sq_nonneg _)
  let f := test.comp W
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun c hz => ?_
    have h₁ := hground (W c) hz
    have h₂ := mul_le_mul_of_nonneg_left (helow c) hC
    have htotal : sqMass (W c) ≤ (C * a) * sqMass (W c) := by
      simpa only [mul_assoc] using h₁.trans h₂
    have hz' : sqMass (W c) = 0 := by
      have hn : 0 ≤ sqMass (W c) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      by_contra! he
      have hh := mul_lt_mul_of_pos_right hsmall (lt_of_le_of_ne hn he.symm)
      rw [one_mul] at hh
      exact (not_lt_of_ge htotal) hh
    rw [hmass] at hz'
    funext i
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun (j : low) _ => sq_nonneg (c j))).mp hz' i (Finset.mem_univ _))
  have hfin := f.finrank_le_finrank_of_injective hf
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfin
  exact (Fintype.card_subtype _).symm.trans_le hfin

end LorentzMirror.Moments.DirectedNetwork
