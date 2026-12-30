import LorentzMirror.Moments.GroundedSpectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open NormedSpace Unitary MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator

namespace LorentzMirror.Moments.DirectedNetwork

noncomputable section

variable {I T E : Type*} [Fintype I] [Fintype E] [DecidableEq I]
variable (G : DirectedNetwork I T E)

/-- The orthogonal column basis of the actual grounded Laplacian. -/
def heatBasis : Matrix I I ℝ := G.groundedMatrix_hermitian.eigenvectorUnitary

/-- Eigenbasis coordinates of a physical interior forcing. -/
def heatCoefficients (u : I → ℝ) : I → ℝ := G.heatBasisᵀ *ᵥ u

private theorem heatBasis_transpose_mul : G.heatBasisᵀ * G.heatBasis = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Unitary.coe_star_mul_self G.groundedMatrix_hermitian.eigenvectorUnitary

private theorem heatBasis_mul_transpose : G.heatBasis * G.heatBasisᵀ = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Unitary.coe_mul_star_self G.groundedMatrix_hermitian.eigenvectorUnitary

private theorem heatBasis_dot (u v : I → ℝ) :
    (G.heatBasis *ᵥ u) ⬝ᵥ (G.heatBasis *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
    G.heatBasis_transpose_mul, Matrix.one_mulVec]

private theorem groundedMatrix_spectral :
    G.groundedMatrix = G.heatBasis * Matrix.diagonal G.groundedEigenvalues * G.heatBasisᵀ := by
  simpa [heatBasis, groundedEigenvalues, conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using
      G.groundedMatrix_hermitian.spectral_theorem

theorem groundedHeat_spectral (t : ℝ) :
    G.groundedHeat t = G.heatBasis *
      Matrix.diagonal (fun j => Real.exp (-(t * G.groundedEigenvalues j))) * G.heatBasisᵀ := by
  let U := G.groundedMatrix_hermitian.eigenvectorUnitary
  let D := Matrix.diagonal G.groundedEigenvalues
  let A := (conjStarAlgAut ℝ _ U).toAlgEquiv
  have hd : A D = G.groundedMatrix := by
    simpa [A, U, D, groundedEigenvalues, RCLike.ofReal_real_eq_id] using
      G.groundedMatrix_hermitian.spectral_theorem.symm
  have hx : exp ((-t) • G.groundedMatrix) = A (exp ((-t) • D)) := by
    rw [← hd, ← map_smul]
    exact (map_exp A A.toLinearMap.continuous_of_finiteDimensional _).symm
  rw [groundedHeat, hx]
  have he : (-t) • D = Matrix.diagonal (fun i => -(t * G.groundedEigenvalues i)) := by
    rw [show D = Matrix.diagonal G.groundedEigenvalues from rfl, ← Matrix.diagonal_smul]
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [he, Matrix.exp_diagonal]
  change (conjStarAlgAut ℝ (Matrix I I ℝ) U) (Matrix.diagonal (exp (fun i => -(t * G.groundedEigenvalues i)))) = _
  simp only [conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Real.exp_eq_exp_ℝ, U, heatBasis]
  congr 3
  funext j
  exact map_exp (Pi.evalAlgHom ℝ (fun _ : I => ℝ) j) (continuous_apply j) _

theorem groundedHeat_diag_spectral (t : ℝ) (i : I) :
    G.groundedHeat t i i = ∑ j, Real.exp (-(t * G.groundedEigenvalues j)) * (G.heatBasis i j)^2 := by
  rw [G.groundedHeat_spectral t, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem heatCoefficients_apply (u : I → ℝ) (j : I) :
    G.heatCoefficients u j = ∑ i, G.heatBasis i j * u i := rfl

/-- Exact energy of the heated interior forcing, on the same
physical labelled edges as the unheated form. -/
theorem groundedHeat_energy_eq (t : ℝ) (u : I → ℝ) :
    G.energy (G.groundedHeat t *ᵥ u) =
      ∑ j, G.groundedEigenvalues j * (Real.exp (-(t * G.groundedEigenvalues j)))^2 *
        (G.heatCoefficients u j)^2 := by
  let a := fun j => Real.exp (-(t * G.groundedEigenvalues j))
  let w := (Matrix.diagonal a) *ᵥ G.heatCoefficients u
  have hy : G.groundedHeat t *ᵥ u = G.heatBasis *ᵥ w := by
    rw [G.groundedHeat_spectral t, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  have hz : G.groundedMatrix *ᵥ (G.heatBasis *ᵥ w) =
      G.heatBasis *ᵥ (Matrix.diagonal G.groundedEigenvalues *ᵥ w) := by
    rw [G.groundedMatrix_spectral, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec w G.heatBasisᵀ G.heatBasis, G.heatBasis_transpose_mul, Matrix.one_mulVec]
  rw [energy, ← G.grounded_green, ← G.groundedMatrix_mulVec]
  change (_ ⬝ᵥ G.groundedMatrix *ᵥ _) = _
  rw [hy, hz, G.heatBasis_dot]
  unfold dotProduct w
  simp only [Matrix.mulVec_diagonal, a]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A diagonal covariance bound for the forcing on one unsigned
graph pays the average heat-current energy via its actual heat
diagonal. The same heat operator is used on every orientation in
the conditional law. -/
theorem groundedHeat_energy_average_le {Ω : Type*} [Fintype Ω]
    (mass : Ω → ℝ) (hmass : ∀ z, 0 ≤ mass z)
    (f : Ω → I → ℝ) (D : I → ℝ)
    (hcov : ∀ v : I → ℝ, (∑ z, mass z * (∑ i, v i * f z i)^2) ≤ ∑ i, D i * (v i)^2)
    {t : ℝ} (ht : 0 < t) :
    (∑ z, mass z * G.energy (G.groundedHeat t *ᵥ f z)) ≤
      t⁻¹ * ∑ i, D i * G.groundedHeat t i i := by
  let a (j : I) := Real.exp (-(t * G.groundedEigenvalues j))
  have hspec (j : I) : G.groundedEigenvalues j * (a j)^2 ≤ t⁻¹ * a j := by
    let x := t * G.groundedEigenvalues j
    have hx : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h : x * a j ≤ 1 := by
      have hp := mul_le_mul_of_nonneg_right hx (Real.exp_pos (-x)).le
      dsimp [a,x] at hp ⊢
      simpa only [← Real.exp_add, add_neg_cancel, Real.exp_zero] using hp
    have hh : G.groundedEigenvalues j * a j ≤ t⁻¹ := by
      apply (mul_le_mul_iff_right₀ ht).mp
      rw [mul_inv_cancel₀ ht.ne']
      simpa only [x, mul_assoc] using h
    simpa only [pow_two,mul_assoc] using mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
  have hcov' (j : I) : (∑ z, mass z * (G.heatCoefficients (f z) j)^2) ≤
      ∑ i, D i * (G.heatBasis i j)^2 := by
    simpa only [heatCoefficients_apply] using hcov (fun i => G.heatBasis i j)
  calc
    _ = ∑ j, (G.groundedEigenvalues j * (a j)^2) *
        ∑ z, mass z * (G.heatCoefficients (f z) j)^2 := by
      simp_rw [G.groundedHeat_energy_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun z _ => by dsimp [a]; ring
    _ ≤ ∑ j, (t⁻¹ * a j) * ∑ i, D i * (G.heatBasis i j)^2 := by
      apply Finset.sum_le_sum
      intro j _
      have hpos : 0 ≤ ∑ z, mass z * (G.heatCoefficients (f z) j)^2 :=
        Finset.sum_nonneg fun z _ => mul_nonneg (hmass z) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right (hspec j) hpos).trans
        (mul_le_mul_of_nonneg_left (hcov' j) (by dsimp [a]; positivity))
    _ = _ := by
      simp only [G.groundedHeat_diag_spectral, Finset.mul_sum, a]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- True ground reachability excludes zero eigenvalues. -/
theorem groundedEigenvalues_pos (hg : G.ReachesGround) (j : I) :
    0 < G.groundedEigenvalues j := by
  apply G.groundedMatrix_hermitian.posDef_iff_eigenvalues_pos.mp _ j
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨G.groundedMatrix_hermitian, fun u hu => ?_⟩
  rw [star_trivial, G.groundedMatrix_mulVec, dotProduct, G.grounded_green]
  exact lt_of_le_of_ne (G.energy_nonneg _) (fun he => hu (G.eq_zero_of_energy_eq_zero hg he.symm))

/-- Pointwise heat expansion in the physical coordinate basis. -/
theorem groundedHeat_mulVec_eq_sum (t : ℝ) (u : I → ℝ) (i : I) :
    (G.groundedHeat t *ᵥ u) i =
      ∑ j, (G.heatBasis i j * G.heatCoefficients u j) * Real.exp (-(t * G.groundedEigenvalues j)) := by
  rw [G.groundedHeat_spectral t, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j _
  have hj := Matrix.mulVec_diagonal (fun k => Real.exp (-(t * G.groundedEigenvalues k)))
    (G.heatCoefficients u) j
  change G.heatBasis i j * _ = _
  change G.heatBasis i j * ((Matrix.diagonal _) *ᵥ G.heatCoefficients u) j = _
  rw [hj]
  ring

/-- The actual coordinate heat trajectory is absolutely integrable
on every late-time interval. -/
theorem groundedHeat_mulVec_integrableOn_Ioi (hg : G.ReachesGround) (u : I → ℝ) (T₀ : ℝ) (i : I) :
    IntegrableOn (fun t => (G.groundedHeat t *ᵥ u) i) (Set.Ioi T₀) := by
  simp_rw [G.groundedHeat_mulVec_eq_sum]
  apply integrable_finsetSum
  intro j _
  have h := (integrableOn_exp_mul_Ioi (a := -G.groundedEigenvalues j)
    (neg_lt_zero.mpr (G.groundedEigenvalues_pos hg j)) T₀).const_mul
      (G.heatBasis i j * G.heatCoefficients u j)
  simpa only [neg_mul, mul_comm (G.groundedEigenvalues j) _] using h

/-- The actual late heat integral is the exact resolvent of the
heated forcing. At time zero this gives the full grounded inverse. -/
theorem grounded_integral_heat_tail (hg : G.ReachesGround) (u : I → ℝ) (T₀ : ℝ) :
    G.grounded (fun i => ∫ t in Set.Ioi T₀, (G.groundedHeat t *ᵥ u) i) =
      G.groundedHeat T₀ *ᵥ u := by
  let a (j : I) := Real.exp (-(T₀ * G.groundedEigenvalues j))
  let w := Matrix.diagonal (fun j => a j / G.groundedEigenvalues j) *ᵥ G.heatCoefficients u
  have hint : (fun i => ∫ t in Set.Ioi T₀, (G.groundedHeat t *ᵥ u) i) = G.heatBasis *ᵥ w := by
    funext i
    simp_rw [G.groundedHeat_mulVec_eq_sum]
    rw [integral_finsetSum]
    · unfold Matrix.mulVec dotProduct
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul]
      have he := integral_exp_mul_Ioi (a := -G.groundedEigenvalues j)
        (neg_lt_zero.mpr (G.groundedEigenvalues_pos hg j)) T₀
      simp only [neg_mul, mul_comm (G.groundedEigenvalues j) T₀, div_neg, neg_div, neg_neg] at he
      have hrewrite : (fun t : ℝ => Real.exp (-(t * G.groundedEigenvalues j))) =
          fun t => Real.exp (-G.groundedEigenvalues j * t) := by funext t; congr 1; ring
      rw [hrewrite]
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (G.groundedEigenvalues_pos hg j))]
      change _ = G.heatBasis i j * w j
      simp only [w, Matrix.mulVec_diagonal, a]
      ring
    · intro j _
      have hj := (integrableOn_exp_mul_Ioi (a := -G.groundedEigenvalues j)
        (neg_lt_zero.mpr (G.groundedEigenvalues_pos hg j)) T₀).const_mul
          (G.heatBasis i j * G.heatCoefficients u j)
      simpa only [neg_mul, mul_comm (G.groundedEigenvalues j) _] using hj
  rw [hint, ← G.groundedMatrix_mulVec, G.groundedMatrix_spectral, G.groundedHeat_spectral,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec w G.heatBasisᵀ G.heatBasis,
    G.heatBasis_transpose_mul, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  congr 1
  funext j
  change (Matrix.diagonal G.groundedEigenvalues *ᵥ w) j =
      (Matrix.diagonal a *ᵥ G.heatCoefficients u) j
  simp only [w, Matrix.mulVec_diagonal]
  field_simp [(G.groundedEigenvalues_pos hg j).ne']

/-- Integrating the heat trajectory commutes with the actual
labelled-edge gradient, including its zero boundary values. -/
theorem gradient_integral_heat_tail (hg : G.ReachesGround) (u : I → ℝ) (T₀ : ℝ) (e : E) :
    G.gradient (zeroExtend (fun i => ∫ t in Set.Ioi T₀, (G.groundedHeat t *ᵥ u) i)) e =
      ∫ t in Set.Ioi T₀, G.gradient (zeroExtend (G.groundedHeat t *ᵥ u)) e := by
  have he (x : I ⊕ T) :
      zeroExtend (fun i => ∫ t in Set.Ioi T₀, (G.groundedHeat t *ᵥ u) i) x =
        ∫ t in Set.Ioi T₀, zeroExtend (G.groundedHeat t *ᵥ u) x := by cases x <;> simp
  have hi (x : I ⊕ T) : IntegrableOn (fun t => zeroExtend (G.groundedHeat t *ᵥ u) x)
      (Set.Ioi T₀) := by
    cases x with
    | inl i => exact G.groundedHeat_mulVec_integrableOn_Ioi hg u T₀ i
    | inr t => simp
  simp only [gradient, he, integral_sub (hi _) (hi _)]

end
end LorentzMirror.Moments.DirectedNetwork
