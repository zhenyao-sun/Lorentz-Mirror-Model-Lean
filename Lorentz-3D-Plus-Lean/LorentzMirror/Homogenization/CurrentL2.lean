import LorentzMirror.Homogenization.IntegratedCurrent
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Finset NormedSpace MeasureTheory
open scoped Matrix Matrix.Norms.Operator NNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The square of a signed row action is bounded by its absolute row
mass times the row-weighted sum of input squares. -/
theorem sq_weighted_row_le (a f : I → ℝ) :
    (∑ j, a j * f j) ^ 2 ≤ (∑ j, |a j|) * ∑ j, |a j| * (f j) ^ 2 := by
  let w (j : I) := Real.sqrt |a j|
  have hw (j : I) : (w j) ^ 2 = |a j| := Real.sq_sqrt (abs_nonneg _)
  have he : (∑ j, w j * (w j * |f j|)) = ∑ j, |a j| * |f j| := by
    apply sum_congr rfl
    intro j _
    rw [← mul_assoc, ← pow_two, hw]
  have he₂ : (∑ j, (w j * |f j|) ^ 2) = ∑ j, |a j| * (f j) ^ 2 := by
    simp_rw [mul_pow, hw, sq_abs]
  have hCS := sum_mul_sq_le_sq_mul_sq Finset.univ w (fun j => w j * |f j|)
  rw [he, he₂] at hCS
  simp_rw [hw] at hCS
  refine (?_ : (∑ j, a j * f j) ^ 2 ≤ (∑ j, |a j| * |f j|) ^ 2).trans hCS
  rw [← sq_abs (∑ j, a j * f j)]
  apply pow_le_pow_left₀ (abs_nonneg _) _ _
  simpa only [abs_mul] using abs_sum_le_sum_abs (fun j => a j * f j) Finset.univ

theorem sum_abs_matrix_row_le_norm (A : Matrix I I ℝ) (i : I) :
    (∑ j : I, |A i j|) ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h : (∑ j, ‖A i j‖₊) ≤ Finset.univ.sup (fun k => ∑ j, ‖A k j‖₊) :=
    le_sup (f := fun k : I => ∑ j, ‖A k j‖₊) (mem_univ i)
  simpa only [NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs] using
    (NNReal.coe_le_coe.mpr h)

/-- A symmetric finite matrix controlled in its absolute-row-sum norm
has the same dimension-free bound on the squared Euclidean norm. -/
theorem symmetric_mulVec_sum_sq_le (A : Matrix I I ℝ) (hs : A.IsSymm) (f : I → ℝ) :
    ∑ i, (A *ᵥ f) i ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, (f i) ^ 2 := by
  have hcol (j : I) : ∑ i, |A i j| ≤ ‖A‖ := by
    exact (sum_congr rfl (fun i _ => congrArg abs (hs.apply i j).symm)).le.trans
      (sum_abs_matrix_row_le_norm A j)
  calc
    _ ≤ ∑ i, ‖A‖ * ∑ j, |A i j| * (f j) ^ 2 := by
      apply sum_le_sum
      intro i _
      exact (sq_weighted_row_le (A i) f).trans (mul_le_mul_of_nonneg_right
        (sum_abs_matrix_row_le_norm A i) (sum_nonneg fun _ _ => by positivity))
    _ = ‖A‖ * ∑ j, (∑ i, |A i j|) * (f j) ^ 2 := by
      rw [← mul_sum, sum_comm]
      simp_rw [sum_mul]
    _ ≤ ‖A‖ * ∑ j, ‖A‖ * (f j) ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) (norm_nonneg _)
    _ = _ := by rw [← mul_sum]; ring

variable {T E : Type*} [Fintype E]

set_option backward.isDefEq.respectTransparency false in
theorem integratedGroundedHeat_isSymm (G : DirectedNetwork I T E) (T₀ : ℝ) :
    (integratedGroundedHeat G T₀).IsSymm := by
  let L : Matrix I I ℝ →L[ℝ] Matrix I I ℝ :=
    { Matrix.transposeLinearEquiv I I ℝ ℝ with
      cont := continuous_matrix fun i j => continuous_id.matrix_elem j i }
  have hf := (continuous_groundedHeat G).intervalIntegrable (μ := volume) 0 T₀
  change L (integratedGroundedHeat G T₀) = _
  unfold integratedGroundedHeat
  calc
    _ = ∫ t in 0..T₀, L (G.groundedHeat t) := (L.intervalIntegral_comp_comm hf).symm
    _ = _ := by
      congr 1
      funext t
      exact G.groundedHeat_symm t

/-- Uniform finite-window polynomial approximation in squared physical
vertex norm. The bound is independent of the number of labelled vertices
and is suitable for per-site (L^2) normalization. -/
theorem integratedGroundedHeat_polynomial_sq {D T₀ ε : ℝ} (hD : 0 ≤ D)
    (hT : 0 ≤ T₀) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {I T E : Type*} [Fintype I] [Nonempty I] [Fintype E] [DecidableEq I]
      (G : DirectedNetwork I T E), (∀ x, G.outDegree x + G.inDegree x ≤ D) →
      ∀ f : I → ℝ,
      ∑ i, (((integratedGroundedHeat G T₀ -
        ∑ n ∈ Finset.range N, integratedHeatCoeff T₀ n • G.groundedMatrix ^ n) *ᵥ f) i) ^ 2 ≤
        ε ^ 2 * ∑ i, (f i) ^ 2 := by
  obtain ⟨N, hN⟩ := integratedGroundedHeat_uniform hD hT hε
  refine ⟨N, ?_⟩
  intro I T E _ _ _ _ G hG f
  let P := ∑ n ∈ Finset.range N, integratedHeatCoeff T₀ n • G.groundedMatrix ^ n
  have hp : P.IsSymm := by
    unfold P Matrix.IsSymm
    rw [Matrix.transpose_sum]
    exact sum_congr rfl fun n _ => ((G.groundedMatrix_symm.pow n).smul _)
  have hsym := (integratedGroundedHeat_isSymm G T₀).sub hp
  exact (symmetric_mulVec_sum_sq_le _ hsym f).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hN G hG).le _) (sum_nonneg fun _ _ => sq_nonneg _))

/-- Each labelled edge charges at most twice the squared value of each
of its endpoints. Terminal values are zero. -/
theorem grounded_gradient_sq_le_degree (G : DirectedNetwork I T E)
    (u : I → ℝ) {D : ℝ} (hG : ∀ x, G.outDegree x + G.inDegree x ≤ D) :
    ∑ e, (G.gradient (DirectedNetwork.zeroExtend u) e) ^ 2 ≤
      2 * D * ∑ x, (u x) ^ 2 := by
  let f : I ⊕ T → ℝ := DirectedNetwork.zeroExtend u
  let w : I → ℝ := fun x => (u x) ^ 2
  have hw (z : I ⊕ T) : DirectedNetwork.zeroExtend w z = (f z) ^ 2 := by
    cases z <;> simp [w, f]
  calc
    _ ≤ ∑ e, 2 * ((f (G.tail e)) ^ 2 + (f (G.head e)) ^ 2) := by
      apply sum_le_sum
      intro e _
      change (f (G.head e) - f (G.tail e)) ^ 2 ≤ _
      nlinarith [sq_nonneg (f (G.head e) + f (G.tail e))]
    _ = 2 * ∑ x, (u x) ^ 2 * (G.outDegree x + G.inDegree x) := by
      rw [← mul_sum, sum_add_distrib]
      simp_rw [← hw]
      have hOut := G.sum_mul_outFlux w (fun _ => 1)
      have hIn := G.sum_mul_inFlux w (fun _ => 1)
      simp only [mul_one] at hOut hIn
      change (∑ x, w x * G.outDegree x) = _ at hOut
      change (∑ x, w x * G.inDegree x) = _ at hIn
      rw [← hOut, ← hIn, ← sum_add_distrib]
      simp [w, mul_add]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      linarith [mul_le_mul_of_nonneg_left (hG x) (sq_nonneg (u x))]

/-- Approximation of the actual finite integrated heat current, with one
polynomial order and error bound valid for all finite grounded volumes. -/
theorem integratedGroundedHeat_current_sq {D T₀ ε : ℝ}
    (hD : 0 ≤ D) (hT : 0 ≤ T₀) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {I T E : Type*} [Fintype I] [Nonempty I] [Fintype E] [DecidableEq I]
      (G : DirectedNetwork I T E), (∀ x, G.outDegree x + G.inDegree x ≤ D) →
      ∀ f : I → ℝ,
      let u := (integratedGroundedHeat G T₀ -
        ∑ n ∈ Finset.range N, integratedHeatCoeff T₀ n • G.groundedMatrix ^ n) *ᵥ f
      (∑ e, (G.gradient (DirectedNetwork.zeroExtend u) e) ^ 2) ≤
        2 * D * ε ^ 2 * ∑ x, (f x) ^ 2 := by
  obtain ⟨N, hN⟩ := integratedGroundedHeat_polynomial_sq hD hT hε
  refine ⟨N, ?_⟩
  intro I T E _ _ _ _ G hG f
  dsimp only
  exact (grounded_gradient_sq_le_degree G _ hG).trans
    ((mul_le_mul_of_nonneg_left (hN G hG f) (by positivity : 0 ≤ 2 * D)).trans_eq (by ring))

end LorentzMirror.Homogenization
