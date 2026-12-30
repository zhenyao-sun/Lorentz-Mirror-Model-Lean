import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

open NormedSpace
open scoped BigOperators Matrix NNReal

namespace LorentzMirror.Moments

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A nonnegative matrix that can lose mass to a cemetery state. -/
def SubMarkov (P : Matrix I I ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ ∀ x, (∑ y, P x y) ≤ 1

theorem SubMarkov.one : SubMarkov (1 : Matrix I I ℝ) := by
  constructor
  · intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · intro i
    simp [Matrix.one_apply]

theorem SubMarkov.mul {A B : Matrix I I ℝ} (hA : SubMarkov A) (hB : SubMarkov B) :
    SubMarkov (A * B) := by
  constructor
  · intro i j
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hA.1 i k) (hB.1 k j)
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    refine (Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hB.2 k) (hA.1 i k))).trans ?_
    simpa only [mul_one] using hA.2 i

theorem SubMarkov.pow {P : Matrix I I ℝ} (hP : SubMarkov P) (n : ℕ) :
    SubMarkov (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact SubMarkov.one
  | succ n ih => rw [pow_succ]; exact ih.mul hP

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem matrixExp_uniformized_entry (P : Matrix I I ℝ) (s : ℝ) (i j : I) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * s ^ n) * (P ^ n) i j)
      (exp (s • P) i j) := by
  have h : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * s ^ n) • P ^ n) (exp (s • P)) := by
    simpa only [smul_pow, smul_smul] using exp_series_hasSum_exp' (𝕂 := ℝ) (s • P)
  let ev : Matrix I I ℝ →+ ℝ :=
    { toFun := fun B => B i j, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hbound (B : Matrix I I ℝ) : ‖B i j‖ ≤ ‖B‖ := by
    rw [Matrix.linfty_opNorm_def]
    exact_mod_cast
      ((Finset.single_le_sum (fun k _ => show (0 : ℝ≥0) ≤ ‖B i k‖₊ from bot_le)
        (Finset.mem_univ j)).trans (Finset.le_sup (f := fun k => ∑ l, ‖B k l‖₊) (Finset.mem_univ i)))
  have he : Continuous ev := by
    apply (show LipschitzWith 1 ev from LipschitzWith.of_dist_le_mul (fun B C => ?_)).continuous
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    exact hbound (B - C)
  exact h.map ev he

private theorem exp_smul_identity (s : ℝ) :
    exp (s • (1 : Matrix I I ℝ)) = (Real.exp s) • (1 : Matrix I I ℝ) := by
  rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
    Real.exp_eq_exp_ℝ]
  open scoped Matrix.Norms.Operator in
  exact (algebraMap_exp_comm (𝔸 := Matrix I I ℝ) s).symm

/-- Uniformization of a substochastic finite transition gives a nonnegative
heat kernel whose rows still have mass at most one. -/
theorem uniformized_heat_subMarkov {P : Matrix I I ℝ} (hP : SubMarkov P) {s : ℝ}
    (hs : 0 ≤ s) : SubMarkov (exp (s • (P - 1))) := by
  have hex : exp (s • (P - 1)) = (Real.exp (-s)) • exp (s • P) := by
    rw [smul_sub, sub_eq_neg_add, ← neg_smul]
    rw [Matrix.exp_add_of_commute _ _ (((Commute.one_left (s • P)).smul_left (-s)))]
    rw [exp_smul_identity, Matrix.smul_mul, one_mul]
  let c (n : ℕ) := (n.factorial : ℝ)⁻¹ * s ^ n
  have hc (n : ℕ) : 0 ≤ c n := by dsimp [c]; positivity
  have hentry (i j : I) : HasSum (fun n => c n * (P ^ n) i j) (exp (s • P) i j) :=
    matrixExp_uniformized_entry P s i j
  have hscalar : HasSum c (Real.exp s) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [c, smul_eq_mul] using exp_series_hasSum_exp' (𝕂 := ℝ) s
  rw [hex]
  constructor
  · intro i j
    change 0 ≤ Real.exp (-s) * exp (s • P) i j
    apply mul_nonneg (Real.exp_pos _).le
    rw [← (hentry i j).tsum_eq]
    exact tsum_nonneg fun n => mul_nonneg (hc n) ((hP.pow n).1 i j)
  · intro i
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hrow : HasSum (fun n => ∑ j, c n * (P ^ n) i j) (∑ j, exp (s • P) i j) :=
      hasSum_sum (fun j _ => hentry i j)
    have hbound : (∑ j, exp (s • P) i j) ≤ Real.exp s := by
      rw [← hrow.tsum_eq, ← hscalar.tsum_eq]
      apply hrow.summable.tsum_le_tsum _ hscalar.summable
      intro n
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (hc n) ((hP.pow n).2 i)
    exact (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])

/-- A matrix with nonpositive off-diagonals and nonnegative row sums
generates a substochastic heat semigroup. -/
theorem heat_subMarkov_of_generator (D : Matrix I I ℝ)
    (hoff : ∀ i j, i ≠ j → D i j ≤ 0) (hrow : ∀ i, 0 ≤ ∑ j, D i j)
    {t : ℝ} (ht : 0 ≤ t) : SubMarkov (exp ((-t) • D)) := by
  let c := 1 + ∑ i, |D i i|
  have hc : 0 < c := by
    dsimp [c]
    have hnon := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (D i i))
    linarith
  let P : Matrix I I ℝ := 1 - c⁻¹ • D
  have hP : SubMarkov P := by
    constructor
    · intro i j
      change 0 ≤ (1 : Matrix I I ℝ) i j - c⁻¹ * D i j
      by_cases h : i = j
      · subst j
        simp only [Matrix.one_apply, ite_true, sub_nonneg]
        have hle := (le_abs_self (D i i)).trans
          (Finset.single_le_sum (fun k _ => abs_nonneg (D k k)) (Finset.mem_univ i))
        have hd : D i i ≤ c := by dsimp [c]; linarith
        calc
          _ ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hc.le)
          _ = 1 := inv_mul_cancel₀ hc.ne'
      · simp only [Matrix.one_apply, ite_eq_right h, zero_sub, neg_nonneg]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hc.le) (hoff i j h)
    · intro i
      change (∑ j : I, ((1 : Matrix I I ℝ) i j - c⁻¹ * D i j)) ≤ 1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsum : (∑ j, (1 : Matrix I I ℝ) i j) = 1 := by simp [Matrix.one_apply]
      rw [hsum]
      exact sub_le_self (1 : ℝ) (mul_nonneg (inv_nonneg.mpr hc.le) (hrow i))
  have he : (t * c) • (P - 1) = (-t) • D := by
    ext i j
    change (t * c) * (((1 : Matrix I I ℝ) i j - c⁻¹ * D i j) - (1 : Matrix I I ℝ) i j) =
      -t * D i j
    rw [sub_sub_cancel_left]
    ring_nf
    field_simp [hc.ne']
  rw [← he]
  exact uniformized_heat_subMarkov hP (mul_nonneg ht hc.le)

/-- Jensen's inequality for a row with a cemetery payoff of zero. -/
theorem SubMarkov.row_rpow {P : Matrix I I ℝ} (hP : SubMarkov P)
    {r : ℝ} (hr : 1 ≤ r) (u : I → ℝ) (i : I) :
    |(P *ᵥ u) i| ^ r ≤ ∑ j, P i j * |u j| ^ r := by
  let w : Option I → ℝ := fun j => j.elim (1 - ∑ k, P i k) (P i)
  let z : Option I → ℝ := fun j => j.elim 0 (fun j => |u j|)
  have h₀ (j : Option I) : 0 ≤ w j := by
    cases j with
    | none => exact sub_nonneg.mpr (hP.2 i)
    | some j => exact hP.1 i j
  have h₁ : ∑ j, w j = 1 := by rw [Fintype.sum_option]; dsimp [w]; ring
  have hz (j : Option I) : z j ∈ Set.Ici 0 := by
    change 0 ≤ z j
    cases j with
    | none => exact le_rfl
    | some j => exact abs_nonneg (u j)
  have hh := (convexOn_rpow hr).map_sum_le (t := Finset.univ) (w := w) (p := z)
    (fun j _ => h₀ j) h₁ (fun j _ => hz j)
  simp only [smul_eq_mul, Fintype.sum_option, w, z, Option.elim_none, Option.elim_some, mul_zero,
    zero_add, Real.zero_rpow (by linarith : r ≠ 0)] at hh
  apply (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith : 0 ≤ r)).trans hh
  simpa only [Matrix.mulVec, dotProduct, abs_mul, abs_of_nonneg (hP.1 i _)] using
    (Finset.abs_sum_le_sum_abs (fun j => P i j * u j) Finset.univ)

/-- Symmetry turns the row inequality into an unweighted power contraction
over all the interior vertices. -/
theorem SubMarkov.rpow_contraction {P : Matrix I I ℝ} (hP : SubMarkov P)
    (hS : P.IsSymm) {r : ℝ} (hr : 1 ≤ r) (u : I → ℝ) :
    (∑ i, |(P *ᵥ u) i| ^ r) ≤ ∑ i, |u i| ^ r := by
  refine (Finset.sum_le_sum fun i _ => hP.row_rpow hr u i).trans ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have hj : (∑ i, P i j) ≤ 1 := by
    simp only [hS.apply j]
    exact hP.2 j
  exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) hj

/-- The scalar spectral estimate underlying the (L^2) heat-current
bound. It applies to every nonnegative grounded eigenvalue. -/
theorem heat_eigenvalue_bound {t a : ℝ} (ht : 0 < t) :
    a * Real.exp (-2 * t * a) ≤ t⁻¹ * Real.exp (-t * a) := by
  have h : a ≤ t⁻¹ * Real.exp (t * a) := by
    rw [mul_comm (t⁻¹), ← div_eq_mul_inv]
    apply (le_div_iff₀ ht).2
    simpa only [mul_comm] using
      (show t * a ≤ Real.exp (t * a) by linarith [Real.add_one_le_exp (t * a)])
  calc
    _ ≤ (t⁻¹ * Real.exp (t * a)) * Real.exp (-2 * t * a) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

end LorentzMirror.Moments
