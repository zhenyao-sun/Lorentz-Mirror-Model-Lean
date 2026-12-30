import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma

open scoped BigOperators

namespace LorentzMirror.Moments

noncomputable section

/-- The deterministic convexity step for the square function at exponent
41/20. The factor with exponent 1/40 is the duration cost. -/
theorem square_function_41_20 {n : ℕ} (a : Fin n → ℝ) :
    (∑ i, (a i) ^ 2) ^ (41 / 40 : ℝ) ≤
      (n : ℝ) ^ (1 / 40 : ℝ) * ∑ i, |a i| ^ (41 / 20 : ℝ) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    Finset.univ (f := fun i => (a i) ^ 2) (p := 41 / 40) (by norm_num)
    (fun i _ => sq_nonneg (a i))
  have ht (i : Fin n) : ((a i) ^ 2) ^ (41 / 40 : ℝ) = |a i| ^ (41 / 20 : ℝ) := by
    rw [← sq_abs (a i), ← Real.rpow_two |a i|, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  simpa only [ht, Finset.card_univ, Fintype.card_fin,
    show (41 / 40 - 1 : ℝ) = 1 / 40 by norm_num] using h

/-- Apply Hölder on the traversal measure of finite stopped prefixes. The
weights are arbitrary nonnegative masses, so these estimates use the summed
source law directly, without renormalizing by the number of sources. -/
theorem traversal_square_function_41_20 {P : Type*} [Fintype P]
    (weight : P → ℝ) (T : P → ℕ) (a : ∀ x : P, Fin (T x) → ℝ)
    (hw : ∀ x, 0 ≤ weight x) :
    (∑ x, weight x * (∑ i, (a x i) ^ 2) ^ (41 / 40 : ℝ)) ≤
      (∑ x, weight x * (T x : ℝ) ^ 2) ^ (1 / 40 : ℝ) *
        (∑ x, weight x * ∑ i, |a x i| ^ (82 / 39 : ℝ)) ^ (39 / 40 : ℝ) := by
  let S := Σ x : P, Fin (T x)
  let f (i : S) := (weight i.1 * (T i.1 : ℝ)) ^ (1 / 40 : ℝ)
  let g (i : S) := (weight i.1 * |a i.1 i.2| ^ (82 / 39 : ℝ)) ^ (39 / 40 : ℝ)
  have hf (i : S) : 0 ≤ weight i.1 * (T i.1 : ℝ) := mul_nonneg (hw _) (by positivity)
  have hg (i : S) : 0 ≤ weight i.1 * |a i.1 i.2| ^ (82 / 39 : ℝ) :=
    mul_nonneg (hw _) (Real.rpow_nonneg (abs_nonneg _) _)
  have h₁ (i : S) : |f i| ^ (40 : ℝ) = weight i.1 * (T i.1 : ℝ) := by
    rw [show f i = _ from rfl, abs_of_nonneg (Real.rpow_nonneg (hf i) _),
      ← Real.rpow_mul (hf i)]
    norm_num
  have h₂ (i : S) : |g i| ^ (40 / 39 : ℝ) = weight i.1 * |a i.1 i.2| ^ (82 / 39 : ℝ) := by
    rw [show g i = _ from rfl, abs_of_nonneg (Real.rpow_nonneg (hg i) _),
      ← Real.rpow_mul (hg i)]
    norm_num
  have hfg (i : S) :
      f i * g i = weight i.1 * ((T i.1 : ℝ) ^ (1 / 40 : ℝ) * |a i.1 i.2| ^ (41 / 20 : ℝ)) := by
    dsimp only [f, g]
    rw [Real.mul_rpow (hw _) (by positivity), Real.mul_rpow (hw _) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), show (82 / 39 : ℝ) * (39 / 40) = 41 / 20 by norm_num]
    calc
      _ = (weight i.1 ^ (1 / 40 : ℝ) * weight i.1 ^ (39 / 40 : ℝ)) *
          ((T i.1 : ℝ) ^ (1 / 40 : ℝ) * |a i.1 i.2| ^ (41 / 20 : ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg (hw _) (by norm_num : (0 : ℝ) ≤ 1 / 40)
          (by norm_num : (0 : ℝ) ≤ 39 / 40), show (1 / 40 + 39 / 40 : ℝ) = 1 by norm_num,
          Real.rpow_one]
  have hconj : Real.HolderConjugate 40 (40 / 39) := by norm_num [Real.HolderConjugate, Real.holderTriple_iff]
  have hh := Real.inner_le_Lp_mul_Lq Finset.univ f g hconj
  simp only [h₁, h₂, hfg, show (1 / (40 / 39) : ℝ) = 39 / 40 by norm_num] at hh
  dsimp only [S] at hh
  simp only [Fintype.sum_sigma] at hh
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hh
  refine le_trans (Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (square_function_41_20 (a x)) (hw x)) ?_
  simpa only [pow_two] using hh

end

end LorentzMirror.Moments
