module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Lorentz.Adaptive

open Polynomial

private theorem endpoint_derivative_le_of_pos {P : ℝ[X]} {b : ℕ} {M : ℝ}
    (hM : 0 < M) (hP : P.natDegree ≤ b)
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.eval x ∧ P.eval x ≤ M) :
    P.derivative.eval 0 ≤ M * (b : ℝ) ^ 2 := by
  let affine : ℝ[X] := C (1 / 2 : ℝ) - C (1 / 2 : ℝ) * X
  let centered : ℝ[X] := 1 - C (2 / M) * P.comp affine
  have ha : affine.natDegree ≤ 1 := by
    dsimp [affine]
    exact (natDegree_sub_le _ _).trans <| max_le
      (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le)
  have hc : centered.degree ≤ (b : WithBot ℕ) := by
    dsimp [centered]
    apply degree_le_of_natDegree_le
    exact (natDegree_sub_le _ _).trans <| max_le (by simp) <|
      (natDegree_C_mul_le _ _).trans <|
        natDegree_comp_le.trans (by simpa using Nat.mul_le_mul hP ha)
  have hab (x : ℝ) : affine.eval x = (1 - x) / 2 := by
    simp [affine]
    ring
  have hn (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |centered.eval x| ≤ 1 := by
    obtain ⟨hl, hu⟩ := hx
    obtain ⟨hlo, hhi⟩ := hbound ((1 - x) / 2) ⟨by linarith, by linarith⟩
    have hmlo : 0 ≤ (2 / M) * P.eval ((1 - x) / 2) :=
      mul_nonneg (by positivity) hlo
    have hmhi : (2 / M) * P.eval ((1 - x) / 2) ≤ 2 := by
      calc
        _ ≤ (2 / M) * M := mul_le_mul_of_nonneg_left hhi (by positivity)
        _ = 2 := div_mul_cancel₀ _ hM.ne'
    simp only [centered, eval_sub, eval_one, eval_mul, eval_C, eval_comp, hab]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcheb := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k := 1) (x := 1) le_rfl hc hn
  have hderiv : centered.derivative.eval 1 = P.derivative.eval 0 / M := by
    simp [centered, affine, derivative_comp]
    ring
  simp only [Function.iterate_one, hderiv, Chebyshev.derivative_T_eval_one, Int.cast_natCast]
    at hcheb
  simpa [mul_comm] using (div_le_iff₀ hM).mp hcheb

/-- The one-sided Markov polynomial bound at zero, with the interval and range normalized
as in the finite-product concentration argument. -/
theorem endpoint_derivative_le {P : ℝ[X]} {b : ℕ} {M : ℝ}
    (hP : P.natDegree ≤ b)
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.eval x ∧ P.eval x ≤ M) :
    P.derivative.eval 0 ≤ M * (b : ℝ) ^ 2 := by
  have hM : 0 ≤ M := by
    obtain ⟨hl, hu⟩ := hbound 0 (by simp)
    exact hl.trans hu
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / ((b : ℝ) ^ 2 + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hpos := endpoint_derivative_le_of_pos (add_pos_of_nonneg_of_pos hM hδ) hP
    (fun x hx => ⟨(hbound x hx).1, (hbound x hx).2.trans (le_add_of_nonneg_right hδ.le)⟩)
  have he : δ * (b : ℝ) ^ 2 ≤ ε := by
    have hden : 0 < (b : ℝ) ^ 2 + 1 := by positivity
    have hcancel : δ * ((b : ℝ) ^ 2 + 1) = ε := div_mul_cancel₀ ε hden.ne'
    nlinarith [hδ.le]
  linarith

end Lorentz.Adaptive
