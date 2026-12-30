import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace LorentzMirror.Retention

open scoped BigOperators Classical

variable {P C : Type*} [Fintype P] [Fintype C]

/-- The weight of a retained child after uniformly distributing its parent's
mass across that parent's retained children. -/
noncomputable def refineWeights (parent : C → P) (w : P → ℝ) (c : C) : ℝ :=
  w (parent c) / Fintype.card {a // parent a = parent c}

omit [Fintype P] in
private theorem fiber_card_pos (parent : C → P) (p : P) (h : Function.Surjective parent) :
    0 < Fintype.card {a // parent a = p} := by
  obtain ⟨c, hc⟩ := h p
  exact Fintype.card_pos_iff.mpr ⟨⟨c, hc⟩⟩

/-- A refinement that keeps at least one child per parent conserves mass. -/
theorem sum_refineWeights (parent : C → P) (w : P → ℝ) (h : Function.Surjective parent) :
    ∑ c, refineWeights parent w c = ∑ p, w p := by
  classical
  rw [← Fintype.sum_fiberwise parent]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [refineWeights]
  conv_lhs =>
    enter [2, c]
    rw [c.property]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card {a // parent a = p} : ℝ) ≠ 0 := by
    exact_mod_cast (fiber_card_pos parent p h).ne'
  field_simp

/-- The exact squared mass after a refinement, including the effect of a
missing child on the denominator. -/
theorem sum_refineWeights_sq (parent : C → P) (w : P → ℝ) (h : Function.Surjective parent) :
    ∑ c, (refineWeights parent w c)^2 =
      ∑ p, (w p)^2 / Fintype.card {a // parent a = p} := by
  classical
  rw [← Fintype.sum_fiberwise parent]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [refineWeights]
  conv_lhs =>
    enter [2, c]
    rw [c.property]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card {a // parent a = p} : ℝ) ≠ 0 := by
    exact_mod_cast (fiber_card_pos parent p h).ne'
  field_simp

/-- Retaining at least `r` children at every parent contracts squared mass by
`1/r`. This is the term used for the face errors in the retained current. -/
theorem sum_refineWeights_sq_le (parent : C → P) (w : P → ℝ) {r : ℕ}
    (hr : 0 < r) (h : ∀ p, r ≤ Fintype.card {a // parent a = p}) :
    ∑ c, (refineWeights parent w c)^2 ≤ (∑ p, (w p)^2) / r := by
  classical
  have hsurj : Function.Surjective parent := by
    intro p
    obtain ⟨⟨c, hc⟩⟩ := Fintype.card_pos_iff.mp (hr.trans_le (h p))
    exact ⟨c, hc⟩
  rw [sum_refineWeights_sq parent w hsurj, div_eq_mul_inv (∑ p, (w p)^2), Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => div_le_div_of_nonneg_left (sq_nonneg _)
    (by exact_mod_cast hr) (by exact_mod_cast h p)

/-- The uniform descendant weight after successively refining over good children. -/
noncomputable def descendantWeights {L : ℕ → Type*} [∀ j, Fintype (L j)]
    (parent : ∀ j, L (j + 1) → L j) (start : L 0 → ℝ) : (j : ℕ) → L j → ℝ
  | 0 => start
  | j + 1 => refineWeights (parent j) (descendantWeights parent start j)

/-- Iterating good-child refinement gives the exponential squared-mass term
in the retained hierarchy. Apply with `r = b^d - 1` and unit initial mass. -/
theorem descendantWeights_sq_le {L : ℕ → Type*} [∀ j, Fintype (L j)]
    (parent : ∀ j, L (j + 1) → L j) (start : L 0 → ℝ) {r : ℕ} (hr : 0 < r)
    (h : ∀ j p, r ≤ Fintype.card {a // parent j a = p}) (j : ℕ) :
    ∑ c, (descendantWeights parent start j c)^2 ≤ (∑ p, (start p)^2) / (r : ℝ)^j := by
  induction j with
  | zero => simp [descendantWeights]
  | succ j ih =>
    calc
      _ ≤ (∑ c, (descendantWeights parent start j c)^2) / r :=
        sum_refineWeights_sq_le (parent j) _ hr (h j)
      _ ≤ ((∑ p, (start p)^2) / (r : ℝ)^j) / r :=
        div_le_div_of_nonneg_right ih (by exact_mod_cast hr.le)
      _ = _ := by rw [div_div, pow_succ]

end LorentzMirror.Retention
