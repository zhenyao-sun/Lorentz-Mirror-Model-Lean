import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

namespace LorentzMirror.Retention

open scoped BigOperators Classical

/-- Propagate the mass of an unrestricted-length successful probe through
one step of the killed fresh walk. The kernel is indexed by start and end. -/
noncomputable def propagateMass {E : Type*} [Fintype E]
    (kernel : E → E → ℝ) (mass : E → ℝ) (y : E) : ℝ :=
  ∑ x, mass x * kernel x y

/-- Column substochasticity preserves the maximal atom of the
unrenormalized surviving mass. -/
theorem propagateMass_le {E : Type*} [Fintype E] (kernel : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ kernel x y) (hcol : ∀ y, ∑ x, kernel x y ≤ 1)
    (mass : E → ℝ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ x, mass x ≤ C) (y : E) :
    propagateMass kernel mass y ≤ C := by
  calc
    _ ≤ ∑ x, C * kernel x y := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (hm x) (hK x y)
    _ = C * ∑ x, kernel x y := (Finset.mul_sum _ _ _).symm
    _ ≤ C := by simpa using mul_le_mul_of_nonneg_left (hcol y) hC

/-- When successful length vectors determine distinct initial arrivals, an
atom of the successful marginal is bounded by the largest weight of one
length vector divided by the total success mass. -/
theorem successful_endpoint_atom_le {L E : Type*} [Fintype L]
    (endpoint : L → E) (hinj : Function.Injective endpoint) (w : L → ℝ)
    (q c : ℝ) (hc : 0 < c) (hq : 0 ≤ q)
    (hw : ∀ l, 0 ≤ w l ∧ w l ≤ q) (hs : c ≤ ∑ l, w l) (y : E) :
    (∑ l, if endpoint l = y then w l else 0) / (∑ l, w l) ≤ q / c := by
  have hpos : 0 < ∑ l, w l := hc.trans_le hs
  have hatom : (∑ l, if endpoint l = y then w l else 0) ≤ q := by
    by_cases hm : y ∈ Set.range endpoint
    · obtain ⟨l, rfl⟩ := hm
      simp only [hinj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact (hw l).2
    · have h : ∀ l, ¬ endpoint l = y := fun l he => hm ⟨l, he⟩
      simp [h, hq]
  exact (div_le_div_of_nonneg_right hatom hpos.le).trans
    (div_le_div_of_nonneg_left hq hc hs)

/-- After averaging over successful lengths, the bound persists at every
later deterministic step of the killed walk. -/
theorem averaged_atom_le_iterate {E : Type*} [Fintype E] (kernel : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ kernel x y) (hcol : ∀ y, ∑ x, kernel x y ≤ 1)
    (mass : E → ℝ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ x, mass x ≤ C) (n : ℕ) (y : E) :
    (propagateMass kernel)^[n] mass y ≤ C := by
  induction n generalizing y with
  | zero => exact hm y
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact propagateMass_le kernel hK hcol _ C hC ih y

end LorentzMirror.Retention
