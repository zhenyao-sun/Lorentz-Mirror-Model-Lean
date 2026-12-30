import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

variable {A : Type*} [Fintype A]

/-- Finite-prefix propagation of a payoff. An absorbed transition is
represented by missing row mass. -/
noncomputable def prefixPayoff (P : List A → A → ℝ) (terminal : List A → ℝ) :
    ℕ → List A → ℝ
  | 0, h => terminal h
  | n+1, h => ∑ a, P h a * prefixPayoff P terminal n (h ++ [a])

/-- In the comparison, the first unsafe prefix pays one and stops.
Thus the fresh payoff includes both survival and an unsafe-prefix cost. -/
noncomputable def prefixPayoffUntil (Q : List A → A → ℝ)
    (safe : List A → Prop) (terminal : List A → ℝ) :
    ℕ → List A → ℝ
  | 0, h => if safe h then terminal h else 1
  | n+1, h => if safe h then
      ∑ a, Q h a * prefixPayoffUntil Q safe terminal n (h ++ [a])
    else 1

theorem prefixPayoff_bounds (P : List A → A → ℝ) (terminal : List A → ℝ)
    (hP : ∀ h a, 0 ≤ P h a) (hrows : ∀ h, ∑ a, P h a ≤ 1)
    (hterminal : ∀ h, terminal h ∈ Set.Icc 0 1) (n : ℕ) (h : List A) :
    prefixPayoff P terminal n h ∈ Set.Icc 0 1 := by
  induction n generalizing h with
  | zero => exact hterminal h
  | succ n ih =>
    change 0 ≤ (∑ a, P h a * prefixPayoff P terminal n (h ++ [a])) ∧
      (∑ a, P h a * prefixPayoff P terminal n (h ++ [a])) ≤ 1
    exact ⟨Finset.sum_nonneg fun a _ => mul_nonneg (hP h a) (ih _).1,
      (Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (hP h a) (ih _).2).trans (hrows h)⟩

/-- A safe-prefix comparison with a deterministic remaining-error budget.
The local loss is measured only on the shared safe prefix. Unsafe paths
are charged in the entire fresh comparison law, once at first entry. -/
theorem prefixPayoff_le_until_add_budget (P Q : List A → A → ℝ) (safe : List A → Prop)
    (terminal : List A → ℝ) (cost budget : List A → ℝ)
    (hP : ∀ h a, 0 ≤ P h a) (hpRows : ∀ h, ∑ a, P h a ≤ 1)
    (hQ : ∀ h a, 0 ≤ Q h a) (hqRows : ∀ h, ∑ a, Q h a ≤ 1)
    (hterminal : ∀ h, terminal h ∈ Set.Icc 0 1) (hbudget : ∀ h, 0 ≤ budget h)
    (hloss : ∀ h, safe h → (∑ a, max (P h a-Q h a) 0) ≤ cost h)
    (hspend : ∀ h a, safe h → cost h+budget (h ++ [a]) ≤ budget h)
    (hcost : ∀ h, safe h → cost h ≤ budget h) (n : ℕ) (h : List A) :
    prefixPayoff P terminal n h ≤ prefixPayoffUntil Q safe terminal n h + budget h := by
  classical
  induction n generalizing h with
  | zero =>
    by_cases hs : safe h
    · simp [prefixPayoff,prefixPayoffUntil,hs,hbudget]
    · simp only [prefixPayoff,prefixPayoffUntil,ite_eq_right hs]
      exact (hterminal h).2.trans (le_add_of_nonneg_right (hbudget h))
  | succ n ih =>
    by_cases hs : safe h
    · have hrem : 0 ≤ budget h-cost h := sub_nonneg.mpr (hcost h hs)
      have hop (a : A) :
          (P h a-Q h a)*prefixPayoff P terminal n (h ++ [a]) ≤ max (P h a-Q h a) 0 := by
        have hh := prefixPayoff_bounds P terminal hP hpRows hterminal n (h ++ [a])
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.1).trans
          (mul_le_of_le_one_right (le_max_right _ _) hh.2)
      have hqFold : (∑ a, Q h a * prefixPayoff P terminal n (h ++ [a])) ≤
          (∑ a, Q h a * prefixPayoffUntil Q safe terminal n (h ++ [a])) + (budget h-cost h) := by
        calc
          _ ≤ ∑ a, Q h a * (prefixPayoffUntil Q safe terminal n (h ++ [a]) + (budget h-cost h)) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
              ((ih (h ++ [a])).trans (add_le_add_right (le_sub_iff_add_le'.mpr (hspend h a hs)) _)) (hQ h a)
          _ = (∑ a, Q h a * prefixPayoffUntil Q safe terminal n (h ++ [a])) +
              (∑ a, Q h a)*(budget h-cost h) := by simp_rw [mul_add,Finset.sum_add_distrib,Finset.sum_mul]
          _ ≤ _ := add_le_add_right (mul_le_of_le_one_left hrem (hqRows h)) _
      simp only [prefixPayoff,prefixPayoffUntil,ite_eq_left hs]
      calc
        _ = (∑ a, Q h a * prefixPayoff P terminal n (h ++ [a])) +
            ∑ a, (P h a-Q h a)*prefixPayoff P terminal n (h ++ [a]) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro a _
          ring
        _ ≤ ((∑ a, Q h a * prefixPayoffUntil Q safe terminal n (h ++ [a])) +
            (budget h-cost h)) + cost h :=
          add_le_add hqFold ((Finset.sum_le_sum fun a _ => hop a).trans (hloss h hs))
        _ = _ := by ring
    · rw [prefixPayoffUntil,ite_eq_right hs]
      exact (prefixPayoff_bounds P terminal hP hpRows hterminal (n+1) h).2.trans
        (le_add_of_nonneg_right (hbudget h))

end LorentzMirror.Escape.RootLate
