import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators

namespace LorentzMirror.Retention

open scoped Classical BigOperators

variable {A : Type*} [Fintype A]

/-- The accumulated payoff of a finite history-dependent probe. A
subprobability transition accounts for a stopped probe. -/
noncomputable def probePayoff (K : List A → A → ℝ) (reward : List A → ℝ) :
    ℕ → List A → ℝ
  | 0, h => reward h
  | n+1, h => ∑ a, K h a * probePayoff K reward n (a::h)

/-- Sum the discrepancy charges along prefixes of the reference
probe. Stopped prefixes carry zero future mass. -/
noncomputable def probeCharge (K : List A → A → ℝ) (δ : List A → ℝ) :
    ℕ → List A → ℝ
  | 0, _ => 0
  | n+1, h => δ h + ∑ a, K h a * probeCharge K δ n (a::h)

theorem probePayoff_bounds (K : List A → A → ℝ) (reward : List A → ℝ)
    (hK : ∀ h a, 0 ≤ K h a) (hnorm : ∀ h, ∑ a, K h a ≤ 1)
    (hr : ∀ h, reward h ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (h : List A) :
    probePayoff K reward n h ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing h with
  | zero => exact hr h
  | succ n ih =>
    change 0 ≤ (∑ a, K h a * probePayoff K reward n (a::h)) ∧ _ ≤ (1 : ℝ)
    refine ⟨Finset.sum_nonneg fun a _ => mul_nonneg (hK h a) (ih (a::h)).1,?_⟩
    refine (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (ih (a::h)).2 (hK h a)).trans ?_
    simpa using hnorm h

/-- A one-sided finite-probe comparison. The total error is counted
against the fresh prefix law, even though the frozen probe's
transition at a later step can depend on the entire history. -/
theorem probePayoff_le_fresh_add_charge (frozen fresh : List A → A → ℝ)
    (reward δ : List A → ℝ)
    (hF : ∀ h a, 0 ≤ frozen h a) (hFmass : ∀ h, ∑ a, frozen h a ≤ 1)
    (hR : ∀ h a, 0 ≤ fresh h a)
    (hr : ∀ h, reward h ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ h, (∑ a, max (frozen h a-fresh h a) 0) ≤ δ h) :
    ∀ n h, probePayoff frozen reward n h ≤
      probePayoff fresh reward n h + probeCharge fresh δ n h := by
  intro n
  induction n with
  | zero => intro h; simp [probePayoff,probeCharge]
  | succ n ih =>
    intro h
    let F a := probePayoff frozen reward n (a::h)
    let R a := probePayoff fresh reward n (a::h)
    let C a := probeCharge fresh δ n (a::h)
    have hstep (a : A) :
        (frozen h a-fresh h a)*F a ≤ max (frozen h a-fresh h a) 0 := by
      have hfa := probePayoff_bounds frozen reward hF hFmass hr n (a::h)
      calc
        _ ≤ max (frozen h a-fresh h a) 0 * F a :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hfa.1
        _ ≤ max (frozen h a-fresh h a) 0 * 1 :=
          mul_le_mul_of_nonneg_left hfa.2 (le_max_right _ _)
        _ = _ := mul_one _
    have hcouple : (∑ a, (frozen h a-fresh h a)*F a) ≤ δ h :=
      (Finset.sum_le_sum fun a _ => hstep a).trans (hδ h)
    have hi : (∑ a, fresh h a*F a) ≤ ∑ a, fresh h a*(R a+C a) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih (a::h)) (hR h a)
    change (∑ a, frozen h a*F a) ≤ (∑ a, fresh h a*R a) + (δ h+∑ a, fresh h a*C a)
    simp only [sub_mul,Finset.sum_sub_distrib] at hcouple
    simp only [mul_add,Finset.sum_add_distrib] at hi
    linarith only [hcouple,hi]

end LorentzMirror.Retention

namespace LorentzMirror.Retention

open scoped Classical BigOperators

/-- Two departure laws concentrated at the same straight departure
have discrepancy at most the larger of their nonstraight masses. -/
theorem positivePart_discrepancy_le {A : Type*} [Fintype A] (F R : A → ℝ) (straight : A)
    (hF : ∀ a, 0 ≤ F a) (hR : ∀ a, 0 ≤ R a)
    (hnF : ∑ a, F a = 1) (hnR : ∑ a, R a = 1) :
    (∑ a, max (F a-R a) 0) ≤
      max ((Finset.univ.erase straight).sum F) ((Finset.univ.erase straight).sum R) := by
  let T := Finset.univ.erase straight
  have hf : (∑ a ∈ T, F a)+F straight = 1 :=
    (Finset.sum_erase_add Finset.univ F (Finset.mem_univ straight)).trans hnF
  have hr : (∑ a ∈ T, R a)+R straight = 1 :=
    (Finset.sum_erase_add Finset.univ R (Finset.mem_univ straight)).trans hnR
  have hd : F straight-R straight = (∑ a ∈ T, R a)-(∑ a ∈ T, F a) := by linarith
  rw [← Finset.sum_erase_add Finset.univ (fun a => max (F a-R a) 0) (Finset.mem_univ straight),hd]
  have hle : (∑ a ∈ T, max (F a-R a) 0) ≤ ∑ a ∈ T, F a :=
    Finset.sum_le_sum fun a _ => max_le (by linarith [hR a]) (hF a)
  change _ ≤ max (∑ a ∈ T, F a) (∑ a ∈ T, R a)
  refine (add_le_add hle le_rfl).trans ?_
  · rcases le_total (∑ a ∈ T, F a) (∑ a ∈ T, R a) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right h]
      linarith
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left h,add_zero]

end LorentzMirror.Retention
