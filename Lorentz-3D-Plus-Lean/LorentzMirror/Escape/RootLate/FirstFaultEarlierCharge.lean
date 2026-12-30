import LorentzMirror.Escape.RootLate.WeightedActualContinuation

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

variable {A : Type*} [Fintype A]

/-- Expected count of marked steps in the original law, including
branches that are killed after the marked step. -/
noncomputable def prefixCharge (Q : List A → A → ℝ) (charge : List A → A → Prop) :
    ℕ → List A → ℝ
  | 0, _ => 0
  | n+1, w => ∑ a, Q w a * ((if charge w a then 1 else 0) + prefixCharge Q charge n (w++[a]))

theorem prefixCharge_nonneg (Q : List A → A → ℝ) (charge : List A → A → Prop)
    (hQ : ∀ w a, 0 ≤ Q w a) (n : ℕ) (w : List A) :
    0 ≤ prefixCharge Q charge n w := by
  induction n generalizing w with
  | zero => exact le_rfl
  | succ n ih =>
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hQ _ _)
      (add_nonneg (by split <;> norm_num) (ih _))

theorem prefixFirstFault_le_one (Q : List A → A → ℝ) (safe : List A → Prop)
    (fault : List A → A → Prop) (hQ : ∀ w a, 0 ≤ Q w a) (hrow : ∀ w, ∑ a, Q w a ≤ 1)
    (n : ℕ) (w : List A) :
    prefixFirstFault Q safe fault n w ≤ 1 := by
  induction n generalizing w with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [prefixFirstFault]
    split
    · apply le_trans _ (hrow w)
      refine Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (hQ _ _) ?_
      split
      · exact ih _
      · split <;> norm_num
    · exact zero_le_one

/-- Charge a first fault to a possibly earlier action in the same
route, without conditioning on reaching the fault. -/
theorem prefixFirstFault_le_prefixCharge (Q : List A → A → ℝ)
    (safe : List A → Prop) (fault charge : List A → A → Prop) (seen : List A → Prop)
    (hQ : ∀ w a, 0 ≤ Q w a) (hrow : ∀ w, ∑ a, Q w a ≤ 1)
    (hreceive : ∀ w a, ¬seen w → seen (w++[a]) → charge w a)
    (hfault : ∀ w a, fault w a → seen (w++[a])) (n : ℕ) (w : List A) (hw : ¬seen w) :
    prefixFirstFault Q safe fault n w ≤ prefixCharge Q charge n w := by
  induction n generalizing w with
  | zero => exact le_rfl
  | succ n ih =>
    rw [prefixFirstFault]
    split
    · rw [prefixCharge]
      refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hQ _ _)
      by_cases hs : seen (w++[a])
      · rw [if_pos (hreceive w a hw hs)]
        refine le_trans ?_ (le_add_of_nonneg_right (prefixCharge_nonneg Q charge hQ n _))
        split
        · exact prefixFirstFault_le_one Q safe fault hQ hrow n _
        · split <;> norm_num
      · by_cases hsafe : safe (w++[a])
        · rw [if_pos hsafe]
          exact (ih _ hs).trans (le_add_of_nonneg_left (by split <;> norm_num))
        · simp only [if_neg hsafe,if_neg (fun h => hs (hfault w a h))]
          exact add_nonneg (by split <;> norm_num) (prefixCharge_nonneg Q charge hQ n _)
    · exact prefixCharge_nonneg Q charge hQ _ _

theorem prefixCharge_append_sum (Q : List A → A → ℝ) (charge : List A → A → Prop)
    (n : ℕ) (w : List A) :
    prefixCharge Q charge n w =
      ∑ k ∈ Finset.range n, prefixPayoff Q
        (fun h => ∑ a, Q h a * (if charge h a then 1 else 0)) k w := by
  induction n generalizing w with
  | zero => simp [prefixCharge]
  | succ n ih =>
    rw [prefixCharge,Finset.sum_range_succ']
    simp_rw [mul_add,Finset.sum_add_distrib,ih,Finset.mul_sum]
    rw [add_comm,Finset.sum_comm]
    rfl

end LorentzMirror.Escape.RootLate
