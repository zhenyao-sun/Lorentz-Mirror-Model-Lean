import LorentzMirror.Escape.RootLate.PrefixComparison

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

variable {A J : Type*} [Fintype A] [Fintype J]

/-- The unnormalized mass of one first-unsafe class, observed at its
entrance step. A killed or already stopped branch makes no further
contribution. -/
noncomputable def prefixFirstFault (Q : List A → A → ℝ) (safe : List A → Prop)
    (fault : List A → A → Prop) : ℕ → List A → ℝ
  | 0, _ => 0
  | n+1, w =>
    if safe w then ∑ a, Q w a *
      (if safe (w++[a]) then prefixFirstFault Q safe fault n (w++[a])
       else if fault w a then 1 else 0)
    else 0

theorem prefixFirstFault_nonneg (Q : List A → A → ℝ) (safe : List A → Prop)
    (fault : List A → A → Prop) (hQ : ∀ w a, 0 ≤ Q w a) (n : ℕ) (w : List A) :
    0 ≤ prefixFirstFault Q safe fault n w := by
  induction n generalizing w with
  | zero => exact le_rfl
  | succ n ih =>
    rw [prefixFirstFault]
    split
    · apply Finset.sum_nonneg
      intro a _
      apply mul_nonneg (hQ _ _)
      split
      · exact ih _
      · split <;> norm_num
    · exact le_rfl

/-- Survival and first-unsafe entrance costs dominate the stopped law.
The cover only has to hold along positive-weight prefixes. This
permits zero-mass reflections and killed exterior arms to be ignored,
without modifying the routed fresh kernel. -/
theorem prefixPayoffUntil_firstFault_le (Q : List A → A → ℝ) (safe context : List A → Prop)
    (terminal : List A → ℝ) (fault : J → List A → A → Prop)
    (hQ : ∀ w a, 0 ≤ Q w a) (hterminal : ∀ w, 0 ≤ terminal w)
    (hcontext : ∀ w a, context w → safe w → 0 < Q w a → context (w++[a]))
    (hcover : ∀ w a, context w → safe w → 0 < Q w a → ¬safe (w++[a]) → ∃ j, fault j w a)
    (n : ℕ) (w : List A) (hw : context w) (hs : safe w) :
    prefixPayoffUntil Q safe terminal n w ≤
      prefixPayoff Q terminal n w + ∑ j, prefixFirstFault Q safe (fault j) n w := by
  have hterm (n : ℕ) (w : List A) : 0 ≤ prefixPayoff Q terminal n w := by
    induction n generalizing w with
    | zero => exact hterminal _
    | succ n ih =>
      exact Finset.sum_nonneg fun a _ => mul_nonneg (hQ _ _) (ih _)
  induction n generalizing w with
  | zero => simp [prefixPayoffUntil,prefixPayoff,prefixFirstFault,hs]
  | succ n ih =>
    simp only [prefixPayoffUntil,prefixPayoff,prefixFirstFault,if_pos hs]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a _
    rw [← Finset.mul_sum,← mul_add]
    by_cases hq : 0 < Q w a
    · apply mul_le_mul_of_nonneg_left _ hq.le
      by_cases ht : safe (w++[a])
      · simp only [if_pos ht]
        exact ih (w++[a]) (hcontext w a hw hs hq) ht
      · have hpay : prefixPayoffUntil Q safe terminal n (w++[a]) = 1 := by
          cases n <;> simp [prefixPayoffUntil,ht]
        obtain ⟨j,hj⟩ := hcover w a hw hs hq ht
        have hsum : (1 : ℝ) ≤ ∑ j, if fault j w a then 1 else 0 := by
          have h := Finset.single_le_sum
            (fun i (_ : i ∈ (Finset.univ : Finset J)) =>
              show 0 ≤ (if fault i w a then 1 else 0 : ℝ) by split <;> norm_num)
            (Finset.mem_univ j)
          simpa only [if_pos hj] using h
        rw [hpay]
        simp only [if_neg ht]
        exact hsum.trans (le_add_of_nonneg_left (hterm _ _))
    · have he : Q w a = 0 := le_antisymm (le_of_not_gt hq) (hQ _ _)
      simp [he]

end LorentzMirror.Escape.RootLate
