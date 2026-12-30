import LorentzMirror.Escape.Retention.ProbePrefixBudget

namespace LorentzMirror.Retention

open scoped Classical BigOperators

variable {A : Type*} [Fintype A]

/-- Accumulate the terminal payoff, counting the first stop
prefix as success and ending the experiment at that prefix. -/
noncomputable def probeUntilUnsafe (K : List A → A → ℝ) (stop : List A → Prop)
    (reward : List A → ℝ) : ℕ → List A → ℝ
  | 0, h => reward h
  | n+1, h => if stop h then 1 else ∑ a, K h a * probeUntilUnsafe K stop reward n (a::h)

/-- Kill before deciding at an stop prefix. The prefix itself is
still charged once through the indicator payoff. -/
noncomputable def probeSafeKernel (K : List A → A → ℝ) (stop : List A → Prop)
    (h : List A) (a : A) : ℝ :=
  if stop h then 0 else K h a

theorem probeUntilUnsafe_bounds (K : List A → A → ℝ) (stop : List A → Prop)
    (reward : List A → ℝ) (hn : ∀ h a, 0 ≤ K h a) (hm : ∀ h, ∑ a, K h a ≤ 1)
    (hr : ∀ h, reward h ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (h : List A) :
    probeUntilUnsafe K stop reward n h ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing h with
  | zero => exact hr h
  | succ n ih =>
      unfold probeUntilUnsafe
      split
      · exact ⟨zero_le_one,le_rfl⟩
      · constructor
        · exact Finset.sum_nonneg fun a _ => mul_nonneg (hn h a) (ih (a::h)).1
        · refine (Finset.sum_le_sum (g := K h) fun a _ => ?_).trans (hm h)
          simpa using mul_le_mul_of_nonneg_left (ih (a::h)).2 (hn h a)

theorem probePayoff_le_probeUntilUnsafe (K : List A → A → ℝ) (stop : List A → Prop)
    (reward : List A → ℝ) (hn : ∀ h a, 0 ≤ K h a) (hm : ∀ h, ∑ a, K h a ≤ 1)
    (hr : ∀ h, reward h ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (h : List A) :
    probePayoff K reward n h ≤ probeUntilUnsafe K stop reward n h := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
      by_cases hh : stop h
      · simpa only [probeUntilUnsafe,ite_eq_left hh] using (probePayoff_bounds K reward hn hm hr (n+1) h).2
      · simp only [probePayoff,probeUntilUnsafe,ite_eq_right hh]
        exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih (a::h)) (hn h a)

theorem probeUntilUnsafe_eq_safe_add_charge (K : List A → A → ℝ)
    (stop : List A → Prop) (reward : List A → ℝ) (n : ℕ) (h : List A) :
    let safe := probeSafeKernel K stop
    probeUntilUnsafe K stop reward n h =
      probePayoff safe reward n h + probeCharge safe (fun h => if stop h then 1 else 0) n h := by
  intro safe
  induction n generalizing h with
  | zero => simp [probeUntilUnsafe,probePayoff,probeCharge]
  | succ n ih =>
      by_cases hh : stop h
      · simp [safe,probeSafeKernel,probeUntilUnsafe,probePayoff,probeCharge,hh]
      · simp only [safe,probeSafeKernel,probeUntilUnsafe,probePayoff,probeCharge,hh,
          ite_false,zero_add]
        simp_rw [ih,mul_add,Finset.sum_add_distrib]
        rfl

/-- Comparing two kernels through their common first-stop stop
requires discrepancy control at safe prefixes only. -/
theorem probeUntilUnsafe_le_fresh (F P : List A → A → ℝ) (stop : List A → Prop)
    (reward δ : List A → ℝ) (hF : ∀ h a, 0 ≤ F h a) (hFm : ∀ h, ∑ a, F h a ≤ 1)
    (hP : ∀ h a, 0 ≤ P h a) (hr : ∀ h, reward h ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ h, ¬stop h → (∑ a, max (F h a-P h a) 0) ≤ δ h) (n : ℕ) (h : List A) :
    let S := probeSafeKernel P stop
    let repeatCost h := if stop h then 0 else δ h
    probeUntilUnsafe F stop reward n h ≤
      probeUntilUnsafe P stop reward n h + probeCharge S repeatCost n h := by
  intro S repeatCost
  induction n generalizing h with
  | zero => simp [probeUntilUnsafe,probeCharge]
  | succ n ih =>
      by_cases hh : stop h
      · simp [S,repeatCost,probeSafeKernel,probeUntilUnsafe,probeCharge,hh]
      · let f := fun a => probeUntilUnsafe F stop reward n (a::h)
        let r := fun a => probeUntilUnsafe P stop reward n (a::h)
        let q := fun a => probeCharge S repeatCost n (a::h)
        have hstep (a) : (F h a-P h a)*f a ≤ max (F h a-P h a) 0 := by
          have hf := probeUntilUnsafe_bounds F stop reward hF hFm hr n (a::h)
          exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hf.1).trans
            ((mul_le_mul_of_nonneg_left hf.2 (le_max_right _ _)).trans_eq (mul_one _))
        have hd := (Finset.sum_le_sum fun a _ => hstep a).trans (hδ h hh)
        have hi : (∑ a, P h a*f a) ≤ ∑ a, P h a*(r a+q a) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih (a::h)) (hP h a)
        simp only [probeUntilUnsafe,probeCharge,repeatCost,S,probeSafeKernel,hh,ite_false]
        change (∑ a, F h a*f a) ≤ (∑ a, P h a*r a) +
          (δ h+∑ a, P h a*q a)
        simp only [sub_mul,Finset.sum_sub_distrib] at hd
        simp only [mul_add,Finset.sum_add_distrib] at hi
        linarith only [hd,hi]

/-- First-stop comparison in deterministic-time prefix form.
Only paths reaching a prefix before any earlier stop query can
contribute either of the two error costs. -/
theorem probePayoff_le_fresh_firstUnsafe (F P : List A → A → ℝ) (stop : List A → Prop)
    (reward δ : List A → ℝ) (hF : ∀ h a, 0 ≤ F h a) (hFm : ∀ h, ∑ a, F h a ≤ 1)
    (hP : ∀ h a, 0 ≤ P h a) (hr : ∀ h, reward h ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ h, ¬stop h → (∑ a, max (F h a-P h a) 0) ≤ δ h) (n : ℕ) (h : List A) :
    let S := probeSafeKernel P stop
    probePayoff F reward n h ≤ probePayoff S reward n h +
      (∑ j ∈ Finset.range n, probePayoff S (fun h => if stop h then 1 else 0) j h) +
      ∑ j ∈ Finset.range n, probePayoff S (fun h => if stop h then 0 else δ h) j h := by
  intro S
  have ht := (probePayoff_le_probeUntilUnsafe F stop reward hF hFm hr n h).trans
    (probeUntilUnsafe_le_fresh F P stop reward δ hF hFm hP hr hδ n h)
  rw [probeUntilUnsafe_eq_safe_add_charge] at ht
  simpa only [probeCharge_eq_sum_prefix] using ht

end LorentzMirror.Retention
