import Mathlib.Dynamics.PeriodicPts.Lemmas

namespace LorentzMirror.Moments

/-- Compress a finite alternating system by stopping at the fixed points of the
second involution. In the cut network these are the terminals and the core ports. -/
structure Alternating (α : Type*) where
  cross : α → α
  turn : α → α
  cross_involutive : Function.Involutive cross
  turn_involutive : Function.Involutive turn

namespace Alternating

variable {α : Type*} (A : Alternating α)

def step (x : α) : α := A.turn (A.cross x)

theorem step_injective : Function.Injective A.step :=
  A.turn_involutive.injective.comp A.cross_involutive.injective

abbrev Stop := {x : α // A.turn x = x}

theorem step_turn_step (x : α) : A.step (A.turn (A.step x)) = A.turn x := by
  unfold step
  rw [A.turn_involutive (A.cross x), A.cross_involutive x]

theorem reversed_iterate (n : ℕ) (x : α) :
    A.step^[n] (A.turn (A.step^[n] x)) = A.turn x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    calc
      A.step^[n + 1] (A.turn (A.step^[n + 1] x)) =
          A.step (A.step^[n] (A.turn (A.step^[n] (A.step x)))) := by
        rw [Function.iterate_succ_apply' A.step n (A.turn (A.step^[n + 1] x)),
          Function.iterate_succ_apply A.step n x]
      _ = A.turn x := by rw [ih, A.step_turn_step]

variable [Finite α]

private theorem exists_hit (x : A.Stop) :
    ∃ n : ℕ, A.turn (A.step^[n + 1] x.val) = A.step^[n + 1] x.val := by
  obtain ⟨n, hn, hp⟩ := A.step_injective.mem_periodicPts x.val
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact ⟨k, by rw [show A.step^[k + 1] x.val = x.val from hp, x.property]⟩

/-- Length of the labelled route in elementary crossings. Always positive. -/
noncomputable def length (x : A.Stop) : ℕ := by
  classical
  exact Nat.find (A.exists_hit x) + 1

theorem length_pos (x : A.Stop) : 0 < A.length x := Nat.succ_pos _

/-- Compressed jump endpoint, as the outward port at the other end of the route. -/
noncomputable def opposite (x : A.Stop) : A.Stop := by
  classical
  exact ⟨A.step^[A.length x] x.val, Nat.find_spec (A.exists_hit x)⟩

theorem not_stop_of_lt_length (x : A.Stop) {n : ℕ} (hn : 0 < n)
    (hlt : n < A.length x) : A.turn (A.step^[n] x.val) ≠ A.step^[n] x.val := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  intro h
  have := Nat.find_min' (A.exists_hit x) h
  unfold length at hlt
  omega

theorem length_le_of_hit (x : A.Stop) {n : ℕ} (hn : 0 < n)
    (h : A.turn (A.step^[n] x.val) = A.step^[n] x.val) : A.length x ≤ n := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact Nat.succ_le_succ (Nat.find_min' (A.exists_hit x) h)

theorem iterate_opposite (x : A.Stop) :
    A.step^[A.length x] (A.opposite x).val = x.val := by
  have h := A.reversed_iterate (A.length x) x.val
  change A.step^[A.length x] (A.turn (A.opposite x).val) = A.turn x.val at h
  simpa only [(A.opposite x).property, x.property] using h

theorem length_opposite (x : A.Stop) : A.length (A.opposite x) = A.length x := by
  refine le_antisymm (A.length_le_of_hit _ (A.length_pos x) ?_) (le_of_not_gt ?_)
  · rw [A.iterate_opposite, x.property]
  · intro h
    let n := A.length x - A.length (A.opposite x)
    have hsum : A.length (A.opposite x) + n = A.length x := by omega
    have hn : 0 < n := by omega
    have hnlt : n < A.length x := by have := A.length_pos (A.opposite x); omega
    have he : A.step^[n] x.val = (A.opposite (A.opposite x)).val := by
      apply (A.step_injective.iterate (A.length (A.opposite x)))
      rw [← Function.iterate_add_apply, hsum]
      exact (A.iterate_opposite (A.opposite x)).symm
    apply A.not_stop_of_lt_length x hn hnlt
    rw [he]
    exact (A.opposite (A.opposite x)).property

@[simp] theorem opposite_opposite (x : A.Stop) : A.opposite (A.opposite x) = x := by
  apply Subtype.ext
  change A.step^[A.length (A.opposite x)] (A.opposite x).val = x.val
  rw [A.length_opposite, A.iterate_opposite]

/-- Reversal exchanges the route's internal departures and their exposed
partners. Indices count crossings from the corresponding departure endpoint. -/
theorem turn_on_route (x : A.Stop) {i j : ℕ} (hij : i + j = A.length x) :
    A.turn (A.step^[i] x.val) = A.step^[j] (A.opposite x).val := by
  apply A.step_injective.iterate i
  rw [A.reversed_iterate, x.property, ← Function.iterate_add_apply, hij, A.iterate_opposite]

theorem cross_on_route (x : A.Stop) {i j : ℕ} (hij : i + 1 + j = A.length x) :
    A.cross (A.step^[i] x.val) = A.step^[j] (A.opposite x).val := by
  have h := A.turn_on_route x hij
  rw [Function.iterate_succ_apply', step, A.turn_involutive (A.cross _)] at h
  exact h

/-- A first-return jump cannot be its own reversal if elementary crossings
have distinct ends. A self-reversed route would either have a stop in its
middle or have a self-reversed elementary crossing. -/
theorem opposite_ne (hcross : ∀ x, A.cross x ≠ x) (x : A.Stop) :
    A.opposite x ≠ x := by
  intro he
  have hcycle : A.step^[A.length x] x.val = x.val := congrArg Subtype.val he
  have hmid (i j : ℕ) (hij : i + j = A.length x) :
      A.turn (A.step^[i] x.val) = A.step^[j] x.val := by
    apply A.step_injective.iterate i
    rw [A.reversed_iterate, x.property, ← Function.iterate_add_apply, hij, hcycle]
  let k := A.length x / 2
  have hp := A.length_pos x
  by_cases h : A.length x % 2 = 0
  · have hkk : k + k = A.length x := by omega
    exact A.not_stop_of_lt_length x (show 0 < k by omega)
      (show k < A.length x by omega) (hmid k k hkk)
  · have hkk : k + 1 + k = A.length x := by omega
    have hc := hmid (k + 1) k hkk
    rw [Function.iterate_succ_apply', step, A.turn_involutive (A.cross _)] at hc
    exact hcross _ hc

end Alternating

end LorentzMirror.Moments
