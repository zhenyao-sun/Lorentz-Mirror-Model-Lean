import LorentzMirror.Foundation.Orbit

namespace LorentzMirror.Retention

theorem stateAt_add (ω : Environment d) (s : State d) (m n : ℕ) :
    stateAt ω s (m + n) = stateAt ω (stateAt ω s m) n := by
  rw [Nat.add_comm, stateAt, Function.iterate_add_apply]
  rfl

/-- Reversing the last bond of a traversal recovers the first bond after the same
number of steps, in the opposite orientation. -/
theorem stateAt_reverse_end (ω : Environment d) (s : State d) (n : ℕ) :
    stateAt ω (reverseState (stateAt ω s n)) n = reverseState s := by
  change stateAtInt ω (reverseState (stateAtInt ω s (n : ℤ))) (n : ℤ) = reverseState s
  rw [reverseState_stateAtInt, stateAtInt_add, add_neg_cancel, stateAtInt_zero]

/-- Repeating a physical bond is exactly a directed return. This also applies
when the segment is later truncated at a boundary or cut. -/
theorem physicalBond_stateAt_eq_iff (ω : Environment d) (s : State d) (n : ℕ) :
    physicalBond (stateAt ω s n) = physicalBond s ↔ stateAt ω s n = s := by
  have hn : stateAt ω s n ≠ reverseState s := stateAtInt_ne_reverse ω s (n : ℤ)
  rw [eq_comm, physicalBond_eq_iff, or_iff_left hn]

theorem stateAt_injective (ω : Environment d) (n : ℕ) :
    Function.Injective (fun s => stateAt ω s n) :=
  (stepEquiv ω).injective.iterate n

/-- The bond labels of a nonreturning ray are pairwise distinct. -/
theorem nonreturning_bond_injective (ω : Environment d) {s : State d}
    (hs : Nonreturning ω s) : Function.Injective (fun n => physicalBond (stateAt ω s n)) := by
  intro m n heq
  have h : (m : ℤ) = (n : ℤ) := physicalBond_stateAtInt_injective ω s hs heq
  exact_mod_cast h

end LorentzMirror.Retention
