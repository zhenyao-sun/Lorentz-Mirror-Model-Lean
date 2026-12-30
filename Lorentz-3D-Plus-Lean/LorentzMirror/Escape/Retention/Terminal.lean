import LorentzMirror.Escape.Retention.Trail
import Mathlib.Data.Set.Finite.Basic

namespace LorentzMirror.Retention

/-- A traversal starting at an incoming terminal and ending at the next
outgoing terminal. `kept` consists of the uncut internal physical bonds.
A cut has a separate terminal at each endpoint, distinguished by orientation. -/
structure TerminalTraversal (ω : Environment d) (kept : Set (PhysicalBond d))
    (s : State d) (n : ℕ) : Prop where
  entry : physicalBond s ∉ kept
  positive : 0 < n
  exit : physicalBond (stateAt ω s n) ∉ kept
  interior : ∀ k, 0 < k → k < n → physicalBond (stateAt ω s k) ∈ kept

namespace TerminalTraversal

/-- Restoring bonds away from the two terminal cuts preserves the traversal
and its first exit. -/
theorem of_subset {ω : Environment d} {kept larger : Set (PhysicalBond d)}
    {s : State d} {n : ℕ} (h : TerminalTraversal ω kept s n) (hsub : kept ⊆ larger)
    (hentry : physicalBond s ∉ larger) (hexit : physicalBond (stateAt ω s n) ∉ larger) :
    TerminalTraversal ω larger s n :=
  ⟨hentry, h.positive, hexit, fun k hk hkn => hsub (h.interior k hk hkn)⟩

/-- The first exit is unique, independently of finiteness. -/
theorem length_unique {s : State d} {n m : ℕ}
    (hn : TerminalTraversal ω kept s n) (hm : TerminalTraversal ω kept s m) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact (hn.exit (hm.interior n hn.positive h)).elim
  · exact h
  · exact (hm.exit (hn.interior m hm.positive h)).elim

/-- At every incoming terminal a finite kept region has an outgoing terminal. -/
theorem exists_length {ω : Environment d} {kept : Set (PhysicalBond d)}
    (hfinite : kept.Finite) {s : State d} (hs : physicalBond s ∉ kept) :
    ∃ n, TerminalTraversal ω kept s n := by
  classical
  have hex : ∃ n, 0 < n ∧ physicalBond (stateAt ω s n) ∉ kept := by
    by_contra! hall
    have hn : Nonreturning ω s := by
      intro n hn heq
      exact hs (heq ▸ hall n hn)
    let f : ℕ → kept := fun k => ⟨physicalBond (stateAt ω s (k + 1)), hall (k + 1) (by omega)⟩
    have hf : Function.Injective f := by
      intro a b hab
      have h := nonreturning_bond_injective ω hn (congrArg Subtype.val hab)
      omega
    let _ : Finite kept := hfinite
    let _ : Finite ℕ := Finite.of_injective f hf
    exact not_finite ℕ
  refine ⟨Nat.find hex, hs, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro k hk hkn
  by_contra hout
  exact (Nat.find_min' hex ⟨hk, hout⟩).not_gt hkn

private theorem reverse_at (ω : Environment d) (s : State d) {k n : ℕ} (hk : k ≤ n) :
    stateAt ω (reverseState (stateAt ω s n)) k = reverseState (stateAt ω s (n - k)) := by
  have h := stateAt_reverse_end ω (stateAt ω s (n - k)) k
  rwa [← stateAt_add, Nat.sub_add_cancel hk] at h

/-- Reversing the traversal exchanges its two terminals. -/
theorem reverse {ω : Environment d} {kept : Set (PhysicalBond d)} {s : State d} {n : ℕ}
    (h : TerminalTraversal ω kept s n) :
    TerminalTraversal ω kept (reverseState (stateAt ω s n)) n := by
  refine ⟨by simpa using h.exit, h.positive, ?_, ?_⟩
  · simpa [stateAt_reverse_end] using h.entry
  · intro k hk hkn
    rw [reverse_at ω s hkn.le, physicalBond_reverseState]
    exact h.interior (n - k) (by omega) (by omega)

/-- Kept bonds in a terminal traversal never repeat. -/
theorem interior_bond_injective {ω : Environment d} {kept : Set (PhysicalBond d)}
    {s : State d} {n : ℕ} (h : TerminalTraversal ω kept s n) :
    Function.Injective (fun k : {k : ℕ // 0 < k ∧ k < n} => physicalBond (stateAt ω s k)) := by
  suffices forward : ∀ i j, 0 < i → j < n → i < j →
      physicalBond (stateAt ω s i) ≠ physicalBond (stateAt ω s j) by
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact (forward i j i.property.1 j.property.2 hlt hij).elim
    · exact Subtype.ext heq
    · exact (forward j i j.property.1 i.property.2 hgt hij.symm).elim
  intro i j hi hj hij heq
  have hsum : i + (j - i) = j := by omega
  have hcycle : stateAt ω (stateAt ω s i) (j - i) = stateAt ω s i := by
    apply (physicalBond_stateAt_eq_iff ω (stateAt ω s i) (j - i)).mp
    rw [← stateAt_add, hsum, heq]
  have hperiod : stateAt ω s (j - i) = s := stateAt_injective ω i (by
    change stateAt ω (stateAt ω s (j - i)) i = stateAt ω s i
    rwa [← stateAt_add, Nat.add_comm _ i, stateAt_add])
  exact h.entry (hperiod ▸ h.interior (j - i) (by omega) (by omega))

end TerminalTraversal

/-- An omitted physical bond exposes two oriented half-bonds. For a box only
the terminals pointing into the box are used. -/
abbrev Terminal (kept : Set (PhysicalBond d)) := {s : State d // physicalBond s ∉ kept}

noncomputable def terminalLength (ω : Environment d) {kept : Set (PhysicalBond d)}
    (hf : kept.Finite) (s : Terminal kept) : ℕ :=
  (TerminalTraversal.exists_length (ω := ω) hf s.property).choose

theorem terminalLength_spec (ω : Environment d) {kept : Set (PhysicalBond d)}
    (hf : kept.Finite) (s : Terminal kept) : TerminalTraversal ω kept s (terminalLength ω hf s) :=
  (TerminalTraversal.exists_length (ω := ω) hf s.property).choose_spec

/-- The second terminal, oriented inwards, obtained by traversing from the first. -/
noncomputable def terminalPartner (ω : Environment d) {kept : Set (PhysicalBond d)}
    (hf : kept.Finite) (s : Terminal kept) : Terminal kept :=
  ⟨reverseState (stateAt ω s (terminalLength ω hf s)), by
    rw [physicalBond_reverseState]
    exact (terminalLength_spec ω hf s).exit⟩

theorem terminalPartner_involutive (ω : Environment d) {kept : Set (PhysicalBond d)}
    (hf : kept.Finite) : Function.Involutive (terminalPartner ω hf) := by
  intro s
  have h := (terminalLength_spec ω hf s).reverse
  have hn := (terminalLength_spec ω hf (terminalPartner ω hf s)).length_unique h
  apply Subtype.ext
  change reverseState (stateAt ω (reverseState (stateAt ω s (terminalLength ω hf s)))
    (terminalLength ω hf (terminalPartner ω hf s))) = s.val
  rw [hn, stateAt_reverse_end, reverseState_reverseState]

theorem terminalPartner_ne (ω : Environment d) {kept : Set (PhysicalBond d)}
    (hf : kept.Finite) (s : Terminal kept) : terminalPartner ω hf s ≠ s := by
  intro heq
  have h := congrArg (fun t : Terminal kept => reverseState t.val) heq
  apply stateAtInt_ne_reverse ω s (terminalLength ω hf s : ℤ)
  change stateAt ω s (terminalLength ω hf s) = reverseState s
  simpa [terminalPartner] using h

/-- An active bond leads to a terminal in at least one orientation. Starting at
step zero includes the two halves of a newly cut active or inactive bond. -/
def Active (ω : Environment d) (kept : Set (PhysicalBond d)) (s : State d) : Prop :=
  (∃ n, physicalBond (stateAt ω s n) ∉ kept) ∨
    ∃ n, physicalBond (stateAt ω (reverseState s) n) ∉ kept

@[simp] theorem active_reverseState (ω : Environment d) (kept : Set (PhysicalBond d))
    (s : State d) : Active ω kept (reverseState s) ↔ Active ω kept s := by
  simp only [Active, reverseState_reverseState, or_comm]

/-- Cutting more bonds can only increase activity. -/
theorem active_of_subset (ω : Environment d) {smaller larger : Set (PhysicalBond d)}
    (h : smaller ⊆ larger) {s : State d} (hs : Active ω larger s) : Active ω smaller s := by
  rcases hs with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact Or.inl ⟨n, fun hm => hn (h hm)⟩
  · exact Or.inr ⟨n, fun hm => hn (h hm)⟩

end LorentzMirror.Retention
