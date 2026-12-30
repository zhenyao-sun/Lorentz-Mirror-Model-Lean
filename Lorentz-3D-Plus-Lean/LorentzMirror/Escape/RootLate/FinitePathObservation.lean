import LorentzMirror.Escape.RootLate.PhysicalFirstArm
import LorentzMirror.Escape.Retention.Multiplicity

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d : ℕ}

private theorem step_reverse_eq (ω : Environment d) (s : State d) :
    step ω (reverseState s) = reverseState (previous ω s) := by
  have h := reverseState_step ω (previous ω s)
  rw [step_previous] at h
  rw [h,step_previous]

private theorem bondAdjacent_two (ω : Environment d) (s : State d) (b : PhysicalBond d)
    (h : BondAdjacent ω (physicalBond s) b) :
    b = physicalBond (step ω s) ∨ b = physicalBond (previous ω s) := by
  obtain ⟨t,⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩ := h
  · rcases physicalBond_eq_iff.mp h₁.symm with h | h
    · exact Or.inl (by simpa only [h] using h₂.symm)
    · right
      rw [h,step_reverse_eq,physicalBond_reverseState] at h₂
      exact h₂.symm
  · rcases physicalBond_eq_iff.mp h₂.symm with h | h
    · right
      have he := congrArg (previous ω) h
      rw [previous_step] at he
      exact h₁.symm.trans (congrArg physicalBond he)
    · left
      have he := congrArg (previous ω) h
      rw [previous_step,← reverseState_step] at he
      exact h₁.symm.trans (congrArg physicalBond he) |>.trans (physicalBond_reverseState _)

private theorem terminalTraversal_closed_under_connection
    {ω : Environment d} {kept : Set (PhysicalBond d)} {s : State d} {n i : ℕ}
    (hs : TerminalTraversal ω kept s n) (hi : 0 < i) (hin : i < n) {b : PhysicalBond d}
    (h : ConnectedWithin ω kept (physicalBond (stateAt ω s i)) b) :
    ∃ j, 0 < j ∧ j < n ∧ physicalBond (stateAt ω s j) = b := by
  induction h with
  | refl => exact ⟨i,hi,hin,rfl⟩
  | @tail a b _ hstep ih =>
    obtain ⟨j,hj,hjn,rfl⟩ := ih
    rcases bondAdjacent_two ω (stateAt ω s j) b hstep.2.2 with he | he
    · have hb : b = physicalBond (stateAt ω s (j+1)) := by rwa [stateAt_succ]
      have hlt : j+1 < n := by
        by_contra! hge
        exact hs.exit ((show j+1 = n by omega) ▸ (hb ▸ hstep.2.1))
      exact ⟨j+1,by omega,hlt,hb.symm⟩
    · have hb : b = physicalBond (stateAt ω s (j-1)) := by
        have he' : stateAt ω s j = step ω (stateAt ω s (j-1)) := by
          rw [← stateAt_succ,show j-1+1 = j by omega]
        rwa [he',previous_step] at he
      have hpos : 0 < j-1 := by
        by_contra! hz
        have hzero := hb ▸ hstep.2.1
        rw [show j-1 = 0 by omega,stateAt_zero] at hzero
        exact hs.entry hzero
      exact ⟨j-1,hpos,by omega,hb.symm⟩

/-- If two genuine terminal traversals share an internal bond, they
start at the same terminal or at the opposite ends of one path. -/
theorem terminalTraversals_share_bond {ω : Environment d} {kept : Set (PhysicalBond d)}
    {s t : State d} {n m i j : ℕ}
    (hs : TerminalTraversal ω kept s n) (ht : TerminalTraversal ω kept t m)
    (hi : 0 < i) (hin : i < n) (hj : 0 < j) (hjm : j < m)
    (he : physicalBond (stateAt ω s i) = physicalBond (stateAt ω t j)) :
    s = t ∨ s = reverseState (stateAt ω t m) := by
  have hp (k : ℕ) (hk : 0 < k) (hki : k ≤ i) := hs.interior k hk (hki.trans_lt hin)
  rcases physicalBond_eq_iff.mp he.symm with h | h
  · exact Or.inl (terminalPrefix_entry_injective hs.entry ht.entry hp
      (fun k hk hkj => ht.interior k hk (hkj.trans_lt hjm)) h)
  · have hr := ht.reverse
    have he' : stateAt ω (reverseState (stateAt ω t m)) (m-j) = reverseState (stateAt ω t j) := by
      have hb := stateAt_reverse_end ω (stateAt ω t j) (m-j)
      rwa [← Retention.stateAt_add,Nat.add_sub_of_le (show j ≤ m by omega)] at hb
    exact Or.inr (terminalPrefix_entry_injective hs.entry hr.entry hp
      (fun k hk (hkm : k ≤ m-j) => hr.interior k hk (by omega)) (h.trans he'.symm))

/-- Distinct unoriented terminal paths meeting an observed finite
set give witnesses for the actual finite-box active-path event. -/
theorem observesPaths_of_terminalTraversals
    (ω : Environment d) (kept : Set (PhysicalBond d)) (observed : Finset (State d))
    (k : ℕ) (s : Fin k → State d) (n hit : Fin k → ℕ)
    (htrav : ∀ i, TerminalTraversal ω kept (s i) (n i))
    (hhit : ∀ i, 0 < hit i ∧ hit i < n i ∧ stateAt ω (s i) (hit i) ∈ observed)
    (hdist : Pairwise fun i j => s i ≠ s j ∧ s i ≠ reverseState (stateAt ω (s j) (n j))) :
    ObservesPaths ω kept observed k := by
  refine ⟨fun i => stateAt ω (s i) (hit i),fun i => ⟨(hhit i).2.2,?_⟩,?_⟩
  · left
    refine ⟨n i-hit i,?_⟩
    rw [← Retention.stateAt_add,Nat.add_sub_of_le ((hhit i).2.1.le)]
    exact (htrav i).exit
  · intro i j hij hc
    obtain ⟨a,ha,han,he⟩ := terminalTraversal_closed_under_connection (htrav i)
      (hhit i).1 (hhit i).2.1 hc
    rcases terminalTraversals_share_bond (htrav i) (htrav j) ha han (hhit j).1 (hhit j).2.1 he with h | h
    · exact (hdist hij).1 h
    · exact (hdist hij).2 h

end LorentzMirror.Escape.RootLate
