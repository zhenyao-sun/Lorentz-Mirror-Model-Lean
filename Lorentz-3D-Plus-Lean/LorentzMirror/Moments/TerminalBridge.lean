import LorentzMirror.Moments.TerminalPaths
import LorentzMirror.Escape.Retention.Box

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} (V : CutVolume d)

def cuts : Set (PhysicalBond d) := {b | V.cut b = true}

theorem terminated_iff_not_kept (x : V.PortAt) :
    V.IsTerminated x ↔ physicalBond x.state ∉ Retention.keptBonds V.sites V.cuts := by
  rw [Retention.physicalBond_mem_keptBonds]
  simp only [IsTerminated, cuts, Set.mem_ofPred_eq, PortAt.state, reverseState, PortAt.neighbor,
    x.1.property, true_and, not_and_or, not_not]
  exact or_comm

/-- Identify cut-network terminal darts with the retention worker's incoming
physical half-bonds, reversing the local outward port direction. -/
def retentionTerminalEquiv :
    V.Terminal ≃ Retention.BoxTerminal V.sites V.cuts where
  toFun t := ⟨⟨reverseState t.val.state, by
    rw [physicalBond_reverseState]
    exact (V.terminated_iff_not_kept t.val).1 t.property⟩, by
    rw [reverseState_reverseState]
    exact t.val.1.property⟩
  invFun t :=
    let x : V.PortAt := (⟨(reverseState t.val.val).1, t.property⟩, (reverseState t.val.val).2)
    ⟨x, (V.terminated_iff_not_kept x).2 (by
      change physicalBond (reverseState t.val.val) ∉ _
      rw [physicalBond_reverseState]
      exact t.val.property)⟩
  left_inv t := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (reverseState_reverseState t.val.state)
    · change (reverseState (reverseState t.val.state)).2 = t.val.2
      exact congrArg Prod.snd (reverseState_reverseState t.val.state)
  right_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    exact reverseState_reverseState t.val.val

private theorem state_step_reverse (ω : Environment d) (s : State d) :
    step ω (reverseState s) = (s.1, ω s.1 s.2) := by
  rcases s with ⟨x, v⟩
  simp [step, reverseState]

private theorem emptyCore_step_site (ω : Environment d) (a : V.ActiveDart ω)
    (x : V.PortAt) (ha : a.val = .inl x) (hk : ¬ V.IsTerminated x) :
    ∃ y : V.PortAt, ((V.alternating ω ∅).step a).val = .inl y ∧ y.state = step ω x.state := by
  classical
  have hm : x.neighbor ∈ V.sites := by
    by_contra hn
    exact hk (Or.inl hn)
  let y : V.PortAt := (⟨x.neighbor, hm⟩, ω x.neighbor x.2.opposite)
  refine ⟨y, ?_, rfl⟩
  change V.exposedTurn ω ∅ (V.cross a.val) = .inl y
  rw [ha]
  simp [cross, exposedTurn, hk, scatter, y]

private theorem emptyCore_step_exit (ω : Environment d) (a : V.ActiveDart ω)
    (x : V.PortAt) (ha : a.val = .inl x) (hk : V.IsTerminated x) :
    ((V.alternating ω ∅).step a).val = .inr ⟨x, hk⟩ := by
  classical
  change V.exposedTurn ω ∅ (V.cross a.val) = .inr ⟨x, hk⟩
  rw [ha]
  simp [cross, exposedTurn, hk]

private theorem emptyCore_first_step (ω : Environment d) (t : V.Terminal) :
    ∃ x : V.PortAt, ((V.alternating ω ∅).step (V.terminalJump ω ∅ t).val).val = .inl x ∧
      x.state = stateAt ω (reverseState t.val.state) 1 := by
  classical
  let x : V.PortAt := (t.val.1, ω t.val.1.val t.val.2)
  refine ⟨x, ?_, ?_⟩
  · change V.exposedTurn ω ∅ (V.cross (.inr t)) = .inl x
    simp [exposedTurn, cross, scatter, x]
  · rw [show 1 = 0 + 1 by rfl, stateAt_succ, stateAt_zero, state_step_reverse]
    rfl

private theorem site_of_trace (ω : Environment d) (t : V.Terminal) {n : ℕ}
    (h : Retention.TerminalTraversal ω (Retention.keptBonds V.sites V.cuts)
      (reverseState t.val.state) n)
    {k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    ∃ x : V.PortAt, (((V.alternating ω ∅).step)^[k] (V.terminalJump ω ∅ t).val).val = .inl x ∧
      x.state = stateAt ω (reverseState t.val.state) k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k
      simpa only [Nat.zero_add, Function.iterate_one] using V.emptyCore_first_step ω t
    · obtain ⟨x, hx, hstate⟩ := ih (by omega) (by omega)
      have hkeep : physicalBond x.state ∈ Retention.keptBonds V.sites V.cuts := by
        rw [hstate]
        exact h.interior k (by omega) (by omega)
      have hnext := V.emptyCore_step_site ω _ x hx
        (fun ht => (V.terminated_iff_not_kept x).1 ht hkeep)
      obtain ⟨y, hy, hys⟩ := hnext
      exact ⟨y, by rwa [Function.iterate_succ_apply'], by rwa [stateAt_succ, ← hstate]⟩

/-- The empty-core compressed trace and the retention worker's physical trace
end at the same labelled half-bond. -/
theorem terminalExit_eq_boxPartner (ω : Environment d) (t : V.Terminal) :
    V.retentionTerminalEquiv (V.terminalExit ω t) =
      Retention.boxPartner ω (V.retentionTerminalEquiv t) := by
  let A := V.alternating ω (∅ : Finset (Site d))
  let e := V.terminalJump ω ∅ t
  let b := V.retentionTerminalEquiv t
  let hf := Retention.keptBonds_finite V.sites V.cuts
  let n := Retention.terminalLength ω hf b.val
  have hn : Retention.TerminalTraversal ω (Retention.keptBonds V.sites V.cuts)
      (reverseState t.val.state) n := Retention.terminalLength_spec ω hf b.val
  obtain ⟨x, hx, hstate⟩ := V.site_of_trace ω t hn hn.positive le_rfl
  have hterm : V.IsTerminated x := (V.terminated_iff_not_kept x).2 (hstate ▸ hn.exit)
  let tx : V.Terminal := ⟨x, hterm⟩
  have hex : (A.step^[n + 1] e.val).val = .inr tx := by
    rw [Function.iterate_succ_apply']
    exact V.emptyCore_step_exit ω _ x hx hterm
  have hstop : A.turn (A.step^[n + 1] e.val) = A.step^[n + 1] e.val := by
    apply Subtype.ext
    change V.exposedTurn ω ∅ (A.step^[n + 1] e.val).val = _
    rw [hex]
    rfl
  have hlength : A.length e = n + 1 := by
    refine le_antisymm (A.length_le_of_hit e (Nat.succ_pos n) hstop) (le_of_not_gt ?_)
    intro hl
    obtain ⟨y, hy, _⟩ := V.site_of_trace ω t hn (A.length_pos e) (by omega)
    have harrow : (A.opposite e).val.val = .inl y := hy
    obtain ⟨t', ht'⟩ := V.emptyCore_jump_is_terminal ω (A.opposite e)
    rw [ht'] at harrow
    cases harrow
  have hre : V.reverseJump ω ∅ e = V.terminalJump ω ∅ tx := by
    apply V.terminalJump_unique
    change (A.step^[A.length e] e.val).val = .inr tx
    rwa [hlength]
  have hfinish : V.terminalExit ω t = tx := by
    apply (V.terminalPathEquiv ω).injective
    rw [terminalExit, Equiv.apply_symm_apply]
    exact hre
  rw [hfinish]
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg reverseState hstate

end LorentzMirror.Moments.CutVolume
