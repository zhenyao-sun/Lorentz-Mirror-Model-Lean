import LorentzMirror.Affine.StageTreeAddresses
import LorentzMirror.Affine.StageTreePadding

open scoped Classical

namespace LorentzMirror.Affine

variable {d : ℕ}

/-- A bounded port word determines a unique full-tree vertex slot. -/
def seedSlotWord : (n : ℕ) → DecoratedSeedSlot d n → List (Port d)
  | 0, _ => []
  | n+1, .inl _ => []
  | n+1, .inr (v,a) => v :: seedSlotWord n a

theorem seedSlotWord_injective (n : ℕ) : Function.Injective (seedSlotWord (d := d) n) := by
  induction n with
  | zero => intro a b _; cases a; cases b; rfl
  | succ n ih =>
    intro a b h
    rcases a with u | ⟨u,a⟩ <;> rcases b with v | ⟨v,b⟩
    · cases u; cases v; rfl
    · contradiction
    · contradiction
    · have he := List.cons.inj h
      rw [he.1, ih he.2]

def seedSlotOfWord : (n : ℕ) → (w : List (Port d)) → w.length ≤ n → DecoratedSeedSlot d n
  | 0, [], _ => ()
  | n+1, [], _ => .inl ()
  | n+1, v :: w, h => .inr (v,seedSlotOfWord n w (Nat.le_of_succ_le_succ h))

theorem seedSlotWord_ofWord (n : ℕ) (w : List (Port d)) (h : w.length ≤ n) :
    seedSlotWord n (seedSlotOfWord n w h) = w := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => rfl
    | cons v w => simp at h
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons v w => exact congrArg (v :: ·) (ih w _)

/-- A full-tree wait slot is named by the nonempty route through its
edge, including the last outgoing port. -/
def waitSlotWord : (n : ℕ) → DecoratedWaitSlot d n → List (Port d)
  | 0, v => [v]
  | n+1, .inl v => [v]
  | n+1, .inr (v,a) => v :: waitSlotWord n a

def waitSlotOfWord : (n : ℕ) → (w : List (Port d)) →
    w ≠ [] → w.length ≤ n+1 → DecoratedWaitSlot d n
  | 0, [v], _, _ => v
  | n+1, [v], _, _ => .inl v
  | n+1, v :: u :: w, _, h => .inr (v,waitSlotOfWord n (u :: w) (by simp) (Nat.le_of_succ_le_succ h))

theorem waitSlotWord_ofWord (n : ℕ) (w : List (Port d)) (hw : w ≠ []) (h : w.length ≤ n+1) :
    waitSlotWord n (waitSlotOfWord n w hw h) = w := by
  induction n generalizing w with
  | zero =>
    rcases w with _ | ⟨v, _ | ⟨u,w⟩⟩
    · contradiction
    · rfl
    · simp at h
  | succ n ih =>
    rcases w with _ | ⟨v, _ | ⟨u,w⟩⟩
    · contradiction
    · rfl
    · exact congrArg (v :: ·) (ih (u :: w) (by simp) _)

namespace Raw

theorem stageTreeAddress_bounds (s : SearchState d) (i : StageScans s) :
    (stageTreeAddress s i).1 < s.pending.length ∧ (stageTreeAddress s i).2.length ≤ i.val := by
  induction hval : i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
    cases h : (stageRay s i).parent with
    | none =>
      rw [stageTreeAddress_root s i h]
      exact ⟨(initial_plan_none_iff s i.val i.isLt).mp h, Nat.zero_le _⟩
    | some p =>
      let j := stageParentScan s i p h
      have hj : j.val < i.val := stageParentScan_earlier s i p h
      have hh := ih j.val (hval ▸ hj) (i := j) rfl
      rw [stageTreeAddress_child s i p h]
      exact ⟨hh.1, by change (stageTreeAddress s j).2.length + 1 ≤ n; have hl := hh.2; omega⟩

/-- One slot for the external wait at each half root, plus all internal
edge slots in all windows. These are disjoint for all starting scans. -/
abbrev StageForestWaitSlot (s : SearchState d) (n : ℕ) :=
  Fin s.pending.length × (Unit ⊕ DecoratedWaitSlot d n)

/-- Embed all discoveries into the fixed full forest. A large enough
depth is provided by the exact number of scans, independent of flags. -/
noncomputable def stageForestSeedSlot (s : SearchState d) (n : ℕ)
    (hn : ∀ i : StageScans s, (stageTreeAddress s i).2.length ≤ n) :
    StageScans s ↪ Fin s.pending.length × DecoratedSeedSlot d n where
  toFun i :=
    (⟨(stageTreeAddress s i).1, (stageTreeAddress_bounds s i).1⟩,
      seedSlotOfWord n (stageTreeAddress s i).2.reverse (by simpa using hn i))
  inj' := by
    intro i j h
    apply stageTreeAddress_injective s
    have hr := congrArg (fun z : Fin s.pending.length × DecoratedSeedSlot d n => z.1.val) h
    have hw := congrArg (fun z : Fin s.pending.length × DecoratedSeedSlot d n => seedSlotWord n z.2) h
    dsimp only at hr hw
    simp only [seedSlotWord_ofWord, List.reverse_inj] at hw
    exact Prod.ext hr hw

noncomputable def stageForestWaitSlot (s : SearchState d) (n : ℕ)
    (hn : ∀ i : StageScans s, (stageTreeAddress s i).2.length ≤ n+1) :
    StageScans s ↪ StageForestWaitSlot s n where
  toFun i :=
    (⟨(stageTreeAddress s i).1, (stageTreeAddress_bounds s i).1⟩,
      if h : (stageTreeAddress s i).2.reverse = [] then .inl ()
      else .inr (waitSlotOfWord n (stageTreeAddress s i).2.reverse h (by simpa using hn i)))
  inj' := by
    intro i j h
    apply stageTreeAddress_injective s
    have hr := congrArg (fun z : StageForestWaitSlot s n => z.1.val) h
    have hw := congrArg (fun z : StageForestWaitSlot s n => Sum.elim (fun _ => []) (waitSlotWord n) z.2) h
    dsimp only at hr hw
    have read (w : List (Port d)) (hw : w.length ≤ n+1) :
        Sum.elim (fun _ : Unit => []) (waitSlotWord n)
          (if h : w = [] then .inl () else .inr (waitSlotOfWord n w h hw)) = w := by
      split
      · next h => exact h.symm
      · next h => exact waitSlotWord_ofWord n w h hw
    rw [read, read] at hw
    exact Prod.ext hr (List.reverse_inj.mp hw)

end Raw

end LorentzMirror.Affine
