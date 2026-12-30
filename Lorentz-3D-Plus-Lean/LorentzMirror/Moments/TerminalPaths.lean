import LorentzMirror.Moments.CutGraph
import LorentzMirror.Foundation.Path
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d)

theorem emptyCore_jump_is_terminal (e : V.Jump ω ∅) : ∃ t : V.Terminal, e = V.terminalJump ω ∅ t := by
  classical
  cases he : e.val.val with
  | inr t => exact ⟨t, V.terminalJump_unique ω ∅ t e he⟩
  | inl x =>
    have h := congrArg Subtype.val e.property
    change V.exposedTurn ω ∅ e.val.val = e.val.val at h
    rw [he] at h
    simp only [exposedTurn, Finset.notMem_empty, ite_false, scatter, Sum.inl.injEq] at h
    exact (Matching.apply_ne (ω x.1.val) x.2 (congrArg Prod.snd h)).elim

/-- A full terminal path is the compressed jump with all physical pairings
exposed. Its departure terminal gives an exact label. -/
noncomputable def terminalPathEquiv : V.Terminal ≃ V.Jump ω ∅ :=
  Equiv.ofBijective (V.terminalJump ω ∅) ⟨fun a b hab =>
    Sum.inr.inj (congrArg (fun e : V.Jump ω ∅ => e.val.val) hab),
    fun e => by obtain ⟨t, ht⟩ := V.emptyCore_jump_is_terminal ω e; exact ⟨t, ht.symm⟩⟩

/-- Exit of the true terminal path from a specified terminal. -/
noncomputable def terminalExit (t : V.Terminal) : V.Terminal :=
  (V.terminalPathEquiv ω).symm (V.reverseJump ω ∅ (V.terminalPathEquiv ω t))

theorem terminalExit_involutive : Function.Involutive (V.terminalExit ω) := by
  intro t
  simp [terminalExit]

theorem terminalExit_ne (t : V.Terminal) : V.terminalExit ω t ≠ t := by
  intro h
  have he := congrArg (V.terminalPathEquiv ω) h
  simp only [terminalExit, Equiv.apply_symm_apply] at he
  exact V.reverseJump_ne ω ∅ _ he

/-- A terminal's physical midpoint as a vector. Distinct cut sides may
share this vector while remaining different labelled terminals. -/
noncomputable def terminalPosition (t : V.Terminal) : Space d :=
  (1 / 2 : ℝ) • realSite (V.endpointTwice (.inr t))

noncomputable def terminalDisplacement (t : V.Terminal) : Space d :=
  V.terminalPosition (V.terminalExit ω t) - V.terminalPosition t

@[simp] theorem terminalDisplacement_reverse (t : V.Terminal) :
    V.terminalDisplacement ω (V.terminalExit ω t) = -V.terminalDisplacement ω t := by
  simp [terminalDisplacement, V.terminalExit_involutive ω t, neg_sub]

/-- Sum of the endpoint displacement powers with one contribution per full
terminal path. Division by two removes the two orientations of each path. -/
noncomputable def terminalMoment (r : ℝ) : ℝ :=
  (∑ t : V.Terminal, ‖V.terminalDisplacement ω t‖ ^ r) / 2

theorem terminalMoment_nonneg (r : ℝ) : 0 ≤ V.terminalMoment ω r := by
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

end LorentzMirror.Moments.CutVolume
