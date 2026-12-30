import LorentzMirror.Affine.JointWindowLaw
import LorentzMirror.Affine.PhysicalWindowEdges
import LorentzMirror.Affine.ExteriorJumpWitness

open scoped Classical BigOperators

namespace LorentzMirror.Affine.Raw

open Moments
open Affine.CutVolume

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (window : Finset (Site d))

local notation "A" => V.alternating ω window
local notation "B" => erasedAlternating V ω window

/-- Projecting an actual active jump to the erased system preserves its
first-return endpoints. The erased system includes inactive darts, but
the trace starting from this active dart is unchanged. -/
theorem erasedRoute_of_activeJump (j : V.Jump ω window) (x y : V.PortAt)
    (hx : j.val.val = .inl x) (hy : (V.reverseJump ω window j).val.val = .inl y) :
    ErasedRoute V ω window x y := by
  let e : (B).Stop := ⟨j.val.val,congrArg Subtype.val j.property⟩
  obtain ⟨k,hk,_,hk',_⟩ := activeJump_of_erasedTrace V ω window e j.val.property
  have he : k = j := Subtype.ext (Subtype.ext hk)
  exact ⟨e,hx,hk'.symm.trans (he.symm ▸ hy)⟩

/-- A live dangling port at a mark can avoid the exterior-link event
only by reaching a terminal before another window port. This includes
returns to a different port at the same window vertex. -/
theorem dangling_jump_has_terminal (j : V.Jump ω window) (x : V.PortAt)
    (hx : j.val.val = .inl x) (hno : ∀ y, ¬ ErasedRoute V ω window x y) :
    ∃ t : V.Terminal, (V.reverseJump ω window j).val.val = .inr t := by
  cases hy : (V.reverseJump ω window j).val.val with
  | inr t => exact ⟨t,rfl⟩
  | inl y => exact (hno y (erasedRoute_of_activeJump V ω window j x y hx hy)).elim

/-- At the next window port the restored matching continues the directed
path after reversing the arrival dart. -/
def WindowSuccessor (j k : V.Jump ω window) : Prop :=
  ∃ x : V.PortAt, (V.reverseJump ω window j).val.val = .inl x ∧
    V.scatter ω (.inl x) = k.val.val

theorem pathEntry_of_windowSuccessor {j k : V.Jump ω window}
    (h : WindowSuccessor V ω window j k) :
    V.pathEntry ω j.val = V.pathEntry ω k.val := by
  obtain ⟨x,hx,hk⟩ := h
  have ht : (V.alternating ω ∅).turn (V.reverseJump ω window j).val = k.val := by
    apply Subtype.ext
    change V.exposedTurn ω ∅ (V.reverseJump ω window j).val.val = _
    rw [hx]
    simpa [Moments.CutVolume.exposedTurn] using hk
  have hsite : (V.reverseJump ω window j).val = ⟨.inl x, hx ▸ (V.reverseJump ω window j).val.property⟩ :=
    Subtype.ext hx
  have hs : V.pathEntry ω ((V.alternating ω ∅).turn (V.reverseJump ω window j).val) =
      V.reverseJump ω ∅ (V.pathEntry ω (V.reverseJump ω window j).val) := by
    rw [hsite]
    exact V.pathEntry_scatter_site ω x _
  rw [ht,V.pathEntry_reverseJump,V.reverseJump_reverseJump] at hs
  exact hs.symm

theorem pathEntry_of_windowTrail {j k : V.Jump ω window}
    (h : Relation.ReflTransGen (WindowSuccessor V ω window) j k) :
    V.pathEntry ω j.val = V.pathEntry ω k.val := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (pathEntry_of_windowSuccessor V ω window hstep)

/-- A local unoriented trail is represented by its two exterior-facing
ends. Its directed path runs from the reverse of the first to the
second, and each exterior half runs to a distinct physical terminal. -/
structure PhysicalTrail where
  left : V.Jump ω window
  right : V.Jump ω window
  connects : Relation.ReflTransGen (WindowSuccessor V ω window)
    (V.reverseJump ω window left) right
  leftTerminal : ∃ t : V.Terminal, (V.reverseJump ω window left).val.val = .inr t
  rightTerminal : ∃ t : V.Terminal, (V.reverseJump ω window right).val.val = .inr t

private theorem pathEntry_terminalJump (t : V.Terminal) :
    V.pathEntry ω (V.terminalJump ω window t).val = V.terminalJump ω ∅ t :=
  V.pathEntry_eq_of_route ω _ _ ((V.alternating ω ∅).length_pos _) (by
    change (V.terminalJump ω ∅ t).val = (V.terminalJump ω window t).val
    rfl)

/-- A deterministic choice of the end through which the canonical full
orientation enters the trail. It depends on the matching, not on any
sampled sign. -/
noncomputable def PhysicalTrail.canonicalEnd (P : PhysicalTrail V ω window) : V.Jump ω window :=
  if V.IsRepresentative ω (V.pathEntry ω (V.reverseJump ω window P.left).val) then P.left
  else P.right

theorem PhysicalTrail.canonicalEnd_mem (P : PhysicalTrail V ω window) :
    P.canonicalEnd V ω window = P.left ∨ P.canonicalEnd V ω window = P.right := by
  unfold PhysicalTrail.canonicalEnd
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem PhysicalTrail.canonicalEnd_rep (P : PhysicalTrail V ω window) :
    V.IsRepresentative ω (V.pathEntry ω (V.reverseJump ω window (P.canonicalEnd V ω window)).val) := by
  have he := pathEntry_of_windowTrail V ω window P.connects
  unfold PhysicalTrail.canonicalEnd
  split
  · assumption
  · rename_i h
    rw [V.pathEntry_reverseJump,← he,V.representative_reverse_iff]
    exact h

noncomputable def PhysicalTrail.coinLabel (P : PhysicalTrail V ω window) : V.PathRepresentative ω :=
  ⟨V.pathEntry ω (V.reverseJump ω window (P.canonicalEnd V ω window)).val,P.canonicalEnd_rep V ω window⟩

/-- On exterior-link-free windows the two ends have terminal witnesses.
The canonical physical coin identifies its actual entering terminal. -/
theorem PhysicalTrail.coinLabel_has_terminal (P : PhysicalTrail V ω window) :
    ∃ t : V.Terminal, V.reverseJump ω window (P.canonicalEnd V ω window) = V.terminalJump ω window t ∧
      (P.coinLabel V ω window).val = V.terminalJump ω ∅ t := by
  have h : ∃ t : V.Terminal, (V.reverseJump ω window (P.canonicalEnd V ω window)).val.val = .inr t := by
    rcases P.canonicalEnd_mem V ω window with h | h <;> rw [h]
    · exact P.leftTerminal
    · exact P.rightTerminal
  obtain ⟨t,ht⟩ := h
  have he := V.terminalJump_unique ω window t _ ht
  exact ⟨t,he,by rw [PhysicalTrail.coinLabel]; change V.pathEntry ω _ = _; rw [he]; exact pathEntry_terminalJump V ω window t⟩

/-- Distinct trails with disjoint endpoint incidences use distinct whole
physical paths, once every exterior half ends at a terminal. No
independence of endpoint visits is used. -/
theorem trailCoinLabel_injective {L : Type*}
    (trails : L → PhysicalTrail V ω window)
    (hend : ∀ l m, l ≠ m → ∀ e : V.Jump ω window,
      (e = (trails l).left ∨ e = (trails l).right) →
      ¬(e = (trails m).left ∨ e = (trails m).right)) :
    Function.Injective (fun l => (trails l).coinLabel V ω window) := by
  intro l m h
  by_contra hne
  obtain ⟨t,ht,hl⟩ := (trails l).coinLabel_has_terminal V ω window
  obtain ⟨u,hu,hm⟩ := (trails m).coinLabel_has_terminal V ω window
  have he := hl.symm.trans ((congrArg Subtype.val h).trans hm)
  have ht' : t = u := Sum.inr.inj (congrArg (fun j : V.Jump ω ∅ => j.val.val) he)
  subst u
  have he' := (Function.Involutive.injective (V.reverseJump_reverseJump ω window)) (ht.trans hu.symm)
  have hm' := (trails m).canonicalEnd_mem V ω window
  exact hend l m hne _ ((trails l).canonicalEnd_mem V ω window) (he'.symm ▸ hm')

end LorentzMirror.Affine.Raw
