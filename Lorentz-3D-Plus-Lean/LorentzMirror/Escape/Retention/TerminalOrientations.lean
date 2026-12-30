import LorentzMirror.Escape.Retention.Box
import Mathlib.Data.Fintype.BigOperators

namespace LorentzMirror.Retention

open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E] (r : E → E)

private def rank (a : E) : ℕ := (Fintype.equivFin E a).val

private theorem rank_injective : Function.Injective (rank (E := E)) := by
  intro a b h
  exact (Fintype.equivFin E).injective (Fin.ext h)

/-- One representative per unordered terminal path, chosen by a fixed order
on the labelled terminals. -/
abbrev PathRepresentative := {a : E // rank a < rank (r a)}

/-- A terminal orientation gives opposite signs to the endpoints of every
terminal path. -/
abbrev PathOrientation := {f : E → Bool // ∀ a, f (r a) = !(f a)}

variable (hr : Function.Involutive r) (hfree : ∀ a, r a ≠ a)

include hfree in
private theorem reverse_lt {a : E} (ha : ¬ rank a < rank (r a)) :
    rank (r a) < rank a := by
  exact lt_of_le_of_ne (le_of_not_gt ha) fun he => hfree a (rank_injective he)

include hr hfree in
private theorem reverse_representative {a : E} (ha : ¬ rank a < rank (r a)) :
    rank (r a) < rank (r (r a)) := by
  rw [hr a]
  exact reverse_lt r hfree ha

/-- The two labelled endpoints per path give an exact product with the
two-element type, so the path count depends only on the number of terminals. -/
def terminalEquivPathRepresentative :
    E ≃ PathRepresentative r × Bool where
  toFun a := if ha : rank a < rank (r a) then (⟨a,ha⟩, false)
    else (⟨r a, reverse_representative r hr hfree ha⟩, true)
  invFun a := if a.2 then r a.1.val else a.1.val
  left_inv a := by
    by_cases ha : rank a < rank (r a) <;> simp [ha, hr a]
  right_inv a := by
    rcases a with ⟨⟨a, ha⟩, flag⟩
    cases flag
    · simp [ha]
    · have hn : ¬ rank (r a) < rank a := not_lt_of_ge ha.le
      simp [hn, hr a]

/-- Orienting all terminal paths is exactly one independent Boolean choice
per path. No path can consume extra orientation coins. -/
def pathOrientationEquiv :
    PathOrientation r ≃ (PathRepresentative r → Bool) where
  toFun f a := f.val a.val
  invFun f := ⟨fun a => if ha : rank a < rank (r a) then f ⟨a, ha⟩
    else !(f ⟨r a, reverse_representative r hr hfree ha⟩), by
    intro a
    by_cases ha : rank a < rank (r a)
    · have hn : ¬ rank (r a) < rank a := not_lt_of_ge ha.le
      simp [ha, hn, hr a]
    · have hn := reverse_lt r hfree ha
      simp [ha, hn, hr a]⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    by_cases ha : rank a < rank (r a)
    · simp [ha]
    · simp [ha, f.property a]
  right_inv f := by funext a; simp [a.property]

include hr hfree in
/-- Exactly two terminals per terminal path. -/
theorem card_terminals_eq_two_mul_paths :
    Fintype.card E = 2 * Fintype.card (PathRepresentative r) := by
  simpa [Fintype.card_prod, Nat.mul_comm] using
    Fintype.card_congr (terminalEquivPathRepresentative r hr hfree)

include hr hfree in
/-- The number of fair path orientations is `2^k`, where `k` is the number
of terminal paths. -/
theorem card_pathOrientations :
    Fintype.card (PathOrientation r) = 2 ^ Fintype.card (PathRepresentative r) := by
  simpa [Fintype.card_pi_const] using Fintype.card_congr (pathOrientationEquiv r hr hfree)

include hr hfree in
theorem natCard_pathOrientations :
    Nat.card (PathOrientation r) = 2 ^ (Nat.card E / 2) := by
  simp only [Nat.card_eq_fintype_card]
  have hdiv : Fintype.card E / 2 = Fintype.card (PathRepresentative r) := by
    rw [card_terminals_eq_two_mul_paths r hr hfree]
    simp
  rw [hdiv, card_pathOrientations r hr hfree]

/-- The actual boundary and cut half-bonds form a finite type. -/
instance boxTerminalFintype (region : Finset (Site d)) (cuts : Set (PhysicalBond d)) :
    Fintype (BoxTerminal region cuts) := by
  let f (s : BoxTerminal region cuts) : region × Port d :=
    (⟨(reverseState s.val.val).1, s.property⟩, (reverseState s.val.val).2)
  refine Fintype.ofInjective f ?_
  intro s t he
  apply Subtype.ext
  apply Subtype.ext
  have hh := congrArg (fun x : region × Port d => (x.1.val, x.2)) he
  have hh' : reverseState s.val.val = reverseState t.val.val := hh
  simpa only [reverseState_reverseState] using congrArg reverseState hh'

/-- The number of orientations is constant over the actual frozen matchings
in the box, as the number of boundary and cut terminal half-bonds is fixed. -/
theorem box_path_orientation_count (ω : Environment d) (region : Finset (Site d))
    (cuts : Set (PhysicalBond d)) :
    Nat.card (PathOrientation (boxPartner ω (region := region) (cuts := cuts))) =
      2 ^ (Nat.card (BoxTerminal region cuts) / 2) :=
  natCard_pathOrientations (boxPartner ω (region := region) (cuts := cuts))
    (boxPartner_involutive ω region cuts) (boxPartner_ne ω)

end

end LorentzMirror.Retention
