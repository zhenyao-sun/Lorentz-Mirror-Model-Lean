import LorentzMirror.Escape.RootLate.ActualFaceExterior

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention
open scoped Classical

variable {d : ℕ} (outer : Finset (Site d)) (u : FairProfile outer (∅ : Set (PhysicalBond d)))

local notation "report" => readFairReveal outer (fun _ => ∅) u
local notation "known" => knownFromFairReveal outer report
local notation "B" => actualFairOrientation u

/-- Completing either part of an inactive-only fair slice preserves the
literal original marks, activity mask and inactive partners. -/
theorem inactiveOnlyFairCompletion_rootReport
    (A : (B).ActiveCompletions report.1.1 known)
    (J : (B).InactiveCompletions report.1.1 known) :
    rootInactiveReport outer (extendMarkedProfile outer ((B).physicalProfile report.1.1 known (A,J))) =
      report.1 := by
  let z := (B).physicalProfile report.1.1 known (A,J)
  have hfield : profileEnvironment outer z = (B).extendField ((B).complete A.val J.val) := rfl
  apply Prod.ext
  · funext i
    change (extendMarkedProfile outer z i.val).1 = report.1.1 i
    rw [extendMarkedProfile, dite_eq_left i.property]
    rfl
  · funext a
    obtain ⟨i,v⟩ := a
    have he := ((B).complete_activity_iff A.val J.val).2 A.property.1 (i.val,v) i.property
    change Active (profileEnvironment outer u.1) (keptBonds outer ∅) (i.val,v) ↔
      Active ((B).extendField ((B).complete A.val J.val)) (keptBonds outer ∅) (i.val,v) at he
    change (if Active (Coefficient.matchingField (extendMarkedProfile outer z))
      (keptBonds outer ∅) (i.val,v) then none else some ((extendMarkedProfile outer z i.val).2 v)) =
      (if Active (Coefficient.matchingField (extendMarkedProfile outer u.1))
        (keptBonds outer ∅) (i.val,v) then none else some ((extendMarkedProfile outer u.1 i.val).2 v))
    rw [extendMarkedProfile_matching, hfield, ← he, extendMarkedProfile_matching]
    by_cases hv : v ∈ (B).portMask i
    · have ha : Active (profileEnvironment outer u.1) (keptBonds outer ∅) (i.val,v) := hv
      simp only [ha, ite_true]
    · have hk := knownFromFairReveal_inactive outer (fun _ => ∅) u i v hv
      have hm := (J.property i ⟨v,hv⟩).2 _ hk
      have hmatch : (z i).2 v = (u.1 i).2 v := by
        change ((B).complete A.val J.val i).val v = (u.1 i).2 v
        rw [(B).complete_inactive_apply _ _ i ⟨v,hv⟩]
        exact hm
      simp only [show ¬ Active (profileEnvironment outer u.1) (keptBonds outer ∅) (i.val,v)
        from hv, ite_eq_right, extendMarkedProfile, dite_eq_left i.property, hmatch]

end LorentzMirror.Escape.RootLate
