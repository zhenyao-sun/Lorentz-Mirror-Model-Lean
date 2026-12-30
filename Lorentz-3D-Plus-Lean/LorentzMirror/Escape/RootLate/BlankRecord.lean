import LorentzMirror.Escape.RootLate.RoutedPrefix

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} {ι : Type*}

theorem DepartureCylinder.localReport_observe_same (C : DepartureCylinder d) (z : Site d)
    (A : Set (MarkedSite d)) :
    (C.observe z A).localReport z = C.localReport z ∩ A := by
  have hz : z ∈ (C.observe z A).sites := Finset.mem_insert_self _ _
  unfold DepartureCylinder.localReport
  rw [ite_eq_left hz]
  exact Function.update_self _ _ _

theorem DepartureCylinder.localReport_observe_other (C : DepartureCylinder d) (z w : Site d)
    (A : Set (MarkedSite d)) (hw : w ≠ z) :
    (C.observe z A).localReport w = C.localReport w := by
  unfold DepartureCylinder.localReport
  simp only [DepartureCylinder.observe,Finset.mem_insert,hw,false_or,Function.update_of_ne hw]

/-- Every departure queried at a specified site along a live candidate
word must be straight. This condition is computed from the route and
the word alone. -/
def wordStraightAt (site : ι → Site d) (L : ExteriorLinks ι d) (z : Site d) :
    ι × Port d → List (Port d) → Prop
  | _, [] => True
  | x, b :: w => (site x.1 = z → b = x.2.opposite) ∧
    ∀ y, L.move (x.1,b) = some y → wordStraightAt site L z y w

/-- The observed report still admits a straight blank exactly when the
initial report admitted it and each subsequent departure at that site
was straight. -/
theorem blank_report_after_word (site : ι → Site d) (L : ExteriorLinks ι d)
    (z : Site d) (start : ι × Port d) (C : DepartureCylinder d) (w : List (Port d))
    (final : ι × Port d) (R : DepartureCylinder d)
    (hR : routedHistory site L start C w = some (final,R)) :
    (false,Matching.straight d) ∈ R.localReport z ↔
      (false,Matching.straight d) ∈ C.localReport z ∧ wordStraightAt site L z start w := by
  induction w generalizing start C with
  | nil =>
    simp only [routedHistory,List.foldl_nil,Option.some.injEq,Prod.mk.injEq] at hR
    obtain ⟨rfl,rfl⟩ := hR
    simp [wordStraightAt]
  | cons b w ih =>
    cases hm : L.move (start.1,b) with
    | none =>
      have hn : ∀ w : List (Port d),
          w.foldl (fun r b => routeRecord site L b r) none = none := by
        intro w
        induction w with
        | nil => rfl
        | cons b w ih => exact ih
      have hnone : routeRecord site L b (some (start,C)) = none := by simp [routeRecord,hm]
      simp only [routedHistory,List.foldl_cons] at hR
      rw [hnone,hn] at hR
      cases hR
    | some y =>
      have he : routedHistory site L y (C.observe (site start.1) (departureReport start.2 b))
          w = some (final,R) := by
        simpa [routedHistory,List.foldl_cons,routeRecord,hm] using hR
      rw [ih _ _ he]
      have hy : (∀ a, L.move (start.1,b) = some a → wordStraightAt site L z a w) ↔
          wordStraightAt site L z y w := by simp [hm]
      rw [wordStraightAt,hy]
      by_cases hz : z = site start.1
      · subst z
        rw [DepartureCylinder.localReport_observe_same]
        change (_ ∧ start.2.opposite = b) ∧ _ ↔ _ ∧ (_ → b = start.2.opposite) ∧ _
        simp [eq_comm,and_assoc]
      · rw [DepartureCylinder.localReport_observe_other C _ _ _ hz]
        simp [Ne.symm hz]

end LorentzMirror.Escape.RootLate
