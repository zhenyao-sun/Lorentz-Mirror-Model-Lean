import LorentzMirror.Escape.RootLate.BlankRecord
import LorentzMirror.Escape.RootLate.FreshTransverseCharge

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d : ℕ} {ι : Type*}

/-- Both half-bonds used by a preceding straight transmission are
included in the incidence record. -/
def straightUsedAt (used : Finset (Site d × Port d)) (z : Site d) (a : Port d) : Prop :=
  (z,a) ∈ used ∧ (z,a.opposite) ∈ used

theorem port_same_axis_eq_or_opposite (a b : Port d) (h : a.1 = b.1) :
    a = b ∨ a = b.opposite := by
  obtain ⟨i,s⟩ := a
  obtain ⟨j,t⟩ := b
  change i = j at h
  subst j
  cases s <;> cases t <;> simp [Port.opposite]

/-- A bond-simple continuation can revisit a preceding straight site
only on a transverse row. -/
theorem fresh_incidence_transverse (used : Finset (Site d × Port d))
    (z : Site d) (a b : Port d) (hused : straightUsedAt used z a)
    (hfresh : (z,b) ∉ used) : b.1 ≠ a.1 := by
  intro he
  rcases port_same_axis_eq_or_opposite b a he with rfl | rfl
  · exact hfresh hused.1
  · exact hfresh hused.2

/-- A live tape records each observed departure and the two actual
physical incidences used by that decision. -/
def traceIncidences (site : ι → Site d) (L : ExteriorLinks ι d) :
    ι × Port d → List (Port d) → Finset (Site d × Port d)
  | _, [] => ∅
  | x, b :: w => insert (site x.1,x.2) (insert (site x.1,b)
    (match L.move (x.1,b) with
    | none => ∅
    | some y => traceIncidences site L y w))

/-- A recorded straight visit supplies both used incidences. The
record is read in chronological order, stopping at the first kill. -/
def priorStraightVisit (site : ι → Site d) (L : ExteriorLinks ι d)
    (z : Site d) (a : Port d) : ι × Port d → List (Port d) → Prop
  | _, [] => False
  | x, b :: w =>
    (site x.1 = z ∧ x.2 = a ∧ b = a.opposite) ∨
      ∃ y, L.move (x.1,b) = some y ∧ priorStraightVisit site L z a y w

theorem priorStraightVisit_used (site : ι → Site d) (L : ExteriorLinks ι d)
    (z : Site d) (a : Port d) (s : ι × Port d) (w : List (Port d))
    (h : priorStraightVisit site L z a s w) :
    straightUsedAt (traceIncidences site L s w) z a := by
  induction w generalizing s with
  | nil => exact False.elim h
  | cons b w ih =>
    rcases h with ⟨hz,ha,hb⟩ | ⟨y,hy,hv⟩
    · simp [straightUsedAt,traceIncidences,hz,ha,hb]
    · have he := ih y hv
      constructor
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by
          simpa only [traceIncidences,hy] using he.1))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by
          simpa only [traceIncidences,hy] using he.2))

/-- Each repeated blank query on a monotone fragment is assigned to a
listed row which has its two used incidences at the query point.
Fresh incoming incidences force this row to be transverse. -/
theorem fragment_repeated_blank_budget {I : Type*} [Fintype I]
    (row : ProbeLine d) (arrive : I ↪ Site d) (hon : ∀ i, row.Contains (arrive i))
    (used : I → Finset (Site d × Port d)) (incoming : I → Port d)
    (haxis : ∀ i, (incoming i).1 = row.axis)
    (hfresh : ∀ i, (arrive i,incoming i) ∉ used i)
    (listed : Finset (ProbeLine d)) (repeated : I → Prop)
    (hcover : ∀ i, repeated i → ∃ line ∈ listed, line.Contains (arrive i) ∧
      ∃ a : Port d, a.1 = line.axis ∧ straightUsedAt (used i) (arrive i) a) :
    (Finset.univ.filter repeated).card ≤ listed.card := by
  refine (Finset.card_le_card (t := Finset.univ.filter (fun i =>
    ∃ v ∈ listed, row.axis ≠ v.axis ∧ v.Contains (arrive i))) ?_).trans
      (probeFragment_forbidden_count row arrive hon listed)
  intro i hi
  obtain ⟨v,hv,hvOn,a,ha,hu⟩ := hcover i (Finset.mem_filter.mp hi).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hv,?_,hvOn⟩
  rw [← haxis i,← ha]
  exact fresh_incidence_transverse (used i) (arrive i) a (incoming i) hu (hfresh i)

end LorentzMirror.Escape.RootLate
