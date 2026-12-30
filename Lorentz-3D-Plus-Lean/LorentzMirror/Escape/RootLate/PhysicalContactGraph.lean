import LorentzMirror.Escape.RootLate.ExactContactRoutes
import LorentzMirror.Escape.Retention.PhysicalCompression

namespace LorentzMirror.Retention.BoxOrientation

open scoped Classical

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))

/-- Physical cell indices in the translated base grid. -/
def faceCellIndex (origin : Site d) (width : ℕ) (z : Site d) : Site d :=
  fun i => (z i - origin i) / (width : ℤ)

/-- Exactly the boundary arrows and arrows that cross a base-cell
face receive contact midpoints. -/
noncomputable def physicalFaceContacts (origin : Site d) (width : ℕ) : Finset B.Label :=
  Finset.univ.filter fun a =>
    B.graph.tail a = none ∨ B.graph.head a = none ∨
      faceCellIndex origin width (B.travel a).1 ≠
      faceCellIndex origin width (reverseState (B.travel a)).1

noncomputable def physicalContactFeasible :
    Nonempty (B.graph.ReportCompletions (B.physicalReports flags known)) :=
  ⟨B.activeReportsEquiv flags known hW (Classical.choice hW)⟩

noncomputable def physicalContactCompression (origin : Site d) (width : ℕ) :=
  B.graph.contactCompression (B.physicalReports flags known)
    (B.physicalFaceContacts origin width) (B.physicalContactFeasible flags known hW)

noncomputable def physicalContactAssignments (origin : Site d) (width : ℕ) :
    B.ActiveCompletions flags known ≃
      (B.physicalContactCompression flags known hW origin width).graph.AcyclicAssignments :=
  (B.activeReportsEquiv flags known hW).trans
    ((B.graph.contactAssignmentEquiv (B.physicalReports flags known)
      (B.physicalFaceContacts origin width)).trans
      (B.physicalContactCompression flags known hW origin width).completions)

theorem mem_physicalFaceContacts_of_terminal (origin : Site d) (width : ℕ) (a : B.Label)
    (h : B.graph.tail a = none ∨ B.graph.head a = none) :
    a ∈ B.physicalFaceContacts origin width := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.elim Or.inl (fun h => Or.inr (Or.inl h))⟩

theorem mem_physicalFaceContacts_of_crossing (origin : Site d) (width : ℕ) (a : B.Label)
    (h : faceCellIndex origin width (B.travel a).1 ≠
      faceCellIndex origin width (reverseState (B.travel a)).1) :
    a ∈ B.physicalFaceContacts origin width :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (Or.inr h)⟩

/-- Each contact retains the label of its own physical arrow. -/
noncomputable def physicalContactSite (origin : Site d) (width : ℕ) :
    ↥(B.physicalFaceContacts origin width) ↪
      (B.physicalContactCompression flags known hW origin width).graph.OccupiedSite :=
  ArrowGraph.ContactCompression.site (B.physicalContactFeasible flags known hW)

end LorentzMirror.Retention.BoxOrientation
