import LorentzMirror.Escape.RootLate.PhysicalContactGraph
import LorentzMirror.Moments.ProjectionPhysicalGrid

namespace LorentzMirror.Retention.BoxOrientation

open LorentzMirror.Moments
open scoped Classical

variable {d width : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}

/-- The translated subdivision agrees with the physical cells of the
retained current construction, including cells at negative indices. -/
theorem faceCellIndex_of_mem_cell (origin idx z : Site d) (hwidth : 0 < width)
    (hz : z ∈ CutVolume.cellSites (scaledCellCorner origin width idx) width) :
    faceCellIndex origin width z = idx := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
  funext i
  change (origin i + (width : ℤ) * idx i + (u i : ℤ) - origin i) / (width : ℤ) = idx i
  apply (Int.ediv_eq_iff_of_pos (by exact_mod_cast hwidth)).mpr
  have hlo : 0 ≤ (u i : ℤ) := by exact_mod_cast Nat.zero_le (u i).val
  have hhi : (u i : ℤ) < (width : ℤ) := by exact_mod_cast (u i).isLt
  rw [mul_comm (idx i)]
  constructor <;> linarith

variable (B : BoxOrientation region cuts)

/-- An internal segment of a physical retained cell has no midpoint
contact. Boundary links remain contacts even within a cell. -/
theorem not_faceContact_of_same_cell (origin idx : Site d) (hwidth : 0 < width) (a : B.Label)
    (ht : B.graph.tail a ≠ none) (hh : B.graph.head a ≠ none)
    (h1 : (B.travel a).1 ∈ CutVolume.cellSites (scaledCellCorner origin width idx) width)
    (h2 : (reverseState (B.travel a)).1 ∈ CutVolume.cellSites (scaledCellCorner origin width idx) width) :
    a ∉ B.physicalFaceContacts origin width := by
  intro he
  change a ∈ Finset.univ.filter _ at he
  rcases (Finset.mem_filter.mp he).2 with hn | hn | hne
  · exact ht hn
  · exact hh hn
  · exact hne ((faceCellIndex_of_mem_cell origin idx _ hwidth h1).trans
      (faceCellIndex_of_mem_cell origin idx _ hwidth h2).symm)

/-- A labelled bond between distinct physical retained cells keeps
its own midpoint in the refined report graph. -/
theorem faceContact_of_distinct_cells (origin x y : Site d) (hwidth : 0 < width) (a : B.Label)
    (hxy : x ≠ y)
    (h1 : (B.travel a).1 ∈ CutVolume.cellSites (scaledCellCorner origin width x) width)
    (h2 : (reverseState (B.travel a)).1 ∈ CutVolume.cellSites (scaledCellCorner origin width y) width) :
    a ∈ B.physicalFaceContacts origin width := by
  apply B.mem_physicalFaceContacts_of_crossing
  rwa [faceCellIndex_of_mem_cell origin x _ hwidth h1,faceCellIndex_of_mem_cell origin y _ hwidth h2]

end LorentzMirror.Retention.BoxOrientation
