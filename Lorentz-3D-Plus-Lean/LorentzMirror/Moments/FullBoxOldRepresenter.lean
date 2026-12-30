import LorentzMirror.Moments.FullBoxCellGeometry
import LorentzMirror.Moments.OldStraightMeanRepresenter
import LorentzMirror.Moments.FiniteGroundingBudget

namespace LorentzMirror.Moments
open CutVolume LorentzMirror.Retention DirectedNetwork
open scoped Classical BigOperators

variable {d B b top : ℕ} [NeZero B]

namespace CutVolume

variable {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool}
  (anchor : Site d) (hb : 0 < b) (L K M : ℕ) (h : ℝ)

/-- Every actual retained cell admits an old complete line and its
first marked point has a marked successor. -/
theorem momentCellMeans_oldLine
    (hK : K < B) (transverse : Fin d → Fin d) (hne : ∀ i, transverse i ≠ i)
    (axis : Fin d) (hh : 2 * (d : ℝ) < h)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hroot : physicalTileGood b (momentCellBase V ω mark anchor B L K M h) top 0) :
    let X := momentCellMeans anchor hb L K M h hK transverse hne hh blank hroot
    ∀ i, ∃ line : X.Lines i, 0 < X.markCount i line.val line.property := by
  intro X i
  let test := momentCellMeans_localTest anchor hb L K M h hK transverse hne hh blank hroot i
  let l : CellLine d B := CellLine.atOffset axis (fun _ => 0)
  obtain ⟨k,hk⟩ := test.exists_complete_transverse hK l (transverse axis) (hne axis)
  let line : X.Lines i := ⟨_,hk⟩
  refine ⟨line,?_⟩
  have hm := test.twoMarks_of_slope hK transverse hne hh line.val line.property
  rw [X.marks i line.val line.property] at hm
  omega

end CutVolume

end LorentzMirror.Moments
