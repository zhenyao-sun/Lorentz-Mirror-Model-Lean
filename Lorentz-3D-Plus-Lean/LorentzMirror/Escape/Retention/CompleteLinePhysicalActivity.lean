import LorentzMirror.Moments.ActivityBridge
import LorentzMirror.Moments.RetainedCell
import LorentzMirror.Escape.Retention.IncompletePhysicalLine

namespace LorentzMirror.Retention

open LorentzMirror.Moments.CutVolume
open scoped Classical

variable {d B : ℕ}

/-- Incoming row origin, one physical bond before the zero-coordinate
site of the cell. The last outgoing port is the bond at time B. -/
def completeLineOrigin (corner : Site d) (L : CellLine d B) : Site d :=
  (fun i => corner i+(L.base i).val) - Port.displacement (L.axis,true)

private theorem completeLine_positive_state (corner : Site d) (L : CellLine d B) (k : Fin B) :
    (L.site corner k,(L.axis,true)) = lineBond (completeLineOrigin corner L) (L.axis,true) (k.val+1) := by
  apply Prod.ext
  · funext i
    by_cases hi : i = L.axis
    · subst i
      simp [CellLine.site,lineBond,completeLineOrigin,Port.displacement,L.axial_zero]
    · simp [CellLine.site,lineBond,completeLineOrigin,Port.displacement,hi]
  · rfl

private theorem completeLine_negative_state (corner : Site d) (L : CellLine d B) (k : Fin B) :
    (L.site corner k,(L.axis,false)) =
      reverseState (lineBond (completeLineOrigin corner L) (L.axis,true) k.val) := by
  apply Prod.ext
  · funext i
    by_cases hi : i = L.axis
    · subst i
      simp [CellLine.site,lineBond,completeLineOrigin,reverseState,Port.displacement,L.axial_zero]
      ring
    · simp [CellLine.site,lineBond,completeLineOrigin,reverseState,Port.displacement,hi]
  · rfl

/-- The cut-volume complete-line predicate is exactly the activity
test on all B+1 bonds of the directed row, including both face ports. -/
theorem completeLine_iff_fullRowActive (V : LorentzMirror.Moments.CutVolume d)
    (ω : Environment d) (corner : Site d) (hcell : cellSites corner B ⊆ V.sites)
    (L : CellLine d B) (hB : 0 < B) :
    V.CompleteLine ω hcell L ↔ ∀ t ≤ B,
      Active ω (keptBonds V.sites V.cuts) (lineBond (completeLineOrigin corner L) (L.axis,true) t) := by
  have hpos (k : Fin B) : V.Active ω (.inl (V.lineDart hcell L k true)) ↔
      Active ω (keptBonds V.sites V.cuts) (lineBond (completeLineOrigin corner L) (L.axis,true) (k.val+1)) := by
    rw [V.active_iff_retention]
    change Active ω (keptBonds V.sites V.cuts) (L.site corner k,(L.axis,true)) ↔ _
    rw [completeLine_positive_state]
  have hneg (k : Fin B) : V.Active ω (.inl (V.lineDart hcell L k false)) ↔
      Active ω (keptBonds V.sites V.cuts) (lineBond (completeLineOrigin corner L) (L.axis,true) k.val) := by
    rw [V.active_iff_retention]
    change Active ω (keptBonds V.sites V.cuts) (L.site corner k,(L.axis,false)) ↔ _
    rw [completeLine_negative_state,active_reverseState]
  constructor
  · intro h t ht
    rcases lt_or_eq_of_le ht with hlt | he
    · exact (hneg ⟨t,hlt⟩).mp (h _ false)
    · subst t
      have hlast := (hpos ⟨B-1,by omega⟩).mp (h _ true)
      change Active ω (keptBonds V.sites V.cuts)
        (lineBond (completeLineOrigin corner L) (L.axis,true) (B-1+1)) at hlast
      rwa [Nat.sub_add_cancel (show 1 ≤ B by omega)] at hlast
  · intro h k side
    cases side
    · exact (hneg k).mpr (h k.val k.isLt.le)
    · exact (hpos k).mpr (h (k.val+1) k.isLt)

end LorentzMirror.Retention
