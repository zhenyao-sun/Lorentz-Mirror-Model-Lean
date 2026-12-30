import LorentzMirror.Escape.RootLate.PhysicalFaceRows
import LorentzMirror.Escape.RootLate.FiniteExteriorLocality

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d B : ℕ}

/-- Replace the exterior field while keeping exactly the same box and root. -/
def LongRootBox.withExterior (Q : LongRootBox d B) (ω : Environment d) :
    LongRootBox d B := { Q with exterior := ω }

noncomputable def exteriorReportField (outside : Finset (Site d)) (report : outside → Matching d) :
    Environment d := fun z => if hz : z ∈ outside then report ⟨z,hz⟩ else Matching.straight d

/-- Good reports read only original matching answers outside the
cell and inside the enclosing box. The witness face is oriented in
the chart consumed by the exact fixed-exterior estimate. -/
noncomputable def goodRootExteriorReports (Q : LongRootBox d B) (outer : Finset (Site d))
    (p κ : ℝ) : Finset (↥(outer \ gridRegion Q.low Q.sign B) → Matching d) := by
  let outside := outer \ gridRegion Q.low Q.sign B
  exact Finset.univ.filter fun report =>
    ∃ v : Port d, ∃ arms : Finset (Row Q.positive v.1),
      let Q' := (Q.withExterior (exteriorReportField outside report)).reorient
        (Function.update Q.sign v.1 v.2)
      (∀ u ∈ arms, (gridExteriorLinks Q'.low Q'.sign Q'.exterior Q'.keep).move
        (rowPoint Q'.positive v.1
          ((routedPhysicalGrid Q'.positive Q'.low Q'.sign Q'.exterior Q'.keep Q'.keepsInterior).order v.1)
          u ⟨B-1,by have := Q.positive; omega⟩,
          ((routedPhysicalGrid Q'.positive Q'.low Q'.sign Q'.exterior Q'.keep Q'.keepsInterior).port v.1).opposite)
          = none) ∧
      (κ/(p*B))*Fintype.card (Grid d B) ≤ (RoutedRows.groundSites Q'.positive v.1 arms).card

/-- Actual terminal paths give a good finite exterior matching report
with the exact arm normalization. The last arrival outside the
enclosing box uses no reported matching. -/
theorem exteriorReport_good_of_boxTerminals (Q : LongRootBox d B) (hd : 0 < d)
    (outer : Finset (Site d)) (ω : Environment d) (hkeep : Q.keep = (↑outer : Set (Site d)))
    {I : Type*} [Fintype I] (s : I ↪ BoxTerminal outer ∅)
    (hvisit : ∀ i, ∃ m ≤ terminalLength ω (keptBonds_finite outer ∅) (s i).val,
      (stateAt ω (s i).val.val m).1 ∈ gridRegion Q.low Q.sign B)
    (p κ : ℝ) (hp : 0 < p)
    (hcount : (Fintype.card (Port d):ℝ)*κ*(B:ℝ)^(d-1)/(p*B) ≤ Fintype.card I) :
    (outer \ gridRegion Q.low Q.sign B).restrict ω ∈ goodRootExteriorReports Q outer p κ := by
  let outside := outer \ gridRegion Q.low Q.sign B
  let base := Q.withExterior ω
  let report := outside.restrict ω
  obtain ⟨v,arms,hkill,hground⟩ := killedRows_density_of_terminals base hd outer ω hkeep
    (fun _ _ => rfl) s hvisit p κ hp hcount
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,v,arms,?_,hground⟩
  let sign := Function.update Q.sign v.1 v.2
  let Q' := (Q.withExterior (exteriorReportField outside report)).reorient sign
  let S := base.reorient sign
  have hrow (x : Grid d B) (a : Port d) :
      (gridExteriorLinks Q'.low Q'.sign Q'.exterior Q'.keep).move (x,a) =
        (gridExteriorLinks S.low S.sign S.exterior S.keep).move (x,a) := by
    have he : ∀ z ∈ Q.keep, z ∉ gridRegion Q.low sign B →
        exteriorReportField outside report z = ω z := by
      intro z hk hn
      have ho : z ∈ outer := by rw [hkeep] at hk; exact hk
      have hz : z ∉ gridRegion Q.low Q.sign B := by
        rwa [gridRegion_orientation_eq Q.low sign Q.sign B] at hn
      have hmem : z ∈ outside := Finset.mem_sdiff.mpr ⟨ho,hz⟩
      simp [exteriorReportField,hmem,report,Finset.restrict]
    let e := gridSiteEquiv (B := B) Q.low sign
    change (physicalRouteWithin _ (exteriorReportField outside report) Q.keep (e x,a)).map _ =
      (physicalRouteWithin _ ω Q.keep (e x,a)).map _
    rw [physicalRouteWithin_eq_of_kept_exterior _ Q.keep he]
    rfl
  intro u hu
  change (gridExteriorLinks Q'.low Q'.sign Q'.exterior Q'.keep).move _ = none
  rw [hrow]
  exact hkill u hu

end LorentzMirror.Escape.RootLate
