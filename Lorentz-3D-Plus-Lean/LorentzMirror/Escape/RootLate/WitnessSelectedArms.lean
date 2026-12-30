import LorentzMirror.Escape.Retention.ClippedExteriorArmCount
import LorentzMirror.Escape.Retention.PhysicalWitnessExteriorArm

namespace LorentzMirror.Retention.ClippedUnionExterior

open ArrowGraph
open scoped Classical

variable {d : ℕ} {region : Finset (Site d)} {I : Type*} [Fintype I]
    {width : I → Fin d → ℕ} {lower : I → Site d} {positive : I → Fin d → Bool}

/-- A successful selected-witness report has enough arm-rich boxes
in its actual clipped exterior. The first-entry certificate is the
one used by the original fair-slice shortfall theorem. -/
theorem richBoxes_of_selectedWitness_firstEntries
    (B : BoxOrientation region ∅) (ω : Environment d)
    (P : B.graph.DirectedAssignment) (hP : B.Realizes ω P)
    (hchart : ∀ j i, positive j i = true)
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hsub : clippedUnionPhysicalInterior (width := width) lower positive ⊆ (region : Set (Site d)))
    (W s k : ℕ) (hW : 0 < W) (hd : 0 < d)
    (hwidth : ∀ j i, width j i ≤ 3*W) (hcount : Fintype.card I ≤ s)
    {p κ : ℝ} (hp : 0 < p) (hκ : 0 < κ)
    (hpaths : 2*κ*s*(W:ℝ)^(d-1)/(p*W) ≤ (k+1:ℕ))
    (source : Fin (k+1) ↪ {a : B.Label // B.graph.tail a = none})
    (first : Fin (k+1) ↪ B.erasedArrival (clippedUnionPhysicalInterior (width := width) lower positive))
    (hfirst : ∀ j, EndsAt
      (eraseAt (P.next B.graph) (B.erasedArrival (clippedUnionPhysicalInterior (width := width) lower positive)))
      (source j).val (first j).val) :
    let report := fromPhysicalExterior lower positive ω (region : Set (Site d)) hgeom
    let threshold := κ*(W:ℝ)^(d-1)/(p*W)
    ∃ port : Fin (k+1) ↪ BoundaryLabel width,
      (∀ j, boundaryPhysicalState lower positive (port j) = reverseState (B.travel (first j).val)) ∧
      (∀ j, ClippedBoundary (lower (port j).1.1) (positive (port j).1.1)
        ((port j).1.2,(port j).2) ∧ report.link (port j) = none) ∧
      let rich := Finset.univ.filter fun j => threshold ≤ ((firstEntryPorts port j).card:ℝ)
      κ*s/(2*(d:ℝ)*(3:ℝ)^(d-1)*(p*W)) ≤ (rich.card:ℝ) := by
  obtain ⟨port, hphysical, hport⟩ :=
    firstEntries_embed_killingPorts B ω P hP hchart hgeom hsub source first hfirst
  refine ⟨port,hphysical,hport,?_⟩
  exact richBoxes_card_lower_of_selectedFirstEntries
    (fromPhysicalExterior lower positive ω (region : Set (Site d)) hgeom)
    W s hW hd hwidth hcount hp hκ port hport (by simpa only [Fintype.card_fin] using hpaths)

end LorentzMirror.Retention.ClippedUnionExterior
