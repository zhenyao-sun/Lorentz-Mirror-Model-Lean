import LorentzMirror.Escape.Retention.PhysicalSlicePlane
import LorentzMirror.Escape.Retention.ClippedProbeExpansionScale
import LorentzMirror.Escape.Retention.WitnessPlaneFrame

namespace LorentzMirror.Retention.ClippedProbeScale

open LorentzMirror.Moments.CutVolume ClippedUnionExterior
open scoped Classical

variable {n : ℕ} {I : Type*} [Fintype I]
variable {width : I → Fin (n+3) → ℕ} {lower : I → Site (n+3)}
variable {positive : I → Fin (n+3) → Bool}

/-- A specific failed slice in the actual good-cell test yields either
a local full-row spacing witness or the clipped circuit defect in the
same physical two-plane. -/
theorem physicalSlice_failure_spacing_or_defect {p : ℝ} [NeZero (box p)]
    (hp : 0 < p) (V : LorentzMirror.Moments.CutVolume (n+3))
    (corner : Site (n+3)) (hc : cellSites corner (box p) ⊆ V.sites)
    (L : CellLine (n+3) (box p)) (axis : Fin (n+3)) (haxis : L.axis ≠ axis)
    (η : Site (n+3) → Bool × Matching (n+3))
    (hblank : ∀ x, (η x).1 = false → (η x).2 = Matching.straight (n+3))
    (hs : ∀ j i, positive j i = true)
    (hg : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hr : spacingRadius p ≤ box p)
    (hdens : p^(1/5:ℝ)*(box p:ℝ)^2+(box p:ℝ) ≤
       ((spacingQuota p:ℕ):ℝ)*((spacingRadius p:ℕ):ℝ)) :
    let frame := (witnessPlaneFrame L.axis axis haxis).val
    let origin := physicalSlicePlaneOrigin corner frame L
    ∀ start : Fin (box p) × Fin (box p) → BoundaryLabel width,
      (∀ u, boundaryPhysicalState lower positive (start u) =
        (probePlaneStart frame origin u,(frame (.inr true),false))) →
      expansionSliceQuota p <
        (Finset.univ.filter fun k : Fin (box p) =>
          CellLine.atOffset axis (Function.update L.base L.axis k) ∉
            V.actualCompleteLines corner hc (fun x => (η x).2)).card →
      η ∈ fullPlaneSpacingFailure p (frame (.inr true)) (origin (frame (.inr true))-1)
        (incomingPlaneRows frame origin (box p)) ∨
      planeProbeDefect (fromPhysicalExterior lower positive (fun z => (η z).2) V.sites hg).exteriorLinks
        (fun a => clippedSite (lower a.1) (positive a.1) a.2) (fun z => (η z).2) start (p^(1/5:ℝ)) := by
  classical
  intro frame origin start hstart hfail
  have hside : frame (.inr false) = L.axis := (witnessPlaneFrame L.axis axis haxis).property.1
  have hforward : frame (.inr true) = axis := (witnessPlaneFrame L.axis axis haxis).property.2
  have he := incomplete_slice_eq_fullPlane_count V (fun x => (η x).2) corner hc frame L hside.symm
  simp only [actualCompleteLines,Finset.mem_filter,Finset.mem_univ,true_and,← hforward] at hfail
  rw [he] at hfail
  have hζ : 0 ≤ spacingZeta p*(box p:ℝ) := by
    unfold spacingZeta
    positivity
  have hdensity := (Nat.floor_lt hζ).mp hfail
  exact fullPlane_incomplete_spacing_or_clippedDefect hp frame origin V.sites
    (keptBonds_finite V.sites V.cuts)
    (fun _ h => (physicalBond_mem_keptBonds.mp h).2.1)
    hs hg start hstart η hblank hr hdens hdensity

end LorentzMirror.Retention.ClippedProbeScale
