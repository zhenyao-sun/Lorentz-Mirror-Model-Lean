import LorentzMirror.Escape.Retention.ProbeBoundaryCount
import LorentzMirror.Escape.Retention.ProbeLineExclusions
import LorentzMirror.Escape.Retention.PhysicalProbeVisits

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}

variable (report : ClippedUnionExterior (width := width) lower positive)

private def exteriorPortLine (a : (Σ j, ClippedGrid (width j)) × Port d) : ProbeLine d :=
  ⟨a.2.1,clippedSite (lower a.1.1) (positive a.1.1) a.1.2⟩

/-- Potential turn sites which the same flight could revisit after
one live exterior hop to a transverse line. The site lies in the
starting box and on both physical lines. -/
def transversePivot (x : Σ j, ClippedGrid (width j)) : Prop :=
  ∃ a y : (Σ j, ClippedGrid (width j)) × Port d,
    a.1.1 = x.1 ∧
    ClippedBoundary (lower a.1.1) (positive a.1.1) (a.1.2,a.2) ∧
    report.link a = some y ∧ a.2.1 ≠ y.2.1 ∧
    (exteriorPortLine (lower := lower) (positive := positive) a).Contains
      (clippedSite (lower x.1) (positive x.1) x.2) ∧
    (exteriorPortLine (lower := lower) (positive := positive) y).Contains
      (clippedSite (lower x.1) (positive x.1) x.2)

/-- If the second transverse fragment of the actual flight revisits
its first site, that first site belongs to the pivot set. -/
theorem transversePivot_of_flight_revisit
    (j j' : I) (i i' : Fin d) (x : ClippedGrid (width j)) (y : ClippedGrid (width j'))
    (s t : Bool) (start last : Fin (width j i)) (q : Fin (width j' i'))
    (hlast : last.val+1 = width j i) (hi : i ≠ i')
    (hlink : report.link (flightState j i x s last) = some (⟨j',y⟩,(i',t)))
    (hsite : clippedSite (lower j) (positive j) (flightState j i x s start).1.2 =
      clippedSite (lower j') (positive j') (flightState j' i' y (!t) q).1.2) :
    report.transversePivot (flightState j i x s start).1 := by
  refine ⟨flightState j i x s last,(⟨j',y⟩,(i',t)),rfl,
    flightState_boundary_of_end (lower := lower) (positive := positive) j i x s last hlast,
    hlink,hi,?_,?_⟩
  · intro r hr
    simp only [exteriorPortLine,ProbeLine.axis,flightState] at hr
    simp [exteriorPortLine,flightState,clippedSite,Function.update_of_ne hr]
  · intro r hr
    simp only [exteriorPortLine,ProbeLine.axis] at hr
    change clippedSite (lower j) (positive j) (flightState j i x s start).1.2 r =
      clippedSite (lower j') (positive j') y r
    rw [hsite]
    simp [flightState,clippedSite,Function.update_of_ne hr]

/-- Each oriented physical boundary port witnesses at most one
transverse pivot, even when it links to another clipped box. -/
theorem transversePivot_card_le (W : ℕ) (hW : ∀ j i, width j i ≤ W) :
    (Finset.univ.filter report.transversePivot).card ≤ Fintype.card I*(2*d)*W^(d-1) := by
  classical
  let S := Finset.univ.filter report.transversePivot
  let Boundary := {a : (Σ j, ClippedGrid (width j)) × Port d //
    ClippedBoundary (lower a.1.1) (positive a.1.1) (a.1.2,a.2)}
  let pick (x : ↥S) := (Finset.mem_filter.mp x.property).2.choose
  have hdata (x : ↥S) := (Finset.mem_filter.mp x.property).2.choose_spec
  let dst (x : ↥S) := (hdata x).choose
  have hd (x : ↥S) := (hdata x).choose_spec
  let f (x : ↥S) : Boundary := ⟨pick x,(hd x).2.1⟩
  have hinj : Function.Injective f := by
    intro x x' h
    have ha : pick x = pick x' := congrArg Subtype.val h
    have hy : dst x = dst x' := by
      apply Option.some.inj
      exact ((hd x).2.2.1).symm.trans ((congrArg report.link ha).trans (hd x').2.2.1)
    have hj : x.val.1 = x'.val.1 := (hd x).1.symm.trans (congrArg (fun a => a.1.1) ha |>.trans (hd x').1)
    have hxl := (hd x).2.2.2.2.1
    have hxr := (hd x).2.2.2.2.2
    have hyl := (hd x').2.2.2.2.1
    have hyr := (hd x').2.2.2.2.2
    change (exteriorPortLine (lower := lower) (positive := positive) (pick x')).Contains _ at hyl
    change (exteriorPortLine (lower := lower) (positive := positive) (dst x')).Contains _ at hyr
    rw [← ha] at hyl
    rw [← hy] at hyr
    have hx := ProbeLine.intersection_unique _ _ (hd x).2.2.2.1 hxl hxr hyl hyr
    apply Subtype.ext
    rcases x with ⟨⟨j,u⟩,hu⟩
    rcases x' with ⟨⟨j',v⟩,hv⟩
    change j = j' at hj
    subst j'
    exact congrArg (fun z => (⟨j,z⟩ : Σ j, ClippedGrid (width j)))
      (clippedSite_injective (lower j) (positive j) hx)
  exact (Fintype.card_coe S ▸ Fintype.card_le_of_injective f hinj).trans
    (union_boundary_card_le (lower := lower) (positive := positive) W hW)

/-- At deterministic late times the fresh mass of the transverse
pivot hazard is at most the atom cap times the boundary size, the
number of incoming directions, and the transverse-turn probability. -/
theorem transversePivot_charge_le (W : ℕ) (hW : ∀ j i, width j i ≤ W)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (T : ℕ)
    (mass : (Σ j, ClippedGrid (width j)) × Port d → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (hcap : ∀ x, mass x ≤ c) :
    p*(∑ t ∈ Finset.range T, ∑ x ∈ Finset.univ.filter report.transversePivot, ∑ v : Port d,
      (propagateMass (report.exteriorLinks.forwardMatrix p))^[t] mass (x,v))
      ≤ p*((T : ℝ)*((Fintype.card I*(2*d)*W^(d-1) : ℕ) : ℝ)*(2*d : ℝ)*c) := by
  refine mul_le_mul_of_nonneg_left ?_ hp.1
  refine (report.exteriorLinks.fresh_previous_sites_visit_mass_le hp _ T mass c hc hcap).trans ?_
  have hcard := report.transversePivot_card_le W hW
  gcongr

end LorentzMirror.Retention.ClippedUnionExterior
