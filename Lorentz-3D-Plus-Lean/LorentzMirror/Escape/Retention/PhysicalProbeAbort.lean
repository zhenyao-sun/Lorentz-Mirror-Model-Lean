import LorentzMirror.Escape.Retention.PhysicalClippedExteriorReport
import LorentzMirror.Escape.Retention.ProbeAdaptiveMarkAbort
import LorentzMirror.Escape.Retention.MarkedExposure

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical ProbabilityTheory ENNReal

variable {d : ℕ}

theorem adaptiveDisclosedMarks_congr_on (choose : List (Bool × Matching d) → Site d)
    (inside : Finset (Site d)) (hin : ∀ h, choose h ∈ inside)
    {η ξ : Site d → Bool × Matching d} (hEq : ∀ x ∈ inside, η x = ξ x) (M : ℕ) :
    adaptiveDisclosedMarks choose η M = adaptiveDisclosedMarks choose ξ M := by
  have hrec (n : ℕ) : adaptiveMarkRecord choose η n = adaptiveMarkRecord choose ξ n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [adaptiveMarkRecord,ih,hEq _ (hin _)]
  have hsites (h : List (Bool × Matching d)) : adaptiveMarkSites choose h ⊆ inside := by
    induction h with
    | nil => exact Finset.empty_subset _
    | cons a h ih =>
        intro x hx
        rcases Finset.mem_insert.mp hx with he | he
        · rw [he]
          exact hin _
        · exact ih he
  unfold adaptiveDisclosedMarks
  rw [hrec]
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx,hmark⟩
    exact ⟨hx, by rw [← hEq x (hsites _ hx)]; exact hmark⟩
  · rintro ⟨hx,hmark⟩
    exact ⟨hx, by rw [hEq x (hsites _ hx)]; exact hmark⟩

namespace ClippedUnionExterior

variable {I : Type*} [Fintype I] {width : I → Fin d → ℕ}

/-- Abort from too many newly discovered marks has exponentially
small conditional probability after conditioning on the actual
original clipped-union exterior. The choice of each next query
may depend on the full earlier record of all the probes. -/
theorem adaptiveAbort_cond_physicalExterior_le
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (ambient : Finset (Site d))
    (lower : I → Site d) (positive : I → Fin d → Bool)
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (links : BoundaryLabel width → Option (BoundaryLabel width))
    (hpos : markedEnvironmentLaw d p
      {ω | (fromPhysicalExterior lower positive (fun x => (ω x).2) ambient hgeom).link = links} ≠ 0)
    (choose : List (Bool × Matching d) → Site d)
    (hin : ∀ h, choose h ∈ clippedUnionInteriorFinset (width := width) lower positive)
    (M k : ℕ) (hk : 6*p*M ≤ k) :
    ((markedEnvironmentLaw d p)[|{ω | (fromPhysicalExterior lower positive
      (fun x => (ω x).2) ambient hgeom).link = links}])
      {η | k ≤ (adaptiveDisclosedMarks choose η M).card} ≤ ENNReal.ofReal (Real.exp (-p*M)) := by
  let inside := clippedUnionInteriorFinset (width := width) lower positive
  let μ := markedEnvironmentLaw d p
  let E := {ω : Site d → Bool × Matching d |
    (fromPhysicalExterior lower positive (fun x => (ω x).2) ambient hgeom).link = links}
  let extend (f : inside → Bool × Matching d) (x : Site d) : Bool × Matching d :=
    if hx : x ∈ inside then f ⟨x,hx⟩ else (false,Matching.straight d)
  let A := {f : inside → Bool × Matching d | k ≤ (adaptiveDisclosedMarks choose (extend f) M).card}
  have he : {η | k ≤ (adaptiveDisclosedMarks choose η M).card} = inside.restrict ⁻¹' A := by
    ext η
    change (k ≤ (adaptiveDisclosedMarks choose η M).card) ↔
      k ≤ (adaptiveDisclosedMarks choose (extend (inside.restrict η)) M).card
    rw [adaptiveDisclosedMarks_congr_on choose inside hin (ξ := extend (inside.restrict η))
      (fun x hx => by simp [extend,hx,Finset.restrict])]
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hmap : (μ[|E]).map inside.restrict = μ.map inside.restrict := by
    have hc := marked_interior_law_cond_physicalExterior lower positive p ambient hgeom links hpos
    exact hc.trans (markedEnvironmentLaw_map_profile p inside).symm
  change (μ[|E]) _ ≤ _
  rw [he,← Measure.map_apply (Finset.measurable_restrict inside) hA,hmap,
    Measure.map_apply (Finset.measurable_restrict inside) hA,← he]
  exact adaptiveDisclosedMarks_abort_le choose M k hp hk

end ClippedUnionExterior
end LorentzMirror.Retention
