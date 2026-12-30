import LorentzMirror.Escape.Retention.ClippedComparisonRepeatCharge
import LorentzMirror.Escape.Retention.PhysicalFrozenSurvivalMass

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ProbabilityTheory

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Concrete additional stopping tests on the physical replay:
the parsed record must respect the row and flight caps, and any
known-site query must be covered by the preceding probe record
for this box. The caller can insert the fixed-time selection test. -/
noncomputable def clippedProbeRecordStop (C F : ℕ) (x : FlightVelocity width)
    (known : Finset (Site d)) (prior : Finset (FlightVelocity width))
    (rows : Finset (ClippedProbeRow (d := d) width)) (other : List (Port d) → Prop)
    (h : List (Port d)) : Prop :=
  let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
  let replay := physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite)) h
  other h ∨ ∃ a, replay.2 = some a ∧
      ((¬∃ f ≤ F, report.GuardedVisitTape C rows x h.reverse f) ∨
        (physical a.1 ∈ known ∧ ¬∃ u ∈ prior, physical u.1 = physical a.1))

/-- The actual conditional one-probe comparison with all safe
repeat charges evaluated. The remaining stopping charge is the
mass of the first failure of the explicitly stated physical tests. -/
theorem clippedConditionalSurvival_le_first_record_failure
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    (C : ℕ) (hC : ∀ j i, C ≤ width j i) (F : ℕ)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (x : FlightVelocity width)
    (known : Finset (Site d)) (record : known → Matching d)
    (hpos : environmentLaw d p (probePriorEvent known record []) ≠ 0)
    (prior : Finset (FlightVelocity width))
    (rows : Finset (ClippedProbeRow (d := d) width))
    (hold : ∀ u ∈ prior, ClippedProbeRow.canonicalOfPort u ∈ rows)
    (other : List (Port d) → Prop) (n : ℕ) :
    let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
    let start := (x.1,x.2.opposite)
    let P := physicalProbeFreshKernel report.exteriorLinks physical p (some start)
    let extra := report.clippedProbeRecordStop C F x known prior rows other
    let stop h := physicalProbeUnsafeCost report.exteriorLinks physical (some start) known record h = 1 ∨ extra h
    let S := probeSafeKernel P stop
    let reward h := if (physicalProbeReplay report.exteriorLinks physical (some start) h).2 ≠ none then (1 : ℝ) else 0
    (((environmentLaw d p)[|probePriorEvent known record []])
      {ω | frozenProbeSurvives report.exteriorLinks physical ω n start}).toReal ≤
      probePayoff S reward n [] +
      (∑ j ∈ Finset.range n, probePayoff S (fun h => @ite ℝ (stop h) (Classical.propDecidable _) 1 0) j []) +
      p*((2*F*(rows.card+2*F)+1 : ℕ) : ℝ) := by
  intro physical start P extra stop S reward
  have h := physicalProbeFrozenSurvival_cond_le report.exteriorLinks physical hp start known record hpos extra n
  have hbudget := report.comparisonSafeRepeatCharge_le hgeom hlink C hC F hp x known record
    prior rows hold stop n
  have hsafe (h : List (Port d)) (a : FlightVelocity width) (hs : ¬stop h)
      (ha : (physicalProbeReplay report.exteriorLinks physical (some start) h).2 = some a) :
      ∃ f ≤ F, report.GuardedVisitTape C rows x h.reverse f := by
    by_contra hh
    exact hs (Or.inr (Or.inr ⟨a,ha,Or.inl hh⟩))
  have hcovered (h : List (Port d)) (a : FlightVelocity width) (hs : ¬stop h)
      (ha : (physicalProbeReplay report.exteriorLinks physical (some start) h).2 = some a)
      (hk : physical a.1 ∈ known) : ∃ u ∈ prior, physical u.1 = physical a.1 := by
    by_contra hh
    exact hs (Or.inr (Or.inr ⟨a,ha,Or.inr ⟨hk,hh⟩⟩))
  have hb := hbudget hsafe hcovered
  rw [probeCharge_eq_sum_prefix] at hb
  exact h.trans (add_le_add le_rfl hb)

end LorentzMirror.Retention.ClippedUnionExterior
