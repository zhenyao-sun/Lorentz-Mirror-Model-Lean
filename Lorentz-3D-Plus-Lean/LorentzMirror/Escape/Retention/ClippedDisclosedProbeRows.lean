import LorentzMirror.Escape.Retention.ClippedPriorProbeReplay
import LorentzMirror.Escape.Retention.PhysicalPlaneDefectSurvival
import LorentzMirror.Escape.Retention.PhysicalLineSpacing

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

private def physicalArrivalFlip (a : FlightVelocity width) : FlightVelocity width :=
  (a.1,a.2.opposite)

/-- In the uniformly positive spatial charts, flipping incoming
ports exchanges the frozen physical replay with the forward
velocities of the clipped query tape. -/
theorem frozenProbeStep_eq_clippedQueryStep
    (hchart : ∀ j i, positive j i = true)
    (ω : Environment d) (a : Option (FlightVelocity width)) :
    (frozenProbeStep report.exteriorLinks
      (fun z : Σ j, ClippedGrid (width j) => clippedSite (lower z.1) (positive z.1) z.2) ω
      (a.map physicalArrivalFlip)).map physicalArrivalFlip = report.clippedQueryStep ω a := by
  cases a with
  | none => rfl
  | some u =>
      have hc (j : I) (v : Port d) : clippedPort (positive j) v = v := by
        obtain ⟨i,s⟩ := v
        simp [clippedPort,hchart]
      simp [frozenProbeStep,physicalArrivalFlip,clippedQueryStep,clippedQueryDeparture,straightNext,
        boundaryPhysicalState,hc]
      rfl

/-- The full distinct set of marked sites disclosed over the
actual decision clock of each already completed probe. -/
noncomputable def priorProbesDisclosedMarks {J : Type*}
    (η : Site d → Bool × Matching d) (runs : Finset J)
    (start : J → FlightVelocity width) (clock : J → ℕ) :
    Finset (Σ j, ClippedGrid (width j)) :=
  runs.biUnion fun i => (Finset.range (clock i+1)).biUnion fun t =>
    ((report.clippedQueryStep (fun z => (η z).2))^[t] (some (start i))).elim ∅ fun a =>
      if (η (boundaryPhysicalState lower positive a).1).1 then {a.1} else ∅

/-- The actual disclosed mark budget and spent clocks imply the
next probe has at least half the physical boxes available.
Each record retains all real queries, including a final arrival
whose following decision kills. -/
theorem actualPriorProbes_available_boxes {J : Type*}
    (η : Site d → Bool × Matching d)
    (hblank : ∀ z, (η z).1 = false → (η z).2 = Matching.straight d)
    (runs : Finset J) (start : J → FlightVelocity width) (clock : J → ℕ)
    (hlive : ∀ i, (report.clippedQueryStep (fun z => (η z).2))^[clock i] (some (start i)) ≠ none)
    (W L : ℕ) (hWpos : 0 < W) (hW : ∀ j i, W ≤ width j i) :
    let marks := report.priorProbesDisclosedMarks η runs start clock
    (2*((marks.card*(d+1)+2*runs.card)*W+∑ i ∈ runs, (clock i+1))
      ≤ L*Fintype.card I*W) →
    ∃ tape : ∀ i : ↥runs, report.PriorProbeRun marks (clock i.val),
      (∀ i (t : Fin (clock i.val+1)),
        (report.clippedQueryStep (fun z => (η z).2))^[t.val] (some (start i.val)) = some ((tape i).arrival t)) ∧
      Fintype.card I ≤ 2*(Finset.univ.filter fun j =>
        ((Finset.univ.biUnion fun i : ↥runs => (tape i).usedRows report).filter
          fun r => r.box = j).card ≤ L ∧ (marks.filter fun z => z.1 = j).card ≤ L).card := by
  intro marks hbudget
  have hoff (i : ↥runs) (t : ℕ) (ht : t < clock i.val) (a : FlightVelocity width)
      (ha : (report.clippedQueryStep (fun z => (η z).2))^[t] (some (start i.val)) = some a)
      (hs : a.1 ∉ marks) : (η (boundaryPhysicalState lower positive a).1).2 = Matching.straight d := by
    apply hblank
    cases hflag : (η (boundaryPhysicalState lower positive a).1).1 with
    | false => rfl
    | true =>
        exfalso
        apply hs
        exact Finset.mem_biUnion.mpr ⟨i.val,i.property,Finset.mem_biUnion.mpr
          ⟨t,Finset.mem_range.mpr (by omega),by simp [ha,hflag]⟩⟩
  have hex (i : ↥runs) := report.priorProbeRun_of_actual_queries (fun z => (η z).2) marks
    (start i.val) (clock i.val) (hoff i) (hlive i.val)
  choose tape ht using hex
  refine ⟨tape,ht,?_⟩
  apply PriorProbeRun.priorProbeRuns_available_boxes report Finset.univ (fun i : ↥runs => clock i.val)
    tape W L hWpos hW
  have hsum : (∑ i : ↥runs, (clock i.val+1)) = ∑ i ∈ runs, (clock i+1) :=
    Finset.sum_coe_sort runs (fun i => clock i+1)
  rw [hsum,Finset.card_univ,Fintype.card_coe]
  exact hbudget

end LorentzMirror.Retention.ClippedUnionExterior
