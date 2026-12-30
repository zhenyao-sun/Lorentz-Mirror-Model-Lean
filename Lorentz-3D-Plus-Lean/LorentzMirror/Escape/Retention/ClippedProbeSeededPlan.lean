import LorentzMirror.Escape.Retention.ClippedProbeQueryRound
import LorentzMirror.Escape.Retention.ClippedProbeBatchRandomization

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory ProbabilityTheory LorentzMirror.Escape.Coefficient ClippedProbeScale
open scoped Classical ENNReal BigOperators

variable {I : Type*} [Fintype I] [Nonempty I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)
variable {p κ : ℝ} {k : ℕ} (geom : BatchGeometry report k p κ)

inductive BatchOutcome
  | success
  | dead
  | abort
  deriving DecidableEq

instance : MeasurableSpace BatchOutcome := ⊤

structure SeededBatchResult (width : I → Fin d → ℕ) where
  outcome : BatchOutcome
  record : RoundRecord width

noncomputable def roundRecordAvailable (r : RoundRecord width) (L : ℕ) : Finset I :=
  Finset.univ.filter fun j =>
    (((r.seen.filter fun a => a.1.1 = j).image ClippedProbeRow.canonicalOfPort) ∪
      markedCanonicalRows (r.marked.filter fun a => a.1 = j)).card ≤ L

noncomputable def seededPlan :
    (n : ℕ) → (Fin n → ProbeSeed I (box p)) → RoundRecord width →
      ProbeQueryPlan d (SeededBatchResult width)
  | 0, _, r => .done ⟨.success,r⟩
  | n+1, seeds, r =>
      if abortThreshold p (Fintype.card I) ≤ r.marked.card then .done ⟨.abort,r⟩
      else
        let A := roundRecordAvailable r (rowCap p)
        if ha : A.Nonempty then
          let a := (seeds 0).action ha
          (report.roundPlan (horizon p) ⟨some (geom.start a.1 a.2),r⟩).bind fun next =>
            if next.current = none then .done ⟨.dead,next.record⟩
            else seededPlan n (fun i => seeds i.succ) next.record
        else .done ⟨.dead,r⟩

noncomputable def RoundRecord.physicalMarked (r : RoundRecord width) : Finset (Site d) :=
  r.marked.image (batchPhysical (lower := lower) (positive := positive))

theorem seededPlan_safe (n : ℕ) (seeds : Fin n → ProbeSeed I (box p)) (r : RoundRecord width) :
    ProbeQueryPlan.Safe (fun out => out.record.physicalMarked (lower := lower) (positive := positive))
      (r.physicalMarked (lower := lower) (positive := positive))
      (n*horizon p) (report.seededPlan geom n seeds r) := by
  induction n generalizing r with
  | zero => exact .done Finset.Subset.rfl
  | succ n ih =>
      unfold seededPlan
      split
      · exact .done Finset.Subset.rfl
      · dsimp only
        split
        · rename_i ha
          let a := (seeds 0).action ha
          rw [Nat.succ_mul,Nat.add_comm]
          refine (report.roundPlan_safe (horizon p) ⟨some (geom.start a.1 a.2),r⟩).bind _ ?_
          intro next
          split
          · exact .done Finset.Subset.rfl
          · exact ih (fun i => seeds i.succ) next.record
        · exact .done Finset.Subset.rfl

/-- Deterministic seeded execution stated directly in terms of the
actual physical iterates and previously completed starts. -/
noncomputable def seededBatchOutcome (η : MarkedEnvironment d) :
    (n : ℕ) → (Fin n → ProbeSeed I (box p)) → Finset (FlightVelocity width) → BatchOutcome
  | 0, _, _ => .success
  | n+1, seeds, starts =>
      if abortThreshold p (Fintype.card I) ≤ (report.batchMarks η starts (horizon p)).card then .abort
      else
        let A := report.batchAvailable η starts (horizon p) (rowCap p)
        if ha : A.Nonempty then
          let a := (seeds 0).action ha
          let x := geom.start a.1 a.2
          if (report.clippedQueryStep (fun z => (η z).2))^[horizon p] (some x) = none then .dead
          else seededBatchOutcome η n (fun i => seeds i.succ) (insert x starts)
        else .dead

theorem seededPlan_eval_of_batch (η : MarkedEnvironment d)
    (n : ℕ) (seeds : Fin n → ProbeSeed I (box p)) (starts : Finset (FlightVelocity width)) :
    ((report.seededPlan geom n seeds
      ⟨report.batchArrivals η starts (horizon p),report.batchMarks η starts (horizon p)⟩).eval η).outcome =
      report.seededBatchOutcome geom η n seeds starts := by
  let M := horizon p
  induction n generalizing starts with
  | zero => rfl
  | succ n ih =>
      unfold seededPlan seededBatchOutcome
      split
      · rfl
      · dsimp only
        have hA : roundRecordAvailable (⟨report.batchArrivals η starts M,report.batchMarks η starts M⟩ :
            RoundRecord width) (rowCap p) = report.batchAvailable η starts M (rowCap p) := rfl
        rw [hA]
        split
        · rename_i ha
          let a := (seeds 0).action ha
          let x := geom.start a.1 a.2
          simp only [dif_pos ha,ProbeQueryPlan.eval_bind]
          let initial : RoundResult width :=
            ⟨some x,⟨report.batchArrivals η starts M,report.batchMarks η starts M⟩⟩
          let result := (report.roundPlan M initial).eval η
          have he := report.roundPlan_eval η M initial
          change result.current = _ ∧ result.record.seen = _ ∧ result.record.marked = _ at he
          have hrecord : result.record =
              ⟨report.batchArrivals η (insert x starts) M,report.batchMarks η (insert x starts) M⟩ := by
            obtain ⟨_,hs,hm⟩ := he
            apply RoundRecord.ext
            · exact hs.trans (report.batchArrivals_insert η M starts x).symm
            · change result.record.marked = roundMarked (lower := lower) (positive := positive) η
                (report.batchArrivals η (insert x starts) M)
              rw [report.batchArrivals_insert,roundMarked_union]
              exact hm
          have hcur : result.current =
              (report.clippedQueryStep (fun z => (η z).2))^[M] (some x) := he.1
          change ((if result.current = none then
            ProbeQueryPlan.done (⟨BatchOutcome.dead,result.record⟩ : SeededBatchResult width)
            else report.seededPlan geom n (fun i => seeds i.succ) result.record).eval η).outcome = _
          rw [hcur,hrecord]
          split
          · rfl
          · exact ih (fun i => seeds i.succ) (insert x starts)
        · rfl

private theorem abort_plan_marks (η : MarkedEnvironment d)
    (n : ℕ) (seeds : Fin n → ProbeSeed I (box p)) (r : RoundRecord width)
    (h : ((report.seededPlan geom n seeds r).eval η).outcome = BatchOutcome.abort) :
    abortThreshold p (Fintype.card I) ≤ ((report.seededPlan geom n seeds r).eval η).record.marked.card := by
  induction n generalizing r with
  | zero => cases h
  | succ n ih =>
      by_cases hab : abortThreshold p (Fintype.card I) ≤ r.marked.card
      · simpa only [seededPlan,ite_eq_left hab,ProbeQueryPlan.eval]
      · simp only [seededPlan,ite_eq_right hab] at h ⊢
        by_cases ha : (roundRecordAvailable r (rowCap p)).Nonempty
        · simp only [dif_pos ha,ProbeQueryPlan.eval_bind] at h ⊢
          let a := (seeds 0).action ha
          let next := (report.roundPlan (horizon p) ⟨some (geom.start a.1 a.2),r⟩).eval η
          change ((if next.current = none then ProbeQueryPlan.done
            (⟨BatchOutcome.dead,next.record⟩ : SeededBatchResult width)
            else report.seededPlan geom n (fun i => seeds i.succ) next.record).eval η).outcome =
            .abort at h
          by_cases hdead : next.current = none
          · simp [hdead,ProbeQueryPlan.eval] at h
          · change abortThreshold p (Fintype.card I) ≤ ((if next.current = none then ProbeQueryPlan.done
              (⟨BatchOutcome.dead,next.record⟩ : SeededBatchResult width)
              else report.seededPlan geom n (fun i => seeds i.succ) next.record).eval η).record.marked.card
            rw [ite_eq_right hdead] at h ⊢
            exact ih (fun i => seeds i.succ) next.record h
        · simp [ha,ProbeQueryPlan.eval] at h

/-- For every deterministic seed tape the standalone marked-abort
term has the exact source exponential bound. -/
theorem seededBatch_abort_le (hgeom : Function.Injective
    (batchPhysical (width := width) (lower := lower) (positive := positive)))
    (hp : p ∈ Set.Icc 0 1) (seeds : Fin (trials p (Fintype.card I)) → ProbeSeed I (box p)) :
    markedEnvironmentLaw d p
      {η | report.seededBatchOutcome geom η (trials p (Fintype.card I)) seeds ∅ = .abort} ≤
      ENNReal.ofReal (Real.exp (-p*((trials p (Fintype.card I)*horizon p:ℕ):ℝ))) := by
  let n := trials p (Fintype.card I)
  let plan := report.seededPlan geom n seeds ⟨∅,∅⟩
  let marks (out : SeededBatchResult width) := out.record.physicalMarked (lower := lower) (positive := positive)
  have hsafe : ProbeQueryPlan.Safe marks ∅ (n*horizon p) plan := by
    have hh := report.seededPlan_safe geom n seeds ⟨∅,∅⟩
    simpa [RoundRecord.physicalMarked,marks] using hh
  let padding : Site d := 0
  refine (measure_mono (t := {η | abortThreshold p (Fintype.card I) ≤ (marks (plan.eval η)).card}) ?_).trans
    (hsafe.markAbort_le padding hp _ (abortThreshold_lower hp.1 _))
  intro η hη
  have he := report.seededPlan_eval_of_batch geom η n seeds ∅
  have hab : (plan.eval η).outcome = .abort := by
    have hh : (report.seededPlan geom n seeds
        ⟨report.batchArrivals η ∅ (horizon p),report.batchMarks η ∅ (horizon p)⟩).eval η =
        plan.eval η := by simp [batchArrivals,batchMarks,batchOldSites,plan]
    rw [← hh,he]
    exact hη
  have hm := report.abort_plan_marks geom η n seeds ⟨∅,∅⟩ hab
  change _ ≤ (marks (plan.eval η)).card
  unfold marks RoundRecord.physicalMarked
  rw [Finset.card_image_of_injective _ hgeom]
  exact hm

end LorentzMirror.Retention.ClippedUnionExterior
