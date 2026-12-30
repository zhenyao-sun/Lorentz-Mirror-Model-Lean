import LorentzMirror.Escape.Retention.ClippedProbeSeededPlan

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory ProbabilityTheory LorentzMirror.Escape.Coefficient ClippedProbeScale
open scoped Classical BigOperators ENNReal

variable {I : Type*} [Fintype I] {B : ℕ}

noncomputable def tapeMean (n : ℕ) (f : (Fin n → ProbeSeed I B) → ℝ) : ℝ :=
  (∑ tape, f tape)/(Fintype.card (Fin n → ProbeSeed I B):ℝ)

theorem tapeMean_const (hB : 0 < B) (n : ℕ) (c : ℝ) : tapeMean (I := I) (B := B) n (fun _ => c) = c := by
  haveI : Nonempty (Fin B) := ⟨⟨0,hB⟩⟩
  have h : (Fintype.card (Fin n → ProbeSeed I B) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold tapeMean
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

theorem tapeMean_succ (n : ℕ) (f : (Fin (n+1) → ProbeSeed I B) → ℝ) :
    tapeMean (n+1) f =
      (∑ head : ProbeSeed I B, tapeMean n (fun tail => f (Fin.cons head tail)))/
        (Fintype.card (ProbeSeed I B):ℝ) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => ProbeSeed I B)
  have he : (∑ tape, f tape) =
      ∑ a : ProbeSeed I B × (Fin n → ProbeSeed I B), f (Fin.cons a.1 a.2) :=
    (e.sum_comp f).symm
  have hc : Fintype.card (Fin (n+1) → ProbeSeed I B) =
      Fintype.card (ProbeSeed I B)*Fintype.card (Fin n → ProbeSeed I B) :=
    (Fintype.card_congr e).symm.trans (Fintype.card_prod _ _)
  unfold tapeMean
  rw [he,hc]
  push_cast
  rw [Fintype.sum_prod_type,← Finset.sum_div]
  ring

variable [Nonempty I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)
variable {p κ : ℝ} {k : ℕ} (geom : BatchGeometry report k p κ)

noncomputable def seededMean (η : MarkedEnvironment d) (score : BatchOutcome → ℝ)
    (n : ℕ) (starts : Finset (FlightVelocity width)) : ℝ :=
  tapeMean n (fun seeds => score (report.seededBatchOutcome geom η n seeds starts))

theorem seededMean_zero (η : MarkedEnvironment d) (score : BatchOutcome → ℝ) (hB : 0 < box p)
    (starts : Finset (FlightVelocity width)) :
    report.seededMean geom η score 0 starts = score .success :=
  tapeMean_const hB 0 _

theorem seededMean_succ (η : MarkedEnvironment d) (score : BatchOutcome → ℝ) (hB : 0 < box p)
    (n : ℕ) (starts : Finset (FlightVelocity width)) :
    let M := horizon p
    let A := report.batchAvailable η starts M (rowCap p)
    report.seededMean geom η score (n+1) starts =
      if abortThreshold p (Fintype.card I) ≤ (report.batchMarks η starts M).card then score .abort
      else if A.Nonempty then availablePlaneAverage A (fun j u =>
        if (report.clippedQueryStep (fun z => (η z).2))^[M] (some (geom.start j u)) = none then score .dead
        else report.seededMean geom η score n (insert (geom.start j u) starts))
      else score .dead := by
  intro M A
  dsimp only [M,A]
  by_cases hab : abortThreshold p (Fintype.card I) ≤ (report.batchMarks η starts (horizon p)).card
  · rw [ite_eq_left hab]
    unfold seededMean
    simp only [seededBatchOutcome,ite_eq_left hab]
    exact tapeMean_const (I := I) hB _ _
  · rw [ite_eq_right hab]
    by_cases ha : (report.batchAvailable η starts (horizon p) (rowCap p)).Nonempty
    · rw [ite_eq_left ha]
      unfold seededMean
      rw [tapeMean_succ]
      simp only [seededBatchOutcome,ite_eq_right hab,dite_eq_left ha,Fin.cons_zero,Fin.cons_succ]
      rw [← seed_average_eq_availablePlaneAverage hB ha]
      congr 1
      apply Finset.sum_congr rfl
      intro head _
      let a := head.action ha
      by_cases he : (report.clippedQueryStep (fun z => (η z).2))^[horizon p] (some (geom.start a.1 a.2)) = none
      · simp only [a,he,ite_true]
        exact tapeMean_const (I := I) hB _ _
      · simp only [a,he,ite_false]
    · rw [ite_eq_right ha]
      unfold seededMean
      simp only [seededBatchOutcome,ite_eq_right hab,dite_eq_right ha]
      exact tapeMean_const (I := I) hB _ _

theorem seededBatchOutcome_measurable (n : ℕ) (seeds : Fin n → ProbeSeed I (box p))
    (starts : Finset (FlightVelocity width)) :
    Measurable (fun η => report.seededBatchOutcome geom η n seeds starts) := by
  apply measurable_of_interior_congr (width := width) (lower := lower) (positive := positive)
  intro η ξ h
  induction n generalizing starts with
  | zero => rfl
  | succ n ih =>
      have he (s : Finset (FlightVelocity width)) z (hz : z ∈ report.batchKnown η s (horizon p)) :
          ξ z = η z := (h z (report.batchKnown_subset_inside η s _ hz)).symm
      unfold seededBatchOutcome
      rw [report.batchMarks_congr_on_record (he starts),report.batchAvailable_congr_on_record (he starts)]
      split
      · rfl
      · dsimp only
        split
        · rename_i ha
          let a := (seeds 0).action ha
          let x := geom.start a.1 a.2
          have hx : x ∈ insert x starts := Finset.mem_insert_self _ _
          rw [report.batchState_congr_on_record (he (insert x starts)) hx (le_refl _)]
          split
          · rfl
          · exact ih (fun i => seeds i.succ) (insert x starts)
        · rfl

end LorentzMirror.Retention.ClippedUnionExterior
