import LorentzMirror.Escape.Retention.ClippedProbeSeededMean
import LorentzMirror.Escape.Retention.ClippedProbeRepeatedUpper

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory ProbabilityTheory LorentzMirror.Escape.Coefficient ClippedProbeScale
open scoped Classical BigOperators ENNReal

variable {I : Type*} [Fintype I] [Nonempty I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)
variable {p κ : ℝ} {k : ℕ} (geom : BatchGeometry report k p κ)

def BatchOutcome.successScore : BatchOutcome → ℝ
  | .success => 1
  | _ => 0

def BatchOutcome.abortScore : BatchOutcome → ℝ
  | .abort => 1
  | _ => 0

def BatchOutcome.acceptScore : BatchOutcome → ℝ
  | .dead => 0
  | _ => 1

theorem seededMean_nonneg (η : MarkedEnvironment d) (score : BatchOutcome → ℝ)
    (h : ∀ r, 0 ≤ score r) (n : ℕ) (s : Finset (FlightVelocity width)) :
    0 ≤ report.seededMean geom η score n s := by
  unfold seededMean tapeMean
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => h _)) (Nat.cast_nonneg _)

private theorem weight_ofReal {A : Finset I} (ha : A.Nonempty) (hB : 0 < box p) :
    ENNReal.ofReal ((1/(A.card:ℝ))*(1/(box p:ℝ)^2)) =
      (A.card:ℝ≥0∞)⁻¹ * ((box p:ℝ≥0∞)^2)⁻¹ := by
  have ha' : (0:ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr ha
  have hB' : (0:ℝ) < box p := by exact_mod_cast hB
  rw [ENNReal.ofReal_mul (by positivity),one_div,one_div,
    ENNReal.ofReal_inv_of_pos ha',ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hB'),
    ENNReal.ofReal_pow hB'.le]
  simp

noncomputable def seededSuccess (η : MarkedEnvironment d) (n : ℕ) (s : Finset (FlightVelocity width)) : ℝ≥0∞ :=
  ENNReal.ofReal (report.seededMean geom η BatchOutcome.successScore n s)

theorem seededSuccess_zero (η : MarkedEnvironment d) (s : Finset (FlightVelocity width)) (hB : 0 < box p) :
    report.seededSuccess geom η 0 s = 1 := by
  simp [seededSuccess,report.seededMean_zero geom η BatchOutcome.successScore hB s,BatchOutcome.successScore]

theorem seededSuccess_succ (η : MarkedEnvironment d) (n : ℕ)
    (s : Finset (FlightVelocity width)) (hB : 0 < box p) :
    report.seededSuccess geom η (n+1) s =
      ∑ a : BatchAction I p, report.batchStepWeight geom η s a *
        report.seededSuccess geom η n (insert (geom.start a.1 a.2) s) := by
  unfold seededSuccess
  rw [report.seededMean_succ geom η BatchOutcome.successScore hB]
  let A := report.batchAvailable η s (horizon p) (rowCap p)
  have hn (t : Finset (FlightVelocity width)) : 0 ≤ report.seededMean geom η BatchOutcome.successScore n t :=
    report.seededMean_nonneg geom η _ (by intro r; cases r <;> simp [BatchOutcome.successScore]) n t
  by_cases hab : (report.batchMarks η s (horizon p)).card < abortThreshold p (Fintype.card I)
  · rw [ite_eq_right (not_le.mpr hab)]
    by_cases ha : A.Nonempty
    · rw [ite_eq_left ha]
      let z (a : BatchAction I p) := if (report.clippedQueryStep (fun x => (η x).2))^[horizon p]
          (some (geom.start a.1 a.2)) = none then 0
          else report.seededMean geom η BatchOutcome.successScore n (insert (geom.start a.1 a.2) s)
      let c : ℝ := (1/(A.card:ℝ))*(1/(box p:ℝ)^2)
      have hz (a : BatchAction I p) : 0 ≤ z a := by
        unfold z
        split
        · exact le_rfl
        · exact hn _
      change ENNReal.ofReal (availablePlaneAverage A (fun j u => z (j,u))) = _
      have havg : availablePlaneAverage A (fun j u => z (j,u)) =
          ∑ a : BatchAction I p, if a.1 ∈ A then c*z a else 0 := by
        unfold availablePlaneAverage
        rw [Fintype.sum_prod_type]
        have hf : (Finset.univ.filter fun j : I => j ∈ A) = A := by ext j; simp
        rw [← hf,Finset.sum_filter,hf]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ A
        · simp only [hj,ite_true,Finset.mul_sum,c]
          apply Finset.sum_congr rfl
          intro u _
          ring
        · simp [hj]
      rw [havg,ENNReal.ofReal_sum_of_nonneg (fun a _ => by
        split
        · exact mul_nonneg (by dsimp [c]; positivity) (hz a)
        · exact le_rfl)]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hj : a.1 ∈ A
      · rw [ite_eq_left hj]
        unfold batchStepWeight
        have hj' : a.1 ∈ report.batchAvailable η s (horizon p) (rowCap p) := hj
        simp only [hj',hab,true_and]
        by_cases hd : (report.clippedQueryStep (fun x => (η x).2))^[horizon p]
            (some (geom.start a.1 a.2)) = none
        · simp [z,hd]
        · simp only [z,ite_eq_right hd,ite_eq_left hd]
          rw [ENNReal.ofReal_mul (by positivity),weight_ofReal ha hB]
      · simp [batchStepWeight,A,hj]
    · rw [ite_eq_right ha]
      have hnA (j : I) : j ∉ report.batchAvailable η s (horizon p) (rowCap p) := fun h => ha ⟨j,h⟩
      simp [batchStepWeight,A,hnA,BatchOutcome.successScore]
  · have hh : abortThreshold p (Fintype.card I) ≤ (report.batchMarks η s (horizon p)).card := by omega
    simp [batchStepWeight,hab,hh,BatchOutcome.successScore]

private theorem batchForward_pair_succ (η : MarkedEnvironment d) (n : ℕ)
    (reward : Finset (FlightVelocity width) → ℝ≥0∞) :
    (∑ s : Finset (FlightVelocity width), report.batchForward geom η (n+1) s * reward s) =
      ∑ prev : Finset (FlightVelocity width), report.batchForward geom η n prev *
        ∑ a : BatchAction I p, report.batchStepWeight geom η prev a *
          reward (insert (geom.start a.1 a.2) prev) := by
  simp only [batchForward,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun prev _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [eq_comm,mul_assoc]

theorem batchForward_seeded_pair (η : MarkedEnvironment d) (hB : 0 < box p) (n m : ℕ) :
    (∑ s : Finset (FlightVelocity width), report.batchForward geom η n s *
      report.seededSuccess geom η m s) = report.seededSuccess geom η (n+m) ∅ := by
  induction n generalizing m with
  | zero => simp [batchForward,Finset.sum_ite_eq']
  | succ n ih =>
      rw [report.batchForward_pair_succ geom]
      simp_rw [← report.seededSuccess_succ geom η m _ hB]
      rw [ih,show n+(m+1) = n+1+m by omega]

theorem seededSuccess_sum_forward (η : MarkedEnvironment d) (hB : 0 < box p) (n : ℕ) :
    report.seededSuccess geom η n ∅ =
      ∑ s : Finset (FlightVelocity width), report.batchForward geom η n s := by
  simpa [report.seededSuccess_zero geom η _ hB] using (report.batchForward_seeded_pair geom η hB n 0).symm

end LorentzMirror.Retention.ClippedUnionExterior
