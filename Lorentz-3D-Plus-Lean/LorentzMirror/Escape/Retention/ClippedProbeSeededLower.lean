import LorentzMirror.Escape.Retention.ClippedProbeSeededSuccess

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory ProbabilityTheory LorentzMirror.Escape.Coefficient ClippedProbeScale
open scoped Classical BigOperators ENNReal

variable {I : Type*} [Fintype I] [Nonempty I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)
variable {p κ : ℝ} {k : ℕ} (geom : BatchGeometry report k p κ)

/-- All specified physical planes are defective at the indicated
fraction in the fixed clipped exterior. -/
def allBatchDefects (ρ : ℝ) (ω : Environment d) : Prop :=
  ∀ j, planeProbeDefect report.exteriorLinks (batchPhysical (lower := lower) (positive := positive))
    ω (fun u => ((geom.start j u).1,(geom.start j u).2.opposite)) ρ

/-- Every live prior state, before or after marked abort, satisfies
the pointwise repeated lower bound on the simultaneous defect event. -/
theorem seededAccept_ge_of_defects {ε ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (scale : Admissible d k κ ε p)
    (budget : ∀ runs marks spent : ℕ, runs ≤ trials p (Fintype.card I) →
      marks < abortThreshold p (Fintype.card I) → spent ≤ trials p (Fintype.card I)*horizon p →
       2*((marks*(2*d)+2*runs)*(box p/4+1)+spent) ≤ rowCap p*Fintype.card I*(box p/4+1))
    (η : MarkedEnvironment d) (hblank : ∀ z, (η z).1 = false → (η z).2 = Matching.straight d)
    (defects : report.allBatchDefects geom ρ (fun z => (η z).2)) (n : ℕ)
    (s : Finset (FlightVelocity width)) (hcount : s.card+n ≤ trials p (Fintype.card I))
    (hlive : ∀ x ∈ s, (report.clippedQueryStep (fun z => (η z).2))^[horizon p] (some x) ≠ none) :
    ρ^n ≤ report.seededMean geom η BatchOutcome.acceptScore n s := by
  have hB : 0 < box p := by have := scale.room.1; omega
  let M := horizon p
  let phys := batchPhysical (width := width) (lower := lower) (positive := positive)
  let step := report.clippedQueryStep (fun z => (η z).2)
  have hM : 0 < M := by
    have h := scale.blockMass
    have hh := scale.aligned
    unfold alignedHorizon at hh
    omega
  induction n generalizing s with
  | zero =>
      rw [report.seededMean_zero geom η BatchOutcome.acceptScore hB]
      simp [BatchOutcome.acceptScore]
  | succ n ih =>
      rw [report.seededMean_succ geom η _ hB]
      let A := report.batchAvailable η s M (rowCap p)
      by_cases hab : (report.batchMarks η s M).card < abortThreshold p (Fintype.card I)
      · rw [ite_eq_right (not_le.mpr hab)]
        have hliv (x) (hx : x ∈ s) : step^[M-1] (some x) ≠ none := by
          intro hf
          have he := hlive x hx
          change step^[M] (some x) ≠ none at he
          rw [show M = M-1+1 by omega,Function.iterate_succ_apply',hf] at he
          exact he rfl
        have hs : s.card ≤ trials p (Fintype.card I) := by omega
        have hb := budget s.card (report.batchMarks η s M).card (s.card*M) hs hab
          (Nat.mul_le_mul_right _ hs)
        have hA : Fintype.card I ≤ 2*A.card :=
          report.batchAvailable_card η hblank s hM (W := box p/4+1) (by omega) geom.widthLower hliv hb
        have ha : A.Nonempty := by
          apply Finset.card_pos.mp
          have hh := Fintype.card_pos (α := I)
          omega
        rw [ite_eq_left ha]
        let test (j : I) (u : Fin (box p) × Fin (box p)) : ℝ :=
          if step^[M] (some (geom.start j u)) = none then 0 else ρ^n
        haveI : Nonempty ↥A := ha.to_subtype
        have hmass := uniformAvailablePlaneDefect_survival_mass_ge hB (↥A)
          report.exteriorLinks phys (fun z => (η z).2)
          (fun j u => ((geom.start j.val u).1,(geom.start j.val u).2.opposite)) M ρ
          (fun j => defects j.val)
        have he :
            ρ ≤ ∑ j ∈ A, (1/(A.card:ℝ))*∑ u : Fin (box p) × Fin (box p), (1/(box p:ℝ)^2)*
              (if step^[M] (some (geom.start j u)) ≠ none then 1 else 0) := by
          rw [← Finset.sum_coe_sort A]
          have hiff (j : ↥A) (u : Fin (box p) × Fin (box p)) :
              frozenProbeSurvives report.exteriorLinks phys (fun z => (η z).2) M
                ((geom.start j.val u).1,(geom.start j.val u).2.opposite) ↔
                step^[M] (some (geom.start j.val u)) ≠ none :=
            report.frozenProbeSurvives_iff_query geom.chart _ (geom.start j.val u) M
          simp_rw [hiff] at hmass
          simpa only [Fintype.card_coe] using hmass
        have hlow : ρ^(n+1) ≤ availablePlaneAverage A test := by
          rw [pow_succ,mul_comm (ρ^n)]
          refine (mul_le_mul_of_nonneg_right he (pow_nonneg hρ.1 _)).trans_eq ?_
          unfold availablePlaneAverage
          simp_rw [Finset.sum_mul,mul_assoc]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases ht : step^[M] (some (geom.start j u)) = none <;> simp [test,ht]
        refine hlow.trans ?_
        unfold availablePlaneAverage
        apply Finset.sum_le_sum
        intro j _
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        let x := geom.start j u
        by_cases hd : step^[M] (some x) = none
        · have he : (report.clippedQueryStep (fun z => (η z).2))^[horizon p] (some (geom.start j u)) = none := hd
          simp [test,hd,x,he,BatchOutcome.acceptScore]
        · have hcd : (insert x s).card+n ≤ trials p (Fintype.card I) :=
            (Nat.add_le_add_right (Finset.card_insert_le _ _) _).trans (by omega)
          have hls : ∀ y ∈ insert x s, step^[M] (some y) ≠ none := by
            intro y hy
            rcases Finset.mem_insert.mp hy with he | he
            · rwa [he]
            · exact hlive y he
          have he : (report.clippedQueryStep (fun z => (η z).2))^[horizon p] (some (geom.start j u)) ≠ none := hd
          simpa only [test,x,ite_eq_right hd,ite_eq_right he] using ih (insert x s) hcd hls
      · have hh : abortThreshold p (Fintype.card I) ≤ (report.batchMarks η s M).card := by omega
        rw [ite_eq_left hh]
        exact pow_le_one₀ hρ.1 hρ.2

end LorentzMirror.Retention.ClippedUnionExterior
