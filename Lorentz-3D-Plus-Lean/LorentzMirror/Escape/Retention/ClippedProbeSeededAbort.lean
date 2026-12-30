import LorentzMirror.Escape.Retention.ClippedProbeSeededSuccess

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory ProbabilityTheory LorentzMirror.Escape.Coefficient ClippedProbeScale
open scoped Classical BigOperators ENNReal

variable {I : Type*} [Fintype I] [Nonempty I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)
variable {p κ : ℝ} {k : ℕ} (geom : BatchGeometry report k p κ)

theorem seededMean_accept_add (η : MarkedEnvironment d) (n : ℕ) (s : Finset (FlightVelocity width)) :
    report.seededMean geom η BatchOutcome.acceptScore n s =
      report.seededMean geom η BatchOutcome.successScore n s +
        report.seededMean geom η BatchOutcome.abortScore n s := by
  unfold seededMean tapeMean
  rw [← add_div,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro seed _
  cases he : report.seededBatchOutcome geom η n seed s <;>
    simp [he,BatchOutcome.acceptScore,BatchOutcome.successScore,BatchOutcome.abortScore]

/-- Averaging over the finite independent seed tape keeps the
standalone exponential marked-abort upper bound. -/
theorem seededMean_abort_le (hp : p ∈ Set.Icc 0 1) (hB : 0 < box p) :
    (∫⁻ η, ENNReal.ofReal (report.seededMean geom η BatchOutcome.abortScore
      (trials p (Fintype.card I)) ∅) ∂(markedEnvironmentLaw d p)) ≤
      ENNReal.ofReal (Real.exp (-p*((trials p (Fintype.card I)*horizon p:ℕ):ℝ))) := by
  haveI : Nonempty (Fin (box p)) := ⟨⟨0,hB⟩⟩
  let n := trials p (Fintype.card I)
  let U := Fin n → ProbeSeed I (box p)
  let C := Fintype.card U
  let μ := markedEnvironmentLaw d p
  let E (seed : U) := {η | report.seededBatchOutcome geom η n seed ∅ = BatchOutcome.abort}
  let q := ENNReal.ofReal (Real.exp (-p*((n*horizon p:ℕ):ℝ)))
  have hC : (0:ℝ) < C := by exact_mod_cast Fintype.card_pos
  have he (seed : U) : MeasurableSet (E seed) := by
    have hsingleton : MeasurableSet ({BatchOutcome.abort} : Set BatchOutcome) := trivial
    exact (report.seededBatchOutcome_measurable geom n seed ∅) hsingleton
  have hi (seed : U) : Measurable ((E seed).indicator (fun _ => (1:ℝ≥0∞))) :=
    measurable_const.indicator (he seed)
  have hrewrite (η : MarkedEnvironment d) :
      ENNReal.ofReal (report.seededMean geom η BatchOutcome.abortScore n ∅) =
        (C:ℝ≥0∞)⁻¹ * ∑ seed : U, (E seed).indicator (fun _ => (1:ℝ≥0∞)) η := by
    unfold seededMean tapeMean
    rw [ENNReal.ofReal_div_of_pos hC,ENNReal.ofReal_natCast,div_eq_mul_inv,mul_comm,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => by
        cases report.seededBatchOutcome geom η n i ∅ <;> simp [BatchOutcome.abortScore])]
    refine congrArg (fun z => (C:ℝ≥0∞)⁻¹*z) (Finset.sum_congr rfl fun i _ => ?_)
    cases hh : report.seededBatchOutcome geom η n i ∅ <;> simp [E,hh,BatchOutcome.abortScore]
  change (∫⁻ η, ENNReal.ofReal (report.seededMean geom η BatchOutcome.abortScore n ∅) ∂μ) ≤ q
  simp_rw [hrewrite]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hi i),lintegral_finsetSum _ fun i _ => hi i]
  simp_rw [lintegral_indicator (he _),lintegral_const,one_mul,Measure.restrict_apply_univ]
  calc
    _ ≤ (C:ℝ≥0∞)⁻¹ * ∑ _ : U, q := by
      gcongr
      exact report.seededBatch_abort_le geom geom.injective hp _
    _ = q := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
      change (C:ℝ≥0∞)⁻¹ * (C:ℝ≥0∞) * q = q
      rw [ENNReal.inv_mul_cancel (by exact_mod_cast hC.ne') (by simp),one_mul]

end LorentzMirror.Retention.ClippedUnionExterior
