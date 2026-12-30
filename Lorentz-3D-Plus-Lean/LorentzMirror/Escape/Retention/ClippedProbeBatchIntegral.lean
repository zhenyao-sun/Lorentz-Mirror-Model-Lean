import LorentzMirror.Escape.Retention.ClippedProbeBatchOneStage

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory ProbabilityTheory LorentzMirror.Escape.Coefficient
open scoped Classical ProbabilityTheory ENNReal

variable {I : Type*} [Fintype I] [Nonempty I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Integrating the one-stage survival payoff against any earlier
path weight determined by its full batch record multiplies its mass
by at most the uniform conditional survival bound. -/
theorem batchRecord_weighted_stage_le (p : ℝ)
    (starts : Finset (FlightVelocity width)) (M : ℕ)
    (weight : BatchRecord d → ℝ≥0∞) (payoff : MarkedEnvironment d → ℝ≥0∞)
    (hmeas : Measurable payoff) (cap : ℝ≥0∞)
    (hcap : ∀ η, weight (report.batchRecord η starts M) ≠ 0 →
      let cell := {ξ | report.batchRecord ξ starts M = report.batchRecord η starts M}
      markedEnvironmentLaw d p cell ≠ 0 →
      (∫⁻ ξ, payoff ξ ∂((markedEnvironmentLaw d p)[|cell])) ≤ cap) :
    (∫⁻ η, weight (report.batchRecord η starts M) * payoff η ∂(markedEnvironmentLaw d p)) ≤
      (∫⁻ η, weight (report.batchRecord η starts M) ∂(markedEnvironmentLaw d p)) * cap := by
  let μ := markedEnvironmentLaw d p
  haveI : IsProbabilityMeasure μ := by unfold μ markedEnvironmentLaw; infer_instance
  let Obs := Set.range (fun η => report.batchRecord η starts M)
  let cell (r : Obs) := {η | report.batchRecord η starts M = r.val}
  have hmeasCell (r : Obs) : MeasurableSet (cell r) := by
    obtain ⟨η,he⟩ := r.property
    unfold cell
    rw [← he]
    exact report.batchRecord_fiber_measurable η starts M
  have hdis : Pairwise fun r q : Obs => Disjoint (cell r) (cell q) := by
    intro r q hne
    exact Set.disjoint_left.mpr fun η hr hq => hne (Subtype.ext (hr.symm.trans hq))
  have huni : ⋃ r, cell r = Set.univ := by
    ext η
    simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
    exact ⟨⟨report.batchRecord η starts M,η,rfl⟩,rfl⟩
  have hrestrict (r : Obs) : ∀ᵐ η ∂μ.restrict (cell r), report.batchRecord η starts M = r.val :=
    ae_restrict_mem (hmeasCell r)
  have hweight (r : Obs) :
      (∫⁻ η in cell r, weight (report.batchRecord η starts M) ∂μ) =
        weight r.val * μ (cell r) := by
    calc
      _ = ∫⁻ _ in cell r, weight r.val ∂μ := lintegral_congr_ae (by
        filter_upwards [hrestrict r] with η he
        rw [he])
      _ = _ := by simp
  have hstage (r : Obs) :
      (∫⁻ η in cell r, weight (report.batchRecord η starts M) * payoff η ∂μ) ≤
        (∫⁻ η in cell r, weight (report.batchRecord η starts M) ∂μ) * cap := by
    have heq :
        (∫⁻ η in cell r, weight (report.batchRecord η starts M) * payoff η ∂μ) =
          weight r.val * ∫⁻ η in cell r, payoff η ∂μ := by
      calc
        _ = ∫⁻ η in cell r, weight r.val * payoff η ∂μ := lintegral_congr_ae (by
          filter_upwards [hrestrict r] with η he
          rw [he])
        _ = _ := lintegral_const_mul _ hmeas
    rw [heq,hweight,mul_assoc]
    by_cases hw : weight r.val = 0
    · simp [hw]
    by_cases hz : μ (cell r) = 0
    · rw [Measure.restrict_eq_zero.mpr hz,lintegral_zero_measure,hz,zero_mul]
    obtain ⟨η,hη⟩ := r.property
    have hlocal : (∫⁻ ξ, payoff ξ ∂μ[|cell r]) ≤ cap := by
      change report.batchRecord η starts M = r.val at hη
      have hw' : weight (report.batchRecord η starts M) ≠ 0 := by rw [hη]; exact hw
      simpa only [hη] using hcap η hw' (by simpa only [hη] using hz)
    rw [ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul] at hlocal
    have hcond :
        (∫⁻ ξ in cell r, payoff ξ ∂μ) ≤ μ (cell r)*cap := by
      calc
        _ = μ (cell r)*((μ (cell r))⁻¹ * ∫⁻ ξ in cell r, payoff ξ ∂μ) := by
          rw [← mul_assoc,ENNReal.mul_inv_cancel hz (measure_ne_top μ _),one_mul]
        _ ≤ _ := by gcongr
    gcongr
  change (∫⁻ η, weight (report.batchRecord η starts M) * payoff η ∂μ) ≤
    (∫⁻ η, weight (report.batchRecord η starts M) ∂μ) * cap
  calc
    _ = ∑' r : Obs, ∫⁻ η in cell r, weight (report.batchRecord η starts M) * payoff η ∂μ := by
      rw [← lintegral_iUnion hmeasCell hdis,huni,Measure.restrict_univ]
    _ ≤ (∑' r : Obs, ∫⁻ η in cell r, weight (report.batchRecord η starts M) ∂μ)*cap := by
      rw [← ENNReal.tsum_mul_right]
      exact ENNReal.tsum_le_tsum hstage
    _ = _ := by rw [← lintegral_iUnion hmeasCell hdis,huni,Measure.restrict_univ]

end LorentzMirror.Retention.ClippedUnionExterior
