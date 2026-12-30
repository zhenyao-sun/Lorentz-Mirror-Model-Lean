import LorentzMirror.Escape.Retention.ClippedProbeForwardBatch

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory ProbabilityTheory LorentzMirror.Escape.Coefficient ClippedProbeScale
open scoped Classical ProbabilityTheory ENNReal BigOperators

variable {I : Type*} [Fintype I] [Nonempty I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)
variable {p κ : ℝ} {k : ℕ} (geom : BatchGeometry report k p κ)

noncomputable def batchStepPayoff (η : MarkedEnvironment d) (s : Finset (FlightVelocity width)) : ℝ≥0∞ :=
  ∑ a : BatchAction I p, report.batchStepWeight geom η s a

theorem batchStepPayoff_measurable (s : Finset (FlightVelocity width)) :
    Measurable (fun η => report.batchStepPayoff geom η s) := by
  unfold batchStepPayoff
  exact Finset.measurable_sum _ (fun a _ => report.batchStepWeight_measurable geom s a)

theorem batchQuerySurvival_measurable (hchart : ∀ j i, positive j i = true)
    (x : FlightVelocity width) (M : ℕ) :
    MeasurableSet {ξ : MarkedEnvironment d |
      (report.clippedQueryStep (fun z => (ξ z).2))^[M] (some x) ≠ none} := by
  have hm : Measurable (fun ξ : MarkedEnvironment d => fun z => (ξ z).2) :=
    Measurable.of_eval fun z => measurable_snd.comp (measurable_pi_apply z)
  let phys := batchPhysical (width := width) (lower := lower) (positive := positive)
  let E := {ω | frozenProbeSurvives report.exteriorLinks phys ω M (x.1,x.2.opposite)}
  have hE : MeasurableSet E := frozenProbeSurvival_measurable _ _ _ _
  convert hm hE using 1
  ext ξ
  exact (report.frozenProbeSurvives_iff_query hchart _ x M).symm

theorem batchStep_expected_le {ε : ℝ} (hε : 0 ≤ ε)
    (hd : 3 ≤ d) (hκ : 0 < κ) (scale : Admissible d k κ ε p)
    (η : MarkedEnvironment d) (hblank : ∀ z, (η z).1 = false → (η z).2 = Matching.straight d)
    (s : Finset (FlightVelocity width)) (hcount : s.card ≤ trials p (Fintype.card I))
    (hlive : ∀ x ∈ s, (report.clippedQueryStep (fun z => (η z).2))^[horizon p] (some x) ≠ none)
    (hbudget : (report.batchMarks η s (horizon p)).card < abortThreshold p (Fintype.card I) →
       2*(((report.batchMarks η s (horizon p)).card*(2*d)+2*s.card)*(box p/4+1)+s.card*horizon p) ≤
          rowCap p*Fintype.card I*(box p/4+1))
    (hpos : markedEnvironmentLaw d p
      {ξ | report.batchRecord ξ s (horizon p) = report.batchRecord η s (horizon p)} ≠ 0) :
    (∫⁻ ξ, report.batchStepPayoff geom ξ s ∂((markedEnvironmentLaw d p)[|
      {ξ | report.batchRecord ξ s (horizon p) = report.batchRecord η s (horizon p)}])) ≤
      ENNReal.ofReal (ε*Real.sqrt p) := by
  let M := horizon p
  let cell := {ξ | report.batchRecord ξ s M = report.batchRecord η s M}
  let ν := (markedEnvironmentLaw d p)[|cell]
  let A := report.batchAvailable η s M (rowCap p)
  let S (a : BatchAction I p) := {ξ : MarkedEnvironment d |
    (report.clippedQueryStep (fun z => (ξ z).2))^[M] (some (geom.start a.1 a.2)) ≠ none}
  let w := (A.card:ℝ≥0∞)⁻¹ * ((box p:ℝ≥0∞)^2)⁻¹
  have hmeasCell : MeasurableSet cell := report.batchRecord_fiber_measurable η s M
  haveI : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  haveI : IsProbabilityMeasure ν := cond_isProbabilityMeasure hpos
  have heq : ∀ᵐ ξ ∂ν, report.batchAvailable ξ s M (rowCap p) = A ∧
      report.batchMarks ξ s M = report.batchMarks η s M := by
    filter_upwards [ae_cond_mem (μ := markedEnvironmentLaw d p) hmeasCell] with ξ hξ
    have hf := report.batchRecord_fiber η s M
    change ξ ∈ {θ | report.batchRecord θ s M = report.batchRecord η s M} at hξ
    rw [hf] at hξ
    have hξ' : ∀ z ∈ report.batchKnown η s M, ξ z = η z :=
      fun z hz => congrFun (show _ = _ from hξ) ⟨z,hz⟩
    exact ⟨report.batchAvailable_congr_on_record hξ' _,report.batchMarks_congr_on_record hξ'⟩
  change (∫⁻ ξ, report.batchStepPayoff geom ξ s ∂ν) ≤ _
  unfold batchStepPayoff
  rw [lintegral_finsetSum' _ (fun a _ => (report.batchStepWeight_measurable geom s a).aemeasurable)]
  by_cases hab : (report.batchMarks η s M).card < abortThreshold p (Fintype.card I)
  · have hterm (a : BatchAction I p) :
        (∫⁻ ξ, report.batchStepWeight geom ξ s a ∂ν) =
          if a.1 ∈ A then w*ν (S a) else 0 := by
      by_cases ha : a.1 ∈ A
      · rw [ite_eq_left ha]
        have hs : MeasurableSet (S a) := report.batchQuerySurvival_measurable geom.chart (geom.start a.1 a.2) M
        calc
          _ = ∫⁻ ξ, (S a).indicator (fun _ => w) ξ ∂ν := lintegral_congr_ae (by
            filter_upwards [heq] with ξ h
            by_cases hv : ξ ∈ S a
            · rw [Set.indicator_of_mem hv]
              have hv' : (report.clippedQueryStep (fun z => (ξ z).2))^[horizon p]
                  (some (geom.start a.1 a.2)) ≠ none := hv
              simp [batchStepWeight,M,h.1,h.2,ha,hab,hv',w]
            · rw [Set.indicator_of_notMem hv]
              simp [batchStepWeight,M,h.1,h.2,ha,hab,S] at hv ⊢
              exact hv)
          _ = _ := by rw [lintegral_indicator hs,lintegral_const,Measure.restrict_apply_univ]
      · rw [ite_eq_right ha]
        rw [show (∫⁻ ξ, report.batchStepWeight geom ξ s a ∂ν) = ∫⁻ _, 0 ∂ν by
          apply lintegral_congr_ae
          filter_upwards [heq] with ξ h
          simp [batchStepWeight,M,h.1,ha]]
        simp
    simp_rw [hterm]
    have hWfinite : w ≠ ∞ := by
      unfold w
      apply ENNReal.mul_ne_top
      · by_cases hA : A.card = 0
        · have hhalf : Fintype.card I ≤ 2*A.card := report.batchAvailable_card η hblank s
              (by
                have hh := scale.aligned
                unfold alignedHorizon at hh
                have hz := scale.blockMass
                omega)
              (W := box p/4+1) (by omega) geom.widthLower
              (fun x hx h => by
                have hl := hlive x hx
                change _^[M] (some x) ≠ none at hl
                have hm : 0 < M := by
                  have hh := scale.aligned
                  unfold alignedHorizon at hh
                  have hz := scale.blockMass
                  omega
                rw [show M = M-1+1 by omega,Function.iterate_succ_apply',h] at hl
                exact hl rfl)
              (hbudget hab)
          have hh : 0 < Fintype.card I := Fintype.card_pos
          omega
        · exact ENNReal.inv_ne_top.mpr (by simpa using hA)
      · apply ENNReal.inv_ne_top.mpr
        have hB : 0 < box p := by have := scale.room.1; omega
        positivity
    have hfinite (a : BatchAction I p) : (if a.1 ∈ A then w*ν (S a) else 0) ≠ ∞ := by
      split
      · exact ENNReal.mul_ne_top hWfinite (measure_ne_top _ _)
      · simp
    have hf : (∑ a : BatchAction I p, if a.1 ∈ A then w*ν (S a) else 0) ≠ ∞ :=
      ENNReal.sum_ne_top.mpr (fun a _ => hfinite a)
    apply (ENNReal.toReal_le_toReal hf ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (mul_nonneg hε (Real.sqrt_nonneg _)),ENNReal.toReal_sum (fun a _ => hfinite a)]
    simp only [apply_ite ENNReal.toReal,ENNReal.toReal_mul,ENNReal.toReal_zero,
      w,ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_natCast]
    rw [Fintype.sum_prod_type]
    have hmain := report.batchConditionalOneProbe_small_p hd hκ scale geom η hblank s hcount
      hlive (hbudget hab) hpos
    let f (j : I) (u : Fin (box p) × Fin (box p)) :=
      (A.card : ℝ)⁻¹ * ((box p : ℝ) ^ 2)⁻¹ * (ν (S (j,u))).toReal
    change (∑ j : I, ∑ u : Fin (box p) × Fin (box p), if j ∈ A then f j u else 0) ≤ _
    have he :
        (∑ j : I, ∑ u : Fin (box p) × Fin (box p), if j ∈ A then f j u else 0) =
          ∑ j ∈ A, ∑ u, f j u := by
      rw [show A = Finset.univ.filter (fun j : I => j ∈ A) by ext j; simp,Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ A <;> simp [hj]
    rw [he]
    have hm :
        (∑ j ∈ A, ∑ u, f j u) = availablePlaneAverage A (fun j u => (ν (S (j,u))).toReal) := by
      unfold availablePlaneAverage
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      dsimp [f]
      ring
    rw [hm]
    exact hmain
  · have hnone (a : BatchAction I p) :
        (∫⁻ ξ, report.batchStepWeight geom ξ s a ∂ν) = 0 := by
      rw [show (0:ℝ≥0∞) = ∫⁻ _, 0 ∂ν by simp]
      apply lintegral_congr_ae
      filter_upwards [heq] with ξ h
      simp [batchStepWeight,M,h.2,hab]
    simp [hnone]

end LorentzMirror.Retention.ClippedUnionExterior
