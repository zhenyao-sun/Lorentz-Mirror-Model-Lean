import LorentzMirror.Escape.Retention.ClippedProbeForwardStage

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory ProbabilityTheory LorentzMirror.Escape.Coefficient ClippedProbeScale
open scoped Classical ProbabilityTheory ENNReal BigOperators

variable {I : Type*} [Fintype I] [Nonempty I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)
variable {p κ : ℝ} {k : ℕ} (geom : BatchGeometry report k p κ)

private noncomputable def batchForwardOnRecord (n : ℕ) (s : Finset (FlightVelocity width))
    (r : BatchRecord d) : ℝ≥0∞ :=
  if h : ∃ η, report.batchRecord η s (horizon p) = r then
    report.batchForward geom h.choose n s else 0

private theorem batchForwardOnRecord_eq (n : ℕ) (s : Finset (FlightVelocity width))
    (η : MarkedEnvironment d) :
    report.batchForwardOnRecord geom n s (report.batchRecord η s (horizon p)) =
      report.batchForward geom η n s := by
  unfold batchForwardOnRecord
  split
  · rename_i he
    apply report.batchForward_congr geom n s
    have hm : he.choose ∈ {ξ | report.batchRecord ξ s (horizon p) = report.batchRecord η s (horizon p)} :=
      he.choose_spec
    rw [report.batchRecord_fiber] at hm
    exact fun z hz => congrFun (show _ = _ from hm) ⟨z,hz⟩
  · rename_i hn
    exact (hn ⟨η,rfl⟩).elim

/-- The total non-abort survival mass after each complete stage of
the physical normalized experiment. -/
noncomputable def batchNonabortMass (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ η, ∑ s : Finset (FlightVelocity width), report.batchForward geom η n s
    ∂(markedEnvironmentLaw d p)

theorem batchNonabortMass_le {ε : ℝ} (hε : 0 ≤ ε)
    (hd : 3 ≤ d) (hκ : 0 < κ) (scale : Admissible d k κ ε p)
    (budget : ∀ runs marks spent : ℕ, runs ≤ trials p (Fintype.card I) →
      marks < abortThreshold p (Fintype.card I) → spent ≤ trials p (Fintype.card I)*horizon p →
       2*((marks*(2*d)+2*runs)*(box p/4+1)+spent) ≤ rowCap p*Fintype.card I*(box p/4+1))
    (n : ℕ) (hn : n ≤ trials p (Fintype.card I)) :
    report.batchNonabortMass geom n ≤ (ENNReal.ofReal (ε*Real.sqrt p))^n := by
  let μ := markedEnvironmentLaw d p
  haveI : IsProbabilityMeasure μ := by unfold μ markedEnvironmentLaw; infer_instance
  let cap := ENNReal.ofReal (ε*Real.sqrt p)
  have stage (r : ℕ) (hr : r ≤ trials p (Fintype.card I)) (s : Finset (FlightVelocity width)) :
      (∫⁻ η, report.batchForward geom η r s * report.batchStepPayoff geom η s ∂μ) ≤
        (∫⁻ η, report.batchForward geom η r s ∂μ)*cap := by
    simp_rw [← report.batchForwardOnRecord_eq geom r s]
    refine report.batchRecord_weighted_stage_le p s (horizon p)
      (report.batchForwardOnRecord geom r s) (fun η => report.batchStepPayoff geom η s)
      (report.batchStepPayoff_measurable geom s) cap ?_
    intro ξ hweight
    let cell := {η | report.batchRecord η s (horizon p) = report.batchRecord ξ s (horizon p)}
    dsimp only
    intro hz
    have hcell : MeasurableSet cell := report.batchRecord_fiber_measurable ξ s (horizon p)
    have hgood := (cond_absolutelyContinuous (μ := μ) (s := cell)).ae_le (markedEnvironment_blank_ae d p)
    haveI : IsProbabilityMeasure (μ[|cell]) := cond_isProbabilityMeasure hz
    obtain ⟨η,hη,hblank⟩ := ((ae_cond_mem (μ := μ) hcell).and hgood).exists
    have hsame : report.batchRecord η s (horizon p) = report.batchRecord ξ s (horizon p) := hη
    have hforward : report.batchForward geom η r s ≠ 0 := by
      rw [← report.batchForwardOnRecord_eq geom r s η,hsame]
      exact hweight
    obtain ⟨hcard,hlive⟩ := report.batchForward_support geom η r s hforward
    have hcount := hcard.trans hr
    have hb (hab) := budget s.card (report.batchMarks η s (horizon p)).card
      (s.card*horizon p) hcount hab (Nat.mul_le_mul_right _ hcount)
    have hspos :
        μ {θ | report.batchRecord θ s (horizon p) = report.batchRecord η s (horizon p)} ≠ 0 := by
      rw [hsame]
      exact hz
    simpa only [hsame] using report.batchStep_expected_le geom hε hd hκ scale η hblank s hcount
      hlive hb hspos
  induction n with
  | zero =>
      simp [batchNonabortMass,batchForward,Finset.sum_ite_eq']
  | succ n ih =>
      calc
        _ = ∑ s : Finset (FlightVelocity width),
            ∫⁻ η, report.batchForward geom η n s * report.batchStepPayoff geom η s ∂μ := by
          unfold batchNonabortMass
          simp_rw [report.batchForward_sum_succ geom]
          change (∫⁻ η, ∑ s : Finset (FlightVelocity width),
            report.batchForward geom η n s * report.batchStepPayoff geom η s ∂μ) = _
          exact lintegral_finsetSum _ (fun s _ => (report.batchForward_measurable geom n s).mul
            (report.batchStepPayoff_measurable geom s))
        _ ≤ ∑ s : Finset (FlightVelocity width), (∫⁻ η, report.batchForward geom η n s ∂μ)*cap :=
          Finset.sum_le_sum fun s _ => stage n (by omega) s
        _ = report.batchNonabortMass geom n * cap := by
          unfold batchNonabortMass
          rw [lintegral_finsetSum,Finset.sum_mul]
          exact fun s _ => report.batchForward_measurable geom n s
        _ ≤ _ := by
          rw [pow_succ]
          gcongr
          exact ih (by omega)

end LorentzMirror.Retention.ClippedUnionExterior
