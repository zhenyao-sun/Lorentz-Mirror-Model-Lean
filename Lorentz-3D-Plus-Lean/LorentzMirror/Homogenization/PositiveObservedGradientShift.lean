import LorentzMirror.Homogenization.PositiveObservedGradient
import LorentzMirror.Homogenization.SpatialSlotEnergyTransport

open Filter MeasureTheory
open scoped Classical BigOperators Topology unitInterval InnerProductSpace

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- Decoding the realized report gives the same walk chart, including
its named first-return heads, as reading the physical environment. -/
theorem ae_positiveObservedReport_chart (L M K slope : ℝ) (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (hb : 1 < b) (port : Port d) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      reportedWalkChart (positiveObservedReport (B := B) L M K slope z) =
        positiveObservedChart (B := B) L M K slope z := by
  let ν := (gridDigitLaw b d).prod (markedCutSampleLaw d p rate)
  let μ := positiveObservedLaw b d p rate rank
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hp : MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d) μ ν := by
    refine ⟨measurable_fst,?_⟩
    change Measure.map Prod.fst ((rootedSignedLaw b d p rate).map (observePositiveSigns rank)) = ν
    rw [Measure.map_map measurable_fst (measurable_observePositiveSigns rank)]
    exact (measurePreserving_fst (μ := ν) (ν := commonSignLaw d)).map_eq
  filter_upwards [hp.quasiMeasurePreserving.ae (ae_positiveSampleCore_eq (B := B)
    L M K slope p rate hb hpos)] with z hz
  have hc : reportedCore (positiveObservedReport (B := B) L M K slope z) =
      rootedInfiniteCore (B := B) L M K slope z :=
    reportedCore_eq_rootedInfiniteCore (B := B) L M K slope (fun _ => 0) z port
  unfold reportedWalkChart positiveObservedChart infinitePhysicalPortWalkChart
  congr
  · funext x
    ext q
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hc,hz,positiveObservedReport,
      rootedGraphAt,decide_eq_true_eq] <;> rfl
  · funext a
    have he := namedReturn_eq_report (B := B) L M K slope (fun _ => 0) z port (.inl a)
    change namedReturn (reportedMatching (positiveObservedReport (B := B) L M K slope z))
      (reportedCuts (positiveObservedReport (B := B) L M K slope z))
      (reportedCore (positiveObservedReport (B := B) L M K slope z)) (.inl a) =
        _ at he
    rw [he,hz]
    rfl

/-- The actual core-gradient slot is covariant under whole-cell shift.
The translated payoff is evaluated at the translated physical head
before taking the walk mean. -/
theorem ae_positiveObservedCoreGradient_shift (L M K slope : ℝ) (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (q : Site d) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (a : State d) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      positiveObservedGradient (B := B) L M K slope (f ∘ shiftState (cellOffset B q))
        (.inl a) (shiftPositiveObserved (B := B) q z) =
      positiveObservedGradient (B := B) L M K slope f (.inl (shiftState (cellOffset B q) a)) z := by
  have hreport := ae_positiveObservedReport_chart (B := B) L M K slope p rate hpos rank hb a.2
  have hpres := shiftPositiveObserved_preserves (B := B) p rate hpos hb q rank hr
  filter_upwards [hreport,hpres.quasiMeasurePreserving.ae hreport,
    ae_positiveObservedChart_shift (B := B) L M K slope p rate hb rank] with z hz hzs hc
  let x := cellOffset B q
  let A := positiveObservedChart (B := B) L M K slope z
  let C := positiveObservedChart (B := B) L M K slope (shiftPositiveObserved (B := B) q z)
  have hout : ∀ y, C.outgoing y = A.outgoing (x+y) := (hc q).1
  have hend : ∀ t, shiftDart x (C.jumpEnd t) = A.jumpEnd (shiftState x t) := (hc q).2
  have hw (t : PhysicalDart d) :
      chartGroundedWalkMean C (f ∘ shiftState x) t =
        chartGroundedWalkMean A f (shiftDart x t) := by
    cases t with
    | inr _ => rfl
    | inl t => exact chartWalkMean_shift A C x hout hend f hf (.inl t)
  simp only [positiveObservedGradient,hz,hzs]
  change (if a.2 ∈ C.outgoing a.1 then
      chartGroundedWalkMean C (f ∘ shiftState x) (C.jumpEnd a) -
        chartGroundedWalkMean C (f ∘ shiftState x) (.inl a) else 0) =
    (if a.2 ∈ A.outgoing (x+a.1) then
      chartGroundedWalkMean A f (A.jumpEnd (shiftState x a)) -
        chartGroundedWalkMean A f (.inl (shiftState x a)) else 0)
  simp only [hout,hw,hend]
  rfl

private theorem chartGroundedWalkMean_const_mul (A : PortWalkChart d)
    (f : State d → ℂ) (c : ℂ) (a : PhysicalDart d) :
    chartGroundedWalkMean A (fun t => c * f t) a = c * chartGroundedWalkMean A f a := by
  cases a with
  | inr a => simp [chartGroundedWalkMean]
  | inl a =>
    simp only [chartGroundedWalkMean,chartWalkMean,← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun coins => ?_
    by_cases h : ∃ n t, A.headAt (.inl a) coins n = .inr t
    · simp only [chartExitPayoff,dif_pos h,chartExitPrefix]
      cases A.headAt (.inl a) coins (Nat.find h) <;> simp only [Sum.elim_inl,Sum.elim_inr,mul_zero]
    · simp only [chartExitPayoff,dif_neg h,mul_zero]

private theorem positiveObservedCoreGradient_const_mul (L M K slope : ℝ)
    (f : State d → ℂ) (c : ℂ) (a : State d) (z : RootedSignedSample b d) :
    positiveObservedGradient (B := B) L M K slope (fun t => c * f t) (.inl a) z =
      c * positiveObservedGradient (B := B) L M K slope f (.inl a) z := by
  simp only [positiveObservedGradient]
  split <;> simp_all [chartGroundedWalkMean_const_mul,mul_sub]

/-- Shifting the actual positive-cut spatial Fourier slot shifts the
observed environment and multiplies by the physical midpoint phase. -/
theorem ae_positiveObservedScaledFourierSlot_shift (L M K slope : ℝ) (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (q : Site d) (k : Space d) (ε : ℝ) (a : State d) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      positiveObservedGradient (B := B) L M K slope (midpointFourierPayoff k ε)
        (.inl (shiftState (cellOffset B q) a)) z / (ε : ℂ) =
      Complex.exp ((ε * ⟪k, realSite (cellOffset B q)⟫_ℝ : ℝ) * Complex.I) *
        (positiveObservedGradient (B := B) L M K slope (midpointFourierPayoff k ε)
          (.inl a) (shiftPositiveObserved (B := B) q z) / (ε : ℂ)) := by
  let c := Complex.exp ((ε * ⟪k, realSite (cellOffset B q)⟫_ℝ : ℝ) * Complex.I)
  filter_upwards [ae_positiveObservedCoreGradient_shift (B := B) L M K slope p rate hpos rank hr hb q
    (midpointFourierPayoff k ε) (fun t => (norm_midpointFourierPayoff k ε t).le) a] with z hz
  have hf : midpointFourierPayoff k ε ∘ shiftState (cellOffset B q) =
      fun t => c * midpointFourierPayoff k ε t :=
    funext (midpointFourierPayoff_shift k ε (cellOffset B q))
  rw [← hz,hf,positiveObservedCoreGradient_const_mul,mul_div_assoc]

end LorentzMirror.Homogenization
