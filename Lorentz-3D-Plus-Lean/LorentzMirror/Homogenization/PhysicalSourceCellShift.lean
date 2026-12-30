import LorentzMirror.Homogenization.PhysicalPortAmplitudeBridge

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

variable {B b d : ℕ} [NeZero B] [NeZero b]

private noncomputable def observedSourceFourier (L M K h : ℝ) (k : Space d) (ε : ℝ)
    (a : State d) (z : RootedSignedSample b d) : ℂ :=
  reportedWalkMean a (midpointFourierPayoff k ε) (positiveObservedReport (B := B) L M K h z)

private theorem measurable_observedSourceFourier (L M K h : ℝ) (k : Space d) (ε : ℝ)
    (a : State d) : Measurable (observedSourceFourier (B := B) (b := b) L M K h k ε a) :=
  (measurable_reportedWalkMean a _).comp (measurable_positiveObservedReport L M K h)

private theorem observedSourceFourier_pullback (L M K h : ℝ) (rank : State d → ℕ)
    (k : Space d) (ε : ℝ) (a : State d) (z : RootedSignedSample b d) :
    observedSourceFourier (B := B) L M K h k ε a (observePositiveSigns rank z) =
      rootedSourceFourierValue (B := B) L M K h rank k ε a z := by
  unfold observedSourceFourier
  rw [positiveObservedReport_pullback]
  change chartWalkMean (reportedWalkChart (rootedGraphReport (B := B) L M K h rank z))
    (reportedSourceHead (rootedGraphReport (B := B) L M K h rank z) a) _ = _
  rw [reportedWalkChart_eq_rootedInfiniteChart L M K h rank z a.2,
    reportedSourceHead_eq_rootedSourceHead]
  rfl

private theorem ae_observedSourceHead_translate (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (hb : 1 < b) (rank : State d → ℕ) (hr : Function.Injective rank)
    (q : Site d) (t : State d) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      shiftDart (cellOffset B q)
        (reportedSourceHead (positiveObservedReport (B := B) L M K h
          (shiftPositiveObserved (B := B) q z)) t) =
      reportedSourceHead (positiveObservedReport (B := B) L M K h z) (shiftState (cellOffset B q) t) := by
  let ν := (gridDigitLaw b d).prod (markedCutSampleLaw d p rate)
  let μ := positiveObservedLaw b d p rate rank
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hp : MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d) μ ν := by
    refine ⟨measurable_fst,?_⟩
    change Measure.map Prod.fst ((rootedSignedLaw b d p rate).map (observePositiveSigns rank)) = ν
    rw [Measure.map_map measurable_fst (measurable_observePositiveSigns rank)]
    exact (measurePreserving_fst (μ := ν) (ν := commonSignLaw d)).map_eq
  let T := shiftPositiveObserved (B := B) (b := b) q
  have hT : MeasurePreserving T μ μ := shiftPositiveObserved_preserves p rate hpos hb q rank hr
  have hc := hp.quasiMeasurePreserving.ae (ae_positiveSampleCore_eq (B := B) L M K h p rate hb hpos)
  have hS := hp.quasiMeasurePreserving.ae (ae_positiveSampleCore_translate (B := B) L M K h p rate hb)
  filter_upwards [hc,hT.quasiMeasurePreserving.ae hc,hS] with z hz ht hs
  let x := cellOffset B q
  let C := positiveSampleCore (B := B) L M K h z.1
  have hcore : positiveSampleCore (B := B) L M K h (T z).1 = (x + ·) ⁻¹' C := Set.ext (hs q)
  have hhead (v : RootedSignedSample b d) (a : State d)
      (hv : positiveSampleCore (B := B) L M K h v.1 = rootedInfiniteCore (B := B) L M K h v) :
      reportedSourceHead (positiveObservedReport (B := B) L M K h v) a =
        ((namedReturn (sampleMatching v.1) (sampleCut v.1)
          (positiveSampleCore (B := B) L M K h v.1) (.inr a)).map Prod.snd).getD (.inr a) := by
    unfold reportedSourceHead
    have he := namedReturn_eq_report (B := B) L M K h (fun _ => 0) v a.2 (.inr a)
    change namedReturn (reportedMatching (positiveObservedReport (B := B) L M K h v))
      (reportedCuts (positiveObservedReport (B := B) L M K h v))
      (reportedCore (positiveObservedReport (B := B) L M K h v)) (.inr a) = _ at he
    rw [he,hv]
  rw [hhead (T z) t ht, hhead z _ hz,hcore]
  change shiftDart x (((namedReturn (translate x (sampleMatching z.1))
    (sampleCut z.1 ∘ shiftBond x) ((x + ·) ⁻¹' C) (.inr t)).map Prod.snd).getD (.inr t)) =
      ((namedReturn (sampleMatching z.1) (sampleCut z.1) C (shiftDart x (.inr t))).map Prod.snd).getD
        (shiftDart x (.inr t))
  rw [namedReturn_cellTranslate]
  cases namedReturn (translate x (sampleMatching z.1)) (sampleCut z.1 ∘ shiftBond x)
    ((x + ·) ⁻¹' C) (.inr t) <;> rfl

/-- Physical covariance of the actual source head and wave, including
a direct terminal hit. -/
theorem ae_observedSourceFourier_translate (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (hb : 1 < b) (rank : State d → ℕ) (hr : Function.Injective rank)
    (q : Site d) (k : Space d) (ε : ℝ) (t : State d) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      observedSourceFourier (B := B) L M K h k ε (shiftState (cellOffset B q) t) z =
      positiveAnchorShiftPhase B k ε q *
        observedSourceFourier (B := B) L M K h k ε t (shiftPositiveObserved (B := B) q z) := by
  let T := shiftPositiveObserved (B := B) (b := b) q
  have hT := shiftPositiveObserved_preserves (B := B) p rate hpos hb q rank hr
  have hchart := ae_positiveObservedReport_chart (B := B) L M K h p rate hpos rank hb t.2
  filter_upwards [hchart,hT.quasiMeasurePreserving.ae hchart,
    ae_observedSourceHead_translate (B := B) L M K h p rate hpos hb rank hr q t,
    ae_positiveObservedChart_shift (B := B) L M K h p rate hb rank] with z hz htz hh hc
  let x := cellOffset B q
  let f := midpointFourierPayoff k ε
  let start := reportedSourceHead (positiveObservedReport (B := B) L M K h (T z)) t
  have hw := chartWalkMean_shift
    (positiveObservedChart (B := B) L M K h z) (positiveObservedChart (B := B) L M K h (T z))
      x (hc q).1 (hc q).2 f (fun t => (norm_midpointFourierPayoff k ε t).le) start
  have hphase : f ∘ shiftState x = fun v => positiveAnchorShiftPhase B k ε q * f v :=
    funext (midpointFourierPayoff_shift k ε x)
  rw [hphase,chartWalkMean_phase,hh] at hw
  unfold observedSourceFourier reportedWalkMean
  rw [hz,htz]
  exact hw.symm

private theorem measurePreserving_cond_of_preimage_ae {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : α → β} (hf : MeasurePreserving f μ ν) {S : Set β} (hS : MeasurableSet S)
    {T : Set α} (hT : T =ᵐ[μ] f ⁻¹' S) :
    MeasurePreserving f (ProbabilityTheory.cond μ T) (ProbabilityTheory.cond ν S) := by
  refine ⟨hf.measurable,?_⟩
  unfold ProbabilityTheory.cond
  rw [Measure.restrict_congr_set hT,measure_congr hT,← hf.measure_preimage hS.nullMeasurableSet]
  ext U hU
  rw [Measure.map_apply hf.measurable hU,Measure.smul_apply,Measure.smul_apply,
    Measure.restrict_apply (hf.measurable hU),Measure.restrict_apply hU,
    ← Set.preimage_inter, hf.measure_preimage (hU.inter hS).nullMeasurableSet]

/-- Exact transport of the phase-centered physical source error
between cell translates of the escaping root. -/
theorem escapingSignedPalm_sourceError_cellShift (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (hb : 1 < b) (rank : State d → ℕ) (hr : Function.Injective rank)
    (q : Site d) (a t : State d) (k : Space d) (ε : ℝ) (c : ℂ) :
    let x := cellOffset B q
    (∫ z, ‖rootedSourceFourierValue (B := B) L M K h rank k ε (shiftState x t) z -
      positiveAnchorShiftPhase B k ε q * c‖
      ∂escapingSignedPalm (b := b) p rate (shiftState x a) rank) =
    ∫ z, ‖rootedSourceFourierValue (B := B) L M K h rank k ε t z-c‖
      ∂escapingSignedPalm (b := b) p rate a rank := by
  let x := cellOffset B q
  let μ := rootedSignedLaw b d p rate
  let ν := positiveObservedLaw b d p rate rank
  let O := observePositiveSigns (b := b) rank
  let T := shiftPositiveObserved (B := B) (b := b) q
  let S (y : State d) := positiveObservedEscapingPair (b := b) y
  let E (y : State d) := rootedDoubleSourceProjection (b := b) ⁻¹' escapingDoubleSource y rank
  let A := observedSourceFourier (B := B) (b := b) L M K h k ε
  let P := positiveAnchorShiftPhase B k ε q
  have hO : MeasurePreserving O μ ν := ⟨measurable_observePositiveSigns rank,rfl⟩
  have hT : MeasurePreserving T ν ν := shiftPositiveObserved_preserves p rate hpos hb q rank hr
  have hOC (y : State d) : MeasurePreserving O (ProbabilityTheory.cond μ (E y))
      (ProbabilityTheory.cond ν (S y)) :=
    measurePreserving_cond_of_preimage_ae hO (measurableSet_positiveObservedEscapingPair y)
      (ae_positiveObservedEscapingPair_eq (B := B) (b := b) p rate hpos hb rank hr y).symm
  have hTC : MeasurePreserving T (ProbabilityTheory.cond ν (S (shiftState x a)))
      (ProbabilityTheory.cond ν (S a)) :=
    measurePreserving_cond_of_preimage_ae hT (measurableSet_positiveObservedEscapingPair a)
      (Eventually.of_forall fun z => propext (positiveObservedEscapingPair_shift (B := B) q a z).symm)
  have hm (y : State d) (z : ℂ) : Measurable (fun v => ‖A y v-z‖) :=
    ((measurable_observedSourceFourier (B := B) L M K h k ε y).sub measurable_const).norm
  intro x'
  calc
    _ = ∫ z, ‖A (shiftState x t) z-P*c‖ ∂ProbabilityTheory.cond ν (S (shiftState x a)) := by
      rw [← (hOC (shiftState x a)).map_eq,integral_map (hOC (shiftState x a)).measurable.aemeasurable
        (hm (shiftState x t) (P*c)).aestronglyMeasurable]
      simp_rw [A, O, observedSourceFourier_pullback]
      rfl
    _ = ∫ z, ‖A t (T z)-c‖ ∂ProbabilityTheory.cond ν (S (shiftState x a)) := by
      apply integral_congr_ae
      have hh := ae_observedSourceFourier_translate (B := B) L M K h p rate hpos hb rank hr q k ε t
      have ha := ae_restrict_of_ae (s := S (shiftState x a)) hh
      rw [ProbabilityTheory.cond]
      filter_upwards [Measure.ae_smul_measure ha _] with z hz
      change ‖A (shiftState x t) z-P*c‖ = _
      change A (shiftState x t) z = P*A t (T z) at hz
      rw [hz,← mul_sub,norm_mul,norm_positiveAnchorShiftPhase,one_mul]
    _ = ∫ z, ‖A t z-c‖ ∂ProbabilityTheory.cond ν (S a) := by
      rw [← hTC.map_eq,integral_map hTC.measurable.aemeasurable (hm t c).aestronglyMeasurable]
    _ = _ := by
      rw [← (hOC a).map_eq,integral_map (hOC a).measurable.aemeasurable (hm t c).aestronglyMeasurable]
      simp_rw [A,O,observedSourceFourier_pullback]
      rfl

include B in
/-- Reversing the root preserves the exact escaping two-source Palm
gate, while both outward starting heads remain explicitly named. -/
theorem escapingSignedPalm_reverseState (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (hb : 1 < b) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) :
    escapingSignedPalm (b := b) p rate (reverseState a) rank = escapingSignedPalm p rate a rank := by
  have he (q : State d) := ae_positiveObservedEscapingPair_eq (B := B) (b := b) p rate hpos hb rank hr q
  have hS : positiveObservedEscapingPair (b := b) (reverseState a) = positiveObservedEscapingPair a := by
    ext z
    simp only [positiveObservedEscapingPair,mem_ofPred_eq,physicalBond_reverseState,reverseState_reverseState,
      nonreturning_reverse_iff]
    tauto
  have h : (rootedDoubleSourceProjection (b := b) ⁻¹' escapingDoubleSource (reverseState a) rank) =ᵐ[
    rootedSignedLaw b d p rate] (rootedDoubleSourceProjection ⁻¹' escapingDoubleSource a rank) := by
    filter_upwards [he (reverseState a),he a] with z hz hz'
    rw [← hz,← hz',hS]
  unfold escapingSignedPalm ProbabilityTheory.cond
  rw [measure_congr h,Measure.restrict_congr_set h]

set_option maxHeartbeats 400000 in
/-- Whole-cell recentering preserves the limiting source amplitude for
the actual escaping law and deterministic frequencies. -/
theorem rootedSourceAmplitude_tendsto_of_cellShift (L M K h p : ℝ) (hb : 1 < b)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (rate : ℕ → I) (hRate : ∀ m, 0 < (rate m : ℝ))
    (q : Site d) (a t : State d) (k : Space d) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (c : ℂ)
    (hshift : Tendsto (fun m => ∫ z,
      ‖rootedSourceFourierValue (B := B) L M K h rank k (ε m) (shiftState (cellOffset B q) t) z-c‖
      ∂escapingSignedPalm (b := b) p (rate m) (shiftState (cellOffset B q) a) rank) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ z, ‖rootedSourceFourierValue (B := B) L M K h rank k (ε m) t z-c‖
      ∂escapingSignedPalm (b := b) p (rate m) a rank) atTop (𝓝 0) := by
  let x := cellOffset B q
  let ν m := escapingSignedPalm (b := b) p (rate m) (shiftState x a) rank
  let W m := rootedSourceFourierValue (B := B) (b := b) L M K h rank k (ε m) (shiftState x t)
  let φ (e : ℝ) := positiveAnchorShiftPhase B k e q
  let E m := ‖c - φ (ε m)*c‖
  have hφ : Continuous φ := by
    unfold φ positiveAnchorShiftPhase
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_id.mul_const _)).mul_const _)
  have h0 : Tendsto E atTop (𝓝 0) := by
    have hcont : Continuous (fun e : ℝ => ‖c - φ e * c‖) :=
      (continuous_const.sub (hφ.mul continuous_const)).norm
    have hlim := hcont.tendsto 0
    have hh := hlim.comp hε
    simpa only [E,Function.comp_def,id_eq,φ,positiveAnchorShiftPhase,zero_mul,Complex.ofReal_zero,
      Complex.exp_zero,one_mul,sub_self,norm_zero] using hh
  have hsum : Tendsto (fun m => (∫ z, ‖W m z-c‖ ∂ν m) + E m) atTop (𝓝 0) := by
    simpa only [zero_add] using hshift.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  apply Eventually.of_forall
  intro m
  rw [← escapingSignedPalm_sourceError_cellShift (B := B) L M K h p (rate m) (hRate m)
    hb rank hr q a t k (ε m) c]
  let : IsFiniteMeasure (ν m) := inferInstanceAs (IsFiniteMeasure
    (ProbabilityTheory.cond (rootedSignedLaw b d p (rate m)) _))
  have hW : Measurable (W m) := measurable_rootedSourceFourierValue (B := B) L M K h rank k (ε m) _
  have hi : Integrable (fun z => ‖W m z-c‖) (ν m) :=
    Integrable.of_bound (hW.sub measurable_const).norm.aestronglyMeasurable (1+‖c‖)
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add
          (norm_rootedSourceFourierValue_le (B := B) L M K h rank k (ε m) (shiftState x t) z) le_rfl))
  have hm : (ν m).real univ ≤ 1 := by
    unfold Measure.real ν escapingSignedPalm ProbabilityTheory.cond
    rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact (ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
      (ENNReal.inv_mul_le_one _)).trans_eq ENNReal.toReal_one
  change (∫ z, ‖W m z-φ (ε m)*c‖ ∂ν m) ≤ _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hi.add (integrable_const (E m))) (Eventually.of_forall fun z => ?_)).trans ?_
  · change ‖W m z-φ (ε m)*c‖ ≤ ‖W m z-c‖ + E m
    rw [show W m z-φ (ε m)*c = (W m z-c)+(c-φ (ε m)*c) by ring]
    exact norm_add_le _ _
  · change (∫ z, ‖W m z-c‖ + E m ∂ν m) ≤ _
    rw [integral_add hi (integrable_const (E m)),integral_const,smul_eq_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg (c-φ (ε m)*c)) hm)

end LorentzMirror.Homogenization
