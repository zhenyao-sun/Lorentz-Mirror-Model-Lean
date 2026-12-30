import LorentzMirror.Homogenization.PositiveCoreVanishingCut
import LorentzMirror.Homogenization.ObservedSpatialWindows

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- The common thresholds retain the original frozen geometry and
use the actual positive-law observed signs at each cutoff. -/
theorem ae_threshold_observedHead_eventually_eq_zero
    (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (port : Port d) :
    let μ := (((gridDigitLaw b d).prod ((markedEnvironmentLaw d p).prod
      (latticeThresholdLaw d))).prod (commonSignLaw d))
    ∀ᵐ z ∂μ, ∀ a : State d, Nonreturning (fun x => (z.1.2.1 x).2) a →
      ∀ᶠ n in atTop, some ((reportedWalkChart (positiveObservedReport (B := B) L M K slope
        (observePositiveSigns rank (rootedThresholdApply (rates n) z)))).jumpEnd a) =
        observedZeroEndpoint (B := B) L M K slope a ((z.1.1,z.1.2.1),z.2) := by
  intro μ
  let γ := (gridDigitLaw b d).prod ((markedEnvironmentLaw d p).prod (latticeThresholdLaw d))
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (latticeThresholdLaw d) := by unfold latticeThresholdLaw; infer_instance
  let drop (z : RootedThresholdSample b d) : RootedZeroCutSample b d := (z.1,z.2.1)
  have hdrop : MeasurePreserving drop γ ((gridDigitLaw b d).prod (markedEnvironmentLaw d p)) :=
    (MeasurePreserving.id (gridDigitLaw b d)).prod measurePreserving_fst
  have hbox := ((Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b d)
      (ν := (markedEnvironmentLaw d p).prod (latticeThresholdLaw d))).comp
      (Measure.quasiMeasurePreserving_fst (μ := γ) (ν := commonSignLaw d))).ae
    (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))
  have hcuts := ((Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).comp
      (Measure.quasiMeasurePreserving_fst (μ := γ) (ν := commonSignLaw d))).ae
    (ae_thresholdCuts_eventually_false d rates hlim)
  have hfirst := (hdrop.quasiMeasurePreserving.comp (Measure.quasiMeasurePreserving_fst
    (μ := γ) (ν := commonSignLaw d))).ae
    (ae_zeroCore_firstHit_of_miss_null (B := B) L M K slope p hmiss)
  have hreport (n : ℕ) := ((observePositiveSigns_preserves (b := b) p (rates n) rank).comp
    (rootedThresholdApply_preserves (b := b) (d := d) p (rates n))).quasiMeasurePreserving.ae
    (ae_positiveObservedReport_chart (B := B) L M K slope p (rates n) (hpos n) rank hb port)
  filter_upwards [hbox,hcuts,hfirst,ae_all_iff.mpr hreport] with z hz hc hf hread
  intro a ha
  let ω : Environment d := fun x => (z.1.2.1 x).2
  let mark : Site d → Bool := fun x => (z.1.2.1 x).1
  let digits := fun j k => z.1.1 (j,k)
  let cuts n := thresholdCuts (rates n) z.1.2.2
  let K₀ := zeroCutMarkedGridCore (B := B) L M K slope mark ω digits
  obtain ⟨m,hm,havoid⟩ := hf a ha
  have hK : zeroSampleCore (B := B) L M K slope (drop z.1) = K₀ :=
    zeroSampleCore_eq_of_exhaustion (B := B) L M K slope (drop z.1) hz
  have h₀ : zeroCurrentEndpoint ω K₀ a = some (.inl (reverseState (stateAt ω a m))) := by
    unfold zeroCurrentEndpoint
    rw [namedReturn_of_frozen_firstHit ω (fun _ => false) K₀ a m (fun _ _ => rfl) havoid hm]
    rfl
  have hstable := positiveCore_namedReturn_eventually_eq (B := B)
    L M K slope mark ω digits cuts hz hc a m havoid hm
  filter_upwards [hstable] with n hn
  have hread' := hread n
  dsimp only [Function.comp_apply] at hread'
  rw [hread']
  change some (((namedReturn ω (cuts n) {x | ∀ᶠ j in atTop, x ∈ finiteMarkedGridCore (B := B)
    L M K slope mark ω digits (cuts n) j} (.inl a)).map Prod.snd).getD (.inl a)) =
    zeroCurrentEndpoint ω (zeroSampleCore (B := B) L M K slope (drop z.1)) a
  rw [hK,h₀,hn]
  rfl


local instance physicalCycleHeadDartSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance physicalCycleHeadDartSingleton : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩
local instance physicalCycleHeadOptionSpace : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance physicalCycleHeadOptionSingleton : MeasurableSingletonClass (Option (PhysicalDart d)) := ⟨fun _ => trivial⟩

/-- The named head differs from the uncut head on a set of vanishing
original probability, among physically active slots. Only frozen
geometry is used by the uncut side of this event. -/
def observedCycleHeadMismatch (L M K slope : ℝ) (a : State d) :
    Set (RootedSignedSample b d) :=
  {z | Nonreturning (fun x => ((forgetRootedCuts z).2 x).2) a ∧
    some ((reportedWalkChart (positiveObservedReport (B := B) L M K slope z)).jumpEnd a) ≠
      observedZeroEndpoint (B := B) L M K slope a (forgetRootedCuts z,z.2)}

theorem measurableSet_observedCycleHeadMismatch (L M K slope : ℝ) (a : State d) :
    MeasurableSet (observedCycleHeadMismatch (B := B) (b := b) L M K slope a) := by
  have hm : Measurable (fun z : RootedSignedSample b d => fun x => ((forgetRootedCuts z).2 x).2) :=
    measurable_pi_iff.mpr fun x => measurable_snd.comp
      ((measurable_pi_apply x).comp (measurable_snd.comp measurable_forgetRootedCuts))
  have hh : Measurable (fun z : RootedSignedSample b d =>
      some ((reportedWalkChart (positiveObservedReport (B := B) L M K slope z)).jumpEnd a)) :=
    (measurable_of_countable some).comp ((measurable_reportedChartJumpEnd a).comp
      (measurable_positiveObservedReport (B := B) L M K slope))
  have hz := (measurable_observedZeroEndpoint (B := B) (b := b) L M K slope a).comp
    (measurable_forgetRootedCuts.prodMk measurable_snd)
  exact (hm (measurableSet_nonreturning a)).inter (measurableSet_eq_fun hh hz).compl

set_option maxHeartbeats 800000 in
theorem observedCycleHeadMismatch_real_tendsto_zero
    (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (a : State d) (port : Port d) :
    Tendsto (fun n => (positiveObservedLaw b d p (rates n) rank).real
      (observedCycleHeadMismatch (B := B) L M K slope a)) atTop (𝓝 0) := by
  let μ := (((gridDigitLaw b d).prod ((markedEnvironmentLaw d p).prod
      (latticeThresholdLaw d))).prod (commonSignLaw d))
  let E := observedCycleHeadMismatch (B := B) (b := b) L M K slope a
  let f := E.indicator (fun _ : RootedSignedSample b d => (1 : ℝ))
  have hE := measurableSet_observedCycleHeadMismatch (B := B) (b := b) L M K slope a
  have hmeas : Measurable f := measurable_const.indicator hE
  let T n := observePositiveSigns rank ∘ rootedThresholdApply (b := b) (d := d) (rates n)
  have hT (n : ℕ) : MeasurePreserving (T n) μ (positiveObservedLaw b d p (rates n) rank) :=
    (observePositiveSigns_preserves (b := b) p (rates n) rank).comp
      (rootedThresholdApply_preserves (b := b) (d := d) p (rates n))
  have hread (n : ℕ) : (positiveObservedLaw b d p (rates n) rank).real E =
      ∫ z, f (T n z) ∂μ := by
    calc
      _ = ∫ z, f z ∂positiveObservedLaw b d p (rates n) rank :=
        (integral_indicator_one hE).symm
      _ = _ := by
        rw [← (hT n).map_eq]
        exact integral_map (hT n).measurable.aemeasurable hmeas.aestronglyMeasurable
  change Tendsto (fun n => (positiveObservedLaw b d p (rates n) rank).real E) atTop (𝓝 0)
  simp_rw [hread]
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (latticeThresholdLaw d) := by unfold latticeThresholdLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  rw [← integral_zero (μ := μ) (G := ℝ)]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => (hmeas.comp (hT n).measurable).aestronglyMeasurable
  · exact integrable_const 1
  · exact fun n => Eventually.of_forall fun z => by by_cases h : T n z ∈ E <;> simp [f,h]
  · filter_upwards [ae_threshold_observedHead_eventually_eq_zero (B := B)
      L M K slope p rank hb hmiss rates hpos hlim port] with z hz
    apply tendsto_const_nhds.congr'
    have hcase : ∀ n, (fun x => ((forgetRootedCuts (T n z)).2 x).2) =
        fun x => (z.1.2.1 x).2 := fun _ => rfl
    by_cases ha : Nonreturning (fun x => (z.1.2.1 x).2) a
    · filter_upwards [hz a ha] with n hn
      symm
      apply indicator_of_notMem
      intro he
      exact he.2 hn
    · exact Eventually.of_forall fun n => by
        symm
        apply indicator_of_notMem
        intro he
        exact ha (hcase n ▸ he.1)

end LorentzMirror.Homogenization
