import LorentzMirror.Homogenization.PositiveAnchorPhaseStationarity
import LorentzMirror.Homogenization.RareRoot.GraphSources
import LorentzMirror.Homogenization.RareRoot.SelectedRouteWindowReplay
import LorentzMirror.Homogenization.PalmAmplitudeCount

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

variable {B b d : ℕ} [NeZero B] [NeZero b]

/-- Both observed halves point out from this true escaping cut. In
the observed orientation field each outward graph source has a false
bit at its corresponding inward physical port. -/
def positiveObservedEscapingPair (a : State d) : Set (RootedSignedSample b d) :=
  { z | sampleCut z.1 (physicalBond a) = true ∧
    z.2 a = false ∧ z.2 (reverseState a) = false ∧ Nonreturning (sampleMatching z.1) a }

theorem measurableSet_positiveObservedEscapingPair (a : State d) :
    MeasurableSet (positiveObservedEscapingPair (b := b) a) := by
  have hcut : Measurable (fun z : RootedSignedSample b d => sampleCut z.1 (physicalBond a)) :=
    (measurable_pi_apply (physicalBond a)).comp
      ((measurable_sampleCut (b := b) (d := d)).comp measurable_fst)
  have hbit (t : State d) : Measurable (fun z : RootedSignedSample b d => z.2 t) :=
    (measurable_pi_apply t).comp measurable_snd
  exact (hcut (measurableSet_singleton true)).inter
    ((hbit a (measurableSet_singleton false)).inter
      ((hbit (reverseState a) (measurableSet_singleton false)).inter
        ((measurable_sampleMatching.comp measurable_fst) (measurableSet_nonreturning a))))

private theorem positiveForward_false_iff_source_of_cut (rank : State d → ℕ) (a : State d)
    (z : RootedSignedSample b d) (hc : sampleCut z.1 (physicalBond a) = true) :
    positiveForward rank z a = false ↔ rootedOutgoingCutSource rank a z := by
  have ha : Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) a := by
    left
    use 0
    simp [stateAt,physicalBond_mem_infiniteKept,hc]
  simp [positiveForward,rootedOutgoingCutSource,ha,hc]

/-- The escaping two-source Palm event is exactly the realized
observed-graph event under the original positive-cut law. -/
theorem ae_positiveObservedEscapingPair_eq {B : ℕ} [NeZero B] (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (hb : 1 < b) (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d) :
    (observePositiveSigns (b := b) rank ⁻¹' positiveObservedEscapingPair a) =ᵐ[rootedSignedLaw b d p rate]
      (rootedDoubleSourceProjection (b := b) ⁻¹' escapingDoubleSource a rank) := by
  let γ := gridDigitLaw b d
  let η := markedEnvironmentLaw d p
  let T := commonSignLaw d
  let : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let : IsProbabilityMeasure η := by unfold η markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure T := by unfold T commonSignLaw; infer_instance
  let μ := rootedSignedLaw b d p rate
  have hD : MeasurePreserving (fun z : RootedSignedSample b d => z.1.1) μ γ :=
    measurePreserving_fst.comp measurePreserving_fst
  have he := hD.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))
  have hread := (rootedDoubleSourceProjection_preserves (b := b) p rate).quasiMeasurePreserving.ae
    (doubleSource_has_readouts_ae p rate hpos a)
  filter_upwards [he,hread] with z hz hr'
  have hgate : rootedDoubleSourceProjection z ∈ doubleSourceEvent a rank ↔
      rootedOutgoingCutSource rank a z ∧ rootedOutgoingCutSource rank (reverseState a) z := by
    by_cases hc : sampleCut z.1 (physicalBond a) = true
    · obtain ⟨n,m,c,e,hc',he'⟩ := hr' hc
      exact rootedDoubleSource_iff_graphSources rank hr z (digitRootBox B (sampleDigits z.1)) hz hc' he'
    · exact iff_of_false (fun hh => hc hh.1.1) (fun hh => hc hh.1.1)
  apply propext
  change (sampleCut z.1 (physicalBond a) = true ∧ positiveForward rank z a = false ∧
    positiveForward rank z (reverseState a) = false ∧ Nonreturning (sampleMatching z.1) a) ↔
      rootedDoubleSourceProjection z ∈ doubleSourceEvent a rank ∧ Nonreturning (sampleMatching z.1) a
  rw [hgate]
  by_cases hc : sampleCut z.1 (physicalBond a) = true
  · have hc' : sampleCut z.1 (physicalBond (reverseState a)) = true := by
      simpa only [physicalBond_reverseState] using hc
    simp only [hc,true_and,positiveForward_false_iff_source_of_cut rank a z hc,
      positiveForward_false_iff_source_of_cut rank (reverseState a) z hc',and_assoc]
  · exact iff_of_false (fun hh => hc hh.1) (fun hh => hc hh.1.1.1)

theorem positiveObservedEscapingPair_shift (q : Site d) (a : State d)
    (z : RootedSignedSample b d) :
    shiftPositiveObserved (B := B) q z ∈ positiveObservedEscapingPair a ↔
      z ∈ positiveObservedEscapingPair (shiftState (cellOffset B q) a) := by
  let s := cellOffset B q
  change (sampleCut z.1 (shiftBond s (physicalBond a)) = true ∧
    z.2 (shiftState s a) = false ∧ z.2 (shiftState s (reverseState a)) = false ∧
      Nonreturning (translate s (sampleMatching z.1)) a) ↔ _
  rw [← physicalBond_shiftState,← reverseState_shiftState,nonreturning_translate_iff]
  rfl

/-- Each cell translate of one fixed directed root supplies a distinct
physical unoriented bond. The reversal alternative cannot preserve its
fixed port. -/
theorem injective_physicalCellRootBond (a : State d) :
    Function.Injective (fun q : Site d => physicalBond (shiftState (cellOffset B q) a)) := by
  intro q q' he
  rcases physicalBond_eq_iff.mp he with h | h
  · have hx := (congrArg Prod.fst h).symm
    change cellOffset B q + a.1 = cellOffset B q' + a.1 at hx
    have hy := add_right_cancel hx
    funext i
    have hi := congrFun hy i
    change (B : ℤ) * q i = (B : ℤ) * q' i at hi
    exact mul_left_cancel₀ (by exact_mod_cast (NeZero.ne B)) hi
  · have hv := congrArg (fun t : State d => t.2.2) h
    cases hsign : a.2.2 <;> simp [shiftState,reverseState,Port.opposite,hsign] at hv

/-- The actual centered amplitude discrepancy on the observed
positive-rate chart. -/
noncomputable def positiveObservedAmplitudeError (L M K h : ℝ)
    (k : Space d) (ε : ℝ) (ref : Port d) (c : ℂ) (q : Site d)
    (z : RootedSignedSample b d) : ℝ :=
  ‖positiveObservedAnchorValue (B := B) L M K h (midpointFourierPayoff k ε) ref q z -
    c * positiveAnchorShiftPhase B k ε q‖

theorem measurable_positiveObservedAmplitudeError (L M K h : ℝ)
    (k : Space d) (ε : ℝ) (ref : Port d) (c : ℂ) (q : Site d) :
    Measurable (positiveObservedAmplitudeError (B := B) (b := b) L M K h k ε ref c q) :=
  ((measurable_positiveObservedAnchorValue (B := B) L M K h _ ref q).sub measurable_const).norm

theorem positiveObservedAmplitudeError_le (L M K h : ℝ)
    (k : Space d) (ε : ℝ) (ref : Port d) (c : ℂ) (q : Site d) (z : RootedSignedSample b d) :
    positiveObservedAmplitudeError (B := B) L M K h k ε ref c q z ≤ 1 + ‖c‖ := by
  have hu : ‖positiveObservedAnchorValue (B := B) L M K h (midpointFourierPayoff k ε) ref q z‖ ≤ 1 := by
    unfold positiveObservedAnchorValue
    split
    · simp
    · exact norm_chartWalkMean_le _ _ _ zero_le_one (fun t => (norm_midpointFourierPayoff k ε t).le)
  exact (norm_sub_le _ _).trans (by rw [norm_mul,norm_positiveAnchorShiftPhase,mul_one]; gcongr)

private theorem originalRoot_escapingPair_mass (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (a : State d) :
    (rootedSignedLaw b d p rate).real
      (rootedDoubleSourceProjection (b := b) ⁻¹' escapingDoubleSource a rank) =
      (rate : ℝ) / 4 * (environmentLaw d p).real {ω | Nonreturning ω a} := by
  rw [Measure.real,(rootedDoubleSourceProjection_preserves (b := b) p rate).measure_preimage
    (measurableSet_escapingDoubleSource a rank).nullMeasurableSet,
    escapingDoubleSource_mass p a rate hpos rank]
  simp only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,
    ENNReal.toReal_ofNat,ENNReal.toReal_ofReal hpos.le]
  ring

/-- Exact normalization and rerooting of each physical summand. The
centered read at cell q and the escaping gate at a become the origin
read and the gate at the bond translated by -q. -/
theorem escapingSignedPalm_anchorError_recenter (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (hb : 1 < b) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (q : Site d) (k : Space d) (ε : ℝ) (ref : Port d) (c : ℂ) :
    let μ := rootedSignedLaw b d p rate
    let ν := positiveObservedLaw b d p rate rank
    let θ := (environmentLaw d p).real {ω | Nonreturning ω a}
    let G := positiveObservedAmplitudeError (B := B) (b := b) L M K h k ε ref c
    (∫ z, ‖spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref q z -
      c * positiveAnchorShiftPhase B k ε q‖ ∂escapingSignedPalm (b := b) p rate a rank) =
      (((rate : ℝ)/4) * θ)⁻¹ *
      (∫ z in positiveObservedEscapingPair (shiftState (cellOffset B (-q)) a), G 0 z ∂ν) := by
  intro μ ν θ G
  let O := observePositiveSigns (b := b) rank
  let E := rootedDoubleSourceProjection (b := b) ⁻¹' escapingDoubleSource a rank
  let H := positiveObservedEscapingPair (b := b) a
  let T := shiftPositiveObserved (B := B) (b := b) (-q)
  let H' := positiveObservedEscapingPair (b := b) (shiftState (cellOffset B (-q)) a)
  have hm : Measurable O := measurable_observePositiveSigns rank
  have hmH : MeasurableSet H := measurableSet_positiveObservedEscapingPair a
  have hmH' : MeasurableSet H' := measurableSet_positiveObservedEscapingPair _
  have hT : MeasurePreserving T ν ν := shiftPositiveObserved_preserves (B := B) (b := b) p rate hpos hb (-q) rank hr
  have hG (q : Site d) : Measurable (G q) := measurable_positiveObservedAmplitudeError (B := B) (b := b) L M K h k ε ref c q
  have hE := ae_positiveObservedEscapingPair_eq (B := B) (b := b) p rate hpos hb rank hr a
  have hF := ae_positiveObservedAnchorValue_eq_spatialAnchorValue (B := B) (b := b)
    L M K h (midpointFourierPayoff k ε) ref p rate hpos hb rank
  have hA : (∫ z in E, ‖spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref q z -
      c * positiveAnchorShiftPhase B k ε q‖ ∂μ) = ∫ z in H, G q z ∂ν := by
    calc
      _ = ∫ z in E, G q (O z) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hF] with z hz
        unfold G positiveObservedAmplitudeError
        rw [hz q]
      _ = ∫ z in O ⁻¹' H, G q (O z) ∂μ := by rw [Measure.restrict_congr_set hE.symm]
      _ = _ := by
        rw [← integral_indicator (hm hmH),← integral_indicator hmH]
        have he : (fun z => (O ⁻¹' H).indicator (fun z' => G q (O z')) z) =
            fun z => H.indicator (G q) (O z) := rfl
        rw [he,← integral_map hm.aemeasurable ((hG q).indicator hmH).aestronglyMeasurable]
        rfl
  have hshift : (∫ z in H, G q z ∂ν) = ∫ z in H', G 0 z ∂ν := by
    rw [← integral_indicator hmH,← integral_indicator hmH']
    have hmap : (∫ z, H.indicator (G q) (T z) ∂ν) = ∫ z, H.indicator (G q) z ∂ν := by
      rw [← integral_map hT.measurable.aemeasurable ((hG q).indicator hmH).aestronglyMeasurable,
        hT.map_eq]
    rw [← hmap]
    apply integral_congr_ae
    filter_upwards [ae_positiveObservedAnchorCenteredNorm_shift (B := B) (b := b)
      L M K h p rate hpos hb rank hr (-q) k ε ref c] with z hz
    have he : G q (T z) = G 0 z := by
      have eq := hz q
      rw [neg_add_cancel] at eq
      exact eq.symm
    have hb' : T z ∈ H ↔ z ∈ H' := positiveObservedEscapingPair_shift (B := B) (-q) a z
    by_cases hh : z ∈ H'
    · rw [indicator_of_mem (hb'.mpr hh),indicator_of_mem hh,he]
    · rw [indicator_of_notMem (mt hb'.mp hh),indicator_of_notMem hh]
  change (∫ z, _ ∂ProbabilityTheory.cond μ E) = _
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  change (μ.real E)⁻¹ * (∫ z in E, _ ∂μ) = _
  rw [originalRoot_escapingPair_mass p rate hpos rank a,hA,hshift]

/-- The exact averaged physical Palm error is controlled by the
ordinary root mean square and the genuine cut count of the distinct
cell translates of the root bond. -/
theorem escapingSignedPalm_anchorError_sum_le (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (hb : 1 < b) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (W : Finset (Site d)) (k : Space d) (ε : ℝ) (ref : Port d) (c : ℂ) :
    let μ := rootedSignedLaw b d p rate
    let θ := (environmentLaw d p).real {ω | Nonreturning ω a}
    let F q (z : RootedSignedSample b d) :=
      ‖spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref q z -
        c * positiveAnchorShiftPhase B k ε q‖
    (∑ q ∈ W, ∫ z, F q z ∂escapingSignedPalm (b := b) p rate a rank) ≤
      (((rate : ℝ)/4) * θ)⁻¹ * (Real.sqrt (∫ z, (F 0 z)^2 ∂μ) *
        Real.sqrt ((W.card : ℝ)*(rate : ℝ)*(1-(rate : ℝ)) + ((W.card : ℝ)*(rate : ℝ))^2)) := by
  intro μ θ F
  let ν := positiveObservedLaw b d p rate rank
  let O := observePositiveSigns (b := b) rank
  let G := positiveObservedAmplitudeError (B := B) (b := b) L M K h k ε ref c
  let u (q : Site d) := shiftState (cellOffset B (-q)) a
  let S := W.image (fun q => physicalBond (u q))
  let H (q : Site d) := positiveObservedEscapingPair (b := b) (u q)
  let GateSum (z : RootedSignedSample b d) := ∑ q ∈ W, (H q).indicator (fun _ => (1 : ℝ)) z
  let cutCount (z : RootedSignedSample b d) := weightedCutCount S (fun _ => 1) (sampleCut z.1)
  have hI : Function.Injective (fun q => physicalBond (u q)) :=
    (injective_physicalCellRootBond (B := B) a).comp neg_injective
  have hS : S.card = W.card := Finset.card_image_of_injective W hI
  have hG (q : Site d) : Measurable (G q) := measurable_positiveObservedAmplitudeError (B := B) (b := b) L M K h k ε ref c q
  have hH (q : Site d) : MeasurableSet (H q) := measurableSet_positiveObservedEscapingPair _
  have hGate : Measurable GateSum := Finset.measurable_sum W fun q _ => measurable_const.indicator (hH q)
  have hO : Measurable O := measurable_observePositiveSigns rank
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw markedCutSampleLaw; infer_instance
  let : IsProbabilityMeasure ν := ⟨by
    change (μ.map O) univ = _
    rw [Measure.map_apply hO MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hGi : Integrable (G 0) ν := Integrable.of_bound (hG 0).aestronglyMeasurable (1+‖c‖)
    (Eventually.of_forall fun z => by
      dsimp only [G,positiveObservedAmplitudeError]
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact positiveObservedAmplitudeError_le L M K h k ε ref c 0 z)
  have hGreal : ∀ᵐ z ∂μ, G 0 (O z) = F 0 z := by
    filter_upwards [ae_positiveObservedAnchorValue_eq_spatialAnchorValue (B := B) (b := b)
      L M K h _ ref p rate hpos hb rank] with z hz
    unfold G F positiveObservedAmplitudeError
    rw [hz 0]
  have hF : MemLp (F 0) 2 μ := MemLp.of_bound
    ((measurable_spatialAnchorValue (B := B) L M K h rank _ ref 0).sub measurable_const).norm.aestronglyMeasurable
    (1+‖c‖) (Eventually.of_forall fun z => by
      dsimp only [F]
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by
        rw [norm_mul,norm_positiveAnchorShiftPhase,mul_one]
        gcongr
        exact norm_spatialAnchorValue_le (B := B) L M K h rank _ ref 0
          (fun t => (norm_midpointFourierPayoff k ε t).le) z))
  have hle (z : RootedSignedSample b d) : GateSum (O z) ≤ cutCount z := by
    unfold GateSum cutCount weightedCutCount
    rw [Finset.sum_image hI.injOn]
    apply Finset.sum_le_sum
    intro q _
    by_cases hz : O z ∈ H q
    · have hc : sampleCut z.1 (physicalBond (u q)) = true := hz.1
      rw [indicator_of_mem hz]
      simp [cutBit,hc]
    · rw [indicator_of_notMem hz]
      simp only [one_mul,cutBit]
      split <;> norm_num
  have hcountI : Integrable cutCount μ := by
    have he : cutCount = ∑ a ∈ S, (fun z : RootedSignedSample b d => cutBit a (sampleCut z.1)) := by
      funext z
      simp [cutCount,weightedCutCount,Finset.sum_apply]
    rw [he]
    exact integrable_finsetSum' S fun a _ =>
      ((cutBit_memLp a rate).comp_measurePreserving
        (rootedSigned_cut_preserves (b := b) p rate)).integrable (by norm_num)
  have hproduct : Integrable (fun z => F 0 z * cutCount z) μ := by
    apply (hcountI.norm.const_mul (1+‖c‖)).mono'
    · have hcm : Measurable cutCount := Finset.measurable_sum _ fun t _ =>
        measurable_const.mul ((measurable_cutBit t).comp
          ((measurable_sampleCut (b := b) (d := d)).comp measurable_fst))
      have hFm : Measurable (F 0) :=
        ((measurable_spatialAnchorValue (B := B) (b := b) L M K h rank _ ref 0).sub measurable_const).norm
      exact (hFm.mul hcm).aestronglyMeasurable
    · exact Eventually.of_forall fun z => by
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        dsimp only [F]
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by
          rw [norm_mul,norm_positiveAnchorShiftPhase,mul_one]
          gcongr
          exact norm_spatialAnchorValue_le (B := B) L M K h rank _ ref 0
            (fun t => (norm_midpointFourierPayoff k ε t).le) z)
  calc
    _ = (((rate : ℝ)/4) * θ)⁻¹ * ∑ q ∈ W, ∫ z in H q, G 0 z ∂ν := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ =>
        escapingSignedPalm_anchorError_recenter (B := B) L M K h p rate hpos hb rank hr a q k ε ref c
    _ = (((rate : ℝ)/4) * θ)⁻¹ * ∫ z, G 0 (O z) * GateSum (O z) ∂μ := by
      congr 1
      have hEq (q : Site d) : (H q).indicator (G 0) =
          fun z => G 0 z * (H q).indicator (fun _ => (1 : ℝ)) z := by
        funext z
        by_cases hz : z ∈ H q <;> simp [hz]
      simp_rw [← integral_indicator (hH _)]
      rw [← integral_finset_sum _ (fun q _ => hGi.indicator (hH q))]
      simp_rw [hEq,← Finset.mul_sum]
      change (∫ z, (G 0 * GateSum) z ∂ν) = ∫ z, (G 0 * GateSum) (O z) ∂μ
      exact integral_map hO.aemeasurable ((hG 0).mul hGate).aestronglyMeasurable
    _ ≤ (((rate : ℝ)/4) * θ)⁻¹ * (∫ z, F 0 z * cutCount z ∂μ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ = ∫ z, F 0 z * GateSum (O z) ∂μ := integral_congr_ae
          (hGreal.mono fun z hz => by rw [hz])
        _ ≤ _ := by
          apply integral_mono_of_nonneg _ hproduct
          · exact Eventually.of_forall fun z => mul_le_mul_of_nonneg_left (hle z) (norm_nonneg _)
          · exact Eventually.of_forall fun z =>
              mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun q _ => indicator_nonneg
                (fun _ _ => zero_le_one) _)
    _ ≤ _ := by
      have h := rootedSigned_amplitude_cutCount_le p rate S (F 0) hF (fun _ => norm_nonneg _)
      rw [hS] at h
      exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Once the cell count times the cut rate is at least one, the
mean error over the actual escaping Palm cube is controlled uniformly
by the ordinary-law root mean square. -/
theorem escapingSignedPalm_anchorError_average_le (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (hb : 1 < b) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (hθ : 0 < (environmentLaw d p).real {ω | Nonreturning ω a})
    (W : Finset (Site d)) (hW : 1 ≤ (W.card : ℝ) * (rate : ℝ))
    (k : Space d) (ε : ℝ) (ref : Port d) (c : ℂ) :
    let μ := rootedSignedLaw b d p rate
    let θ := (environmentLaw d p).real {ω | Nonreturning ω a}
    let F q (z : RootedSignedSample b d) :=
      ‖spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref q z -
        c * positiveAnchorShiftPhase B k ε q‖
    (W.card : ℝ)⁻¹ * (∑ q ∈ W, ∫ z, F q z ∂escapingSignedPalm (b := b) p rate a rank) ≤
      (8/θ) * Real.sqrt (∫ z, (F 0 z)^2 ∂μ) := by
  intro μ θ F
  let A := Real.sqrt (∫ z, (F 0 z)^2 ∂μ)
  let t : ℝ := (W.card : ℝ) * (rate : ℝ)
  have ht : 1 ≤ t := hW
  have hWt : 0 < (W.card : ℝ) := by
    by_contra! hn
    have h := mul_nonpos_of_nonpos_of_nonneg hn hpos.le
    linarith
  have hcard : (W.card : ℝ) ≠ 0 := hWt.ne'
  have hθ' : θ ≠ 0 := hθ.ne'
  have hpos' : (rate : ℝ) ≠ 0 := hpos.ne'
  have hbnd : Real.sqrt (t*(1-(rate : ℝ)) + t^2) ≤ 2*t := by
    have ht0 : 0 ≤ t := by linarith
    have ht2 : t ≤ t^2 := by simpa [pow_two] using (mul_le_mul_of_nonneg_left ht ht0)
    have htε : 0 ≤ t * (rate : ℝ) := mul_nonneg ht0 hpos.le
    refine (Real.sqrt_le_sqrt (show t*(1-(rate : ℝ)) + t^2 ≤ (2*t)^2 by nlinarith)).trans_eq ?_
    exact Real.sqrt_sq (by positivity)
  refine (mul_le_mul_of_nonneg_left
    (escapingSignedPalm_anchorError_sum_le (B := B) L M K h p rate hpos hb rank hr a W k ε ref c)
    (inv_nonneg.mpr (by positivity))).trans ?_
  change (W.card : ℝ)⁻¹ * ((((rate : ℝ)/4) * θ)⁻¹ *
    (A * Real.sqrt (t*(1-(rate : ℝ)) + t^2))) ≤ _
  rw [← mul_assoc]
  calc
    _ ≤ (W.card : ℝ)⁻¹ * (((rate : ℝ)/4) * θ)⁻¹ * (A * (2*t)) := by gcongr
    _ = _ := by
      dsimp only [t]
      field_simp
      dsimp only [A]
      ring

/-- At diverging physical root counts, ordinary anchor concentration
transfers to the exact escaping two-source Palm average. -/
theorem escapingSignedPalm_anchorError_average_tendsto (L M K h p : ℝ)
    (rate : ℕ → I) (hpos : ∀ m, 0 < (rate m : ℝ)) (hb : 1 < b)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (hθ : 0 < (environmentLaw d p).real {ω | Nonreturning ω a})
    (W : ℕ → Finset (Site d)) (hW : ∀ᶠ m in atTop, 1 ≤ ((W m).card : ℝ) * (rate m : ℝ))
    (k : Space d) (ε : ℕ → ℝ) (ref : Port d) (c : ℂ)
    (hroot : Tendsto (fun m => ∫ z, ‖spatialAnchorValue (B := B) L M K h rank
      (midpointFourierPayoff k (ε m)) ref 0 z - c‖ ∂rootedSignedLaw b d p (rate m)) atTop (𝓝 0)) :
    Tendsto (fun m => ((W m).card : ℝ)⁻¹ * ∑ q ∈ W m,
      ∫ z, ‖spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k (ε m)) ref q z -
        c * positiveAnchorShiftPhase B k (ε m) q‖
          ∂escapingSignedPalm (b := b) p (rate m) a rank) atTop (𝓝 0) := by
  let μ m := rootedSignedLaw b d p (rate m)
  let θ := (environmentLaw d p).real {ω | Nonreturning ω a}
  let F m q (z : RootedSignedSample b d) :=
    ‖spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k (ε m)) ref q z -
      c * positiveAnchorShiftPhase B k (ε m) q‖
  have hphase (m : ℕ) : positiveAnchorShiftPhase B k (ε m) (0 : Site d) = 1 := by
    have hz : cellOffset B (0 : Site d) = 0 := by ext i; simp [cellOffset]
    have hz' : realSite (0 : Site d) = (0 : Space d) := by ext i; simp [realSite]
    simp [positiveAnchorShiftPhase,hz,hz']
  have hroot' : Tendsto (fun m => ∫ z, F m 0 z ∂μ m) atTop (𝓝 0) := by
    simpa only [F,μ,hphase,mul_one] using hroot
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let : ∀ m, IsProbabilityMeasure (μ m) := fun m => by unfold μ rootedSignedLaw markedCutSampleLaw; infer_instance
  have hB (m : ℕ) (z : RootedSignedSample b d) : F m 0 z ≤ 1+‖c‖ := by
    dsimp only [F]
    exact (norm_sub_le _ _).trans (by
      rw [norm_mul,norm_positiveAnchorShiftPhase,mul_one]
      exact add_le_add_left (norm_spatialAnchorValue_le (B := B) L M K h rank _ ref 0
        (fun t => (norm_midpointFourierPayoff k (ε m) t).le) z) _)
  have hint (m : ℕ) : Integrable (F m 0) (μ m) := Integrable.of_bound
    (((measurable_spatialAnchorValue (B := B) L M K h rank _ ref 0).sub measurable_const).norm.aestronglyMeasurable)
    (1+‖c‖) (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hB m z)
  have hs (m : ℕ) : (∫ z, (F m 0 z)^2 ∂μ m) ≤ (1+‖c‖) * ∫ z, F m 0 z ∂μ m := by
    rw [← integral_const_mul]
    have hdom := (hint m).const_mul (1+‖c‖)
    have hh : Integrable (fun z => (F m 0 z)^2) (μ m) :=
      hdom.mono' (((hint m).aestronglyMeasurable.pow 2)) (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _),pow_two]
        exact mul_le_mul_of_nonneg_right (hB m z) (norm_nonneg _))
    exact integral_mono hh hdom fun z => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hB m z) (norm_nonneg _)
  have hSq : Tendsto (fun m => ∫ z, (F m 0 z)^2 ∂μ m) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hroot'.const_mul (1+‖c‖))
      (Eventually.of_forall fun m => integral_nonneg fun _ => sq_nonneg _) (Eventually.of_forall hs)
  have hsqrt' : Tendsto (fun m => Real.sqrt (∫ z, (F m 0 z)^2 ∂μ m)) atTop (𝓝 0) := by
    have hs : Tendsto (fun m => Real.sqrt (∫ z, (F m 0 z)^2 ∂μ m))
        atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hSq
    simpa only [Real.sqrt_zero] using hs
  have hsqrt : Tendsto (fun m => (8/θ)*Real.sqrt (∫ z, (F m 0 z)^2 ∂μ m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsqrt'.const_mul (8/θ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt
    (Eventually.of_forall fun m => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)) ?_
  filter_upwards [hW] with m hm
  exact escapingSignedPalm_anchorError_average_le (B := B) L M K h p (rate m) (hpos m)
    hb rank hr a hθ (W m) hm k (ε m) ref c

end LorentzMirror.Homogenization
