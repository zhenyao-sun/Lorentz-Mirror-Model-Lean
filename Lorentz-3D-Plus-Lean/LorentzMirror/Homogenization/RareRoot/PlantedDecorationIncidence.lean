import LorentzMirror.Homogenization.RareRoot.PlantedPalmGeometry
import LorentzMirror.Homogenization.RareRoot.PlantedInfiniteWindow
import LorentzMirror.Homogenization.RareRoot.RootedDecoratedHarmonic
import LorentzMirror.Homogenization.RareRoot.RootedDecoratedEnergy

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Topology unitInterval BoundedContinuousFunction

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d : ℕ}
set_option synthInstance.maxSize 512

/-- Incidence compatibility in precisely the existing rooted decoration
coordinates. There are no new decoration or edge-name variables. -/
def PlantedDecorationIncidence {ω : Environment d} {K : Set (Site d)} {root : State d}
    (P : PlantedChartInput ω K root) (z : RootedDecorationSpace b d) : Prop :=
  (∀ a : PhysicalDart d, z.2.1 (rootedOutgoingFlag a) = 1 ↔
    ∃ e : P.Arrow, e.val.val = a) ∧
  ∀ a t : PhysicalDart d, z.2.1 (rootedArrivalFlag a t) = 1 ↔
    ∃ e : P.Arrow, e.val.val = a ∧ (P.mate e.val).val = t

namespace PlantedChartInput

variable {ω : Environment d} {K : Set (Site d)} {root : State d}
variable (P : PlantedChartInput ω K root)

/-- Neither terminal is an incoming arrow endpoint: each is a source
and its unique named dart has positive orientation. -/
theorem mate_is_core (e : P.Arrow) : ∃ a : State d, (P.mate e.val).val = .inl a := by
  have he := P.mate_flip e.val
  rw [show plantedDartForward P.rank P.bits ω root e.val.val = true from e.property] at he
  cases ht : (P.mate e.val).val with
  | inl a => exact ⟨a,rfl⟩
  | inr a => simp [ht,plantedDartForward] at he

/-- This is the full finite outgoing-star test used by 03l. All
outgoing core heads retain their exact state labels. -/
theorem decoratedCoreStar_of_incidence (z : RootedDecorationSpace b d)
    (hz : PlantedDecorationIncidence P z) (x : K) (p : Port d) :
    let head (q : Port d) := physicalDartPort (P.walkChart.jumpEnd (x.val,q))
    decoratedCoreStar (b := b) (x.val,p) (P.walkChart.outgoing x.val) head z := by
  intro head
  refine ⟨fun q => ?_,fun q hq => ?_⟩
  · rw [hz.1,P.mem_walkChart_outgoing]
    constructor
    · rintro ⟨e,he⟩
      refine ⟨e,(P.graph.mem_outArrows e _).mpr ?_,he⟩
      have hd := e.val.property
      rw [he] at hd
      have hde : e.val = (⟨.inl (x.val,q),hd⟩ : PlantedDart ω K root) := Subtype.ext he
      change plantedDartOwner ω K root e.val = .inl x
      rw [hde]
      rfl
    · rintro ⟨e,_,he⟩
      exact ⟨e,he⟩
  · obtain ⟨e,_,he⟩ := (P.mem_walkChart_outgoing x q).mp hq
    obtain ⟨a,ha⟩ := P.mate_is_core e
    apply (hz.2 _ _).mpr
    refine ⟨e,he,?_⟩
    rw [ha]
    congr 1
    dsimp only [head]
    rw [P.walkChart_jumpEnd e _ he,ha]
    rfl

theorem decorated_source_flags (z : RootedDecorationSpace b d)
    (hz : PlantedDecorationIncidence P z) (s : Bool) :
    z.2.1 (rootedOutgoingFlag (.inr (plantedTerminalName root s))) = 1 ∧
    z.2.1 (rootedArrivalFlag (.inr (plantedTerminalName root s)) (.inl (P.rootEndPort s))) = 1 := by
  let a : PlantedDart ω K root := plantedTerminalDart ω K root s
  let e : P.Arrow := ⟨a,rfl⟩
  have hm : ∃ m, namedReturn ω (plantedSingleCut root) K a.val = some (m,(P.rootEndDart s).val) := by
    cases s
    · exact ⟨_,P.rootSurgery.1⟩
    · exact ⟨_,P.rootSurgery.2.1⟩
  obtain ⟨m,hm⟩ := hm
  exact ⟨(hz.1 _).mpr ⟨e,rfl⟩,
    (hz.2 _ _).mpr ⟨e,rfl,congrArg Subtype.val (P.mate_of_return a (P.rootEndDart s) m hm)⟩⟩

/-- Once the actual physical return has stabilized, the two original
decoration coordinates are read from the same outgoing flag. This handles
a genuine named core or terminal dart and any tested arrival label. -/
theorem actualNamedFlag_pair_of_return {B : ℕ} [NeZero B] [NeZero b]
    (L M T h : ℝ) (z : RootedSignedSample b d)
    (a : PlantedDart ω K root) (t : PhysicalDart d) (n : ℕ)
    (hret : rootedInfiniteNamedReturn (B := B) L M T h a.val z.1 =
      some (n,(P.mate a).val)) :
    (rootedDecorationFlag (B := B) L M T h P.rank z (rootedArrivalFlag a.val t) = 1 ↔
      rootedInfiniteArrowName (B := B) L M T h P.rank z a.val ∧ (P.mate a).val = t) ∧
    (rootedDecorationFlag (B := B) L M T h P.rank z (rootedOutgoingFlag a.val) = 1 ↔
      rootedInfiniteArrowName (B := B) L M T h P.rank z a.val) := by
  rw [rootedDecorationFlag_arrival_iff,rootedDecorationFlag_outgoing_iff]
  exact ⟨by simp [rootedInfiniteArrowEnd,hret],Iff.rfl⟩

/-- The actual Palm source gate yields both source flags of 03l's
decoration, with the first physical retained-core arrival. -/
theorem actualSourceFlags_of_return {B : ℕ} [NeZero B] [NeZero b]
    (L M T h : ℝ) (z : RootedSignedSample b d) (s : Bool) (n : ℕ)
    (hsource : rootedOutgoingCutSource P.rank (plantedTerminalName root s) z)
    (hret : rootedInfiniteNamedReturn (B := B) L M T h
      (.inr (plantedTerminalName root s)) z.1 = some (n,.inl (P.rootEndPort s))) :
    rootedDecorationFlag (B := B) L M T h P.rank z
      (rootedOutgoingFlag (.inr (plantedTerminalName root s))) = 1 ∧
    rootedDecorationFlag (B := B) L M T h P.rank z
      (rootedArrivalFlag (.inr (plantedTerminalName root s)) (.inl (P.rootEndPort s))) = 1 := by
  rw [rootedDecorationFlag_outgoing_iff,rootedDecorationFlag_arrival_iff]
  exact ⟨hsource,hsource,by simp [rootedInfiniteArrowEnd,hret]⟩

end PlantedChartInput

/-- A physical dart absent from the planted chart contributes zero
to both flags, independently of the signed tape. The original core,
activity and physical cut tests are the only inputs. -/
theorem plantedAbsent_decoratedFlags_eventually {B : ℕ} [NeZero B] [NeZero b]
    (L M T h : ℝ) (rank : State d → ℕ) (ω : Environment d) (K : Set (Site d))
    (root : State d) (z : ℕ → RootedSignedSample b d)
    (hcore : ∀ x, ∀ᶠ n in atTop, x ∈ rootedInfiniteCore (B := B) L M T h (z n) ↔ x ∈ K)
    (hactive : ∀ a, ∀ᶠ n in atTop,
      LorentzMirror.Retention.Active (sampleMatching (z n).1) (infiniteKept (sampleCut (z n).1)) a ↔
      Nonreturning ω a)
    (hcut : ∀ e, ∀ᶠ n in atTop, sampleCut (z n).1 e = plantedSingleCut root e)
    (a : PhysicalDart d) (ha : ¬ PlantedDartValid ω K root a) :
    ∀ᶠ n in atTop,
      rootedDecorationFlag (B := B) L M T h rank (z n) (rootedOutgoingFlag a) = 0 ∧
      ∀ t, rootedDecorationFlag (B := B) L M T h rank (z n) (rootedArrivalFlag a t) = 0 := by
  have hf : ∀ᶠ n in atTop, ¬ rootedInfiniteArrowName (B := B) L M T h rank (z n) a := by
    cases a with
    | inl u =>
      filter_upwards [hcore u.1,hactive u] with n hn hm hp
      have hgate := (mem_infinitePhysicalOutgoingPorts_iff _ _ _ _ u.1 u.2).mp hp
      exact ha ⟨hn.mp hgate.1,hm.mp hgate.2.1⟩
    | inr u =>
      filter_upwards [hcut (physicalBond u)] with n hn hp
      exact ha ((plantedSingleCut_eq_true root (physicalBond u)).mp (hn.symm.trans hp.1))
  filter_upwards [hf] with n hn
  refine ⟨?_,fun t => ?_⟩
  · simp [rootedOutgoingFlag,rootedDecorationFlag,rootedFlagBit,hn]
  · simp [rootedArrivalFlag,rootedDecorationFlag,rootedFlagBit,hn]
/-- The two compulsory source slots survive in the same jointly decorated
weak law, independently of how the walk payoffs and centers are chosen. -/
theorem rootedJointDecoration_limit_sourceFlags {B : ℕ} [NeZero B] [NeZero b]
    (p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (root : State d)
    (hθ : environmentLaw d p {ω | Nonreturning ω root} ≠ 0)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (L M K h : ℝ) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (payoffs : ℕ → State d → ℂ) (hp : ∀ n a, ‖payoffs n a‖ ≤ 1)
    (centers : ℕ → RootedSignedSample b d → ℂ) (hc : ∀ n z, ‖centers n z‖ ≤ 1)
    (hm : ∀ n, Measurable (centers n)) (law : ProbabilityMeasure (RootedDecorationSpace b d))
    (hlim :
      let μ (n : ℕ) : ProbabilityMeasure (RootedSignedSample b d) :=
        ⟨escapingSignedPalm p (rates n) root rank,
          escapingSignedPalm_isProbability p (rates n) (hpos n) root rank hθ⟩
      Tendsto (fun n => (μ n).map (rootedJointDecoration (B := B) L M K h rank root
        (payoffs n) (hp n) (centers n) (hc n))) atTop (𝓝 law)) :
    ∀ᵐ z ∂law.toMeasure, z.2.1 (rootedOutgoingFlag (.inr root)) = 1 ∧
      z.2.1 (rootedOutgoingFlag (.inr (reverseState root))) = 1 := by
  let μ (n : ℕ) : ProbabilityMeasure (RootedSignedSample b d) :=
    ⟨escapingSignedPalm p (rates n) root rank,
      escapingSignedPalm_isProbability p (rates n) (hpos n) root rank hθ⟩
  let record (n : ℕ) := rootedJointDecoration (B := B) L M K h rank root
    (payoffs n) (hp n) (centers n) (hc n)
  have hs n : ∀ᵐ z ∂(μ n).toMeasure, rootedOutgoingCutSource rank root z ∧
      rootedOutgoingCutSource rank (reverseState root) z := by
    have he : ∀ᵐ z ∂(μ n).toMeasure,
        rootedDoubleSourceProjection z ∈ escapingDoubleSource root rank := by
      change ∀ᵐ z ∂escapingSignedPalm p (rates n) root rank,
        z ∈ rootedDoubleSourceProjection ⁻¹' escapingDoubleSource root rank
      exact Measure.smul_absolutelyContinuous.ae_le
        (ae_restrict_mem ((measurableSet_escapingDoubleSource root rank).preimage
          (rootedDoubleSourceProjection_preserves (b := b) p (rates n)).measurable))
    have hg := (cond_absolutelyContinuous (s := rootedDoubleSourceProjection ⁻¹' escapingDoubleSource root rank)).ae_le
      (rootedDoubleSource_iff_graphSources_ae (b := b) p (rates n) (hpos n) rank hr root boxes hex)
    filter_upwards [he,hg] with z hz hequiv
    exact hequiv.mp hz.1
  have hb (a : State d) (ha : a = root ∨ a = reverseState root) :
      ∀ᵐ z ∂law.toMeasure, z.2.1 (rootedOutgoingFlag (.inr a)) = 1 := by
    let coord (z : RootedDecorationSpace b d) := z.2.1 (rootedOutgoingFlag (.inr a))
    let F : RootedDecorationSpace b d →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfCompact
      ⟨(fun v : Fin 2 => if v = 1 then (0 : ℝ≥0) else 1) ∘ coord,
        continuous_of_discreteTopology.comp ((continuous_apply _).comp continuous_snd.fst)⟩
    have hF : Measurable (fun z : RootedDecorationSpace b d => (F z : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp F.continuous.measurable
    have hterm (n : ℕ) : (∫⁻ z, (F z : ℝ≥0∞) ∂((μ n).map (record n)).toMeasure) = 0 := by
      change (∫⁻ z, (F z : ℝ≥0∞) ∂Measure.map (record n) (μ n).toMeasure) = 0
      rw [lintegral_map hF (measurable_rootedJointDecoration L M K h rank root _ _ _ _ (hm n))]
      apply (lintegral_eq_zero_iff (hF.comp
        (measurable_rootedJointDecoration L M K h rank root _ _ _ _ (hm n)))).mpr
      filter_upwards [hs n] with z hz
      have hsrc : rootedOutgoingCutSource rank a z := by rcases ha with rfl | rfl; exacts [hz.1,hz.2]
      have hcoord : coord (record n z) = 1 :=
        (rootedDecorationFlag_outgoing_iff L M K h rank z (.inr a)).mpr hsrc
      change ENNReal.ofNNReal (if coord (record n z) = 1 then 0 else 1) = 0
      simp [hcoord]
    have hh := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hlim F
    have hz : (∫⁻ z, (F z : ℝ≥0∞) ∂law.toMeasure) = 0 :=
      tendsto_nhds_unique hh (tendsto_const_nhds.congr fun n => (hterm n).symm)
    filter_upwards [(lintegral_eq_zero_iff hF).mp hz] with z hz
    change coord z = 1
    by_contra hbad
    change ENNReal.ofNNReal (if coord z = 1 then 0 else 1) = 0 at hz
    simp [hbad] at hz
  exact (hb root (Or.inl rfl)).and (hb (reverseState root) (Or.inr rfl))

/-- Disintegrate the actual escaping Palm law into signed sections of
its physical geometry marginal. This applies to any measurable joint
test, including simultaneous mark, matching, anchor and arrow flags. -/
theorem escapingSignedPalm_apply_conditionalSigns [NeZero b]
    (p : ℝ) (rate : I) (root : State d) (rank : State d → ℕ)
    (A : Set (RootedSignedSample b d)) (hA : MeasurableSet A) :
    let μ := escapingSignedPalm (b := b) p rate root rank
    let E := rootedDoubleSourceProjection ⁻¹' escapingDoubleSource root rank
    μ A = ∫⁻ g : RootedGridSample b d,
      (commonSignLaw d)[(fun bits => (g,bits)) ⁻¹' A | (fun bits => (g,bits)) ⁻¹' E]
        ∂(μ.map Prod.fst) := by
  intro μ E
  let Γ := (gridDigitLaw b d).prod (markedCutSampleLaw d p rate)
  let ν := commonSignLaw d
  letI : IsProbabilityMeasure ν := by unfold ν commonSignLaw; infer_instance
  have hE : MeasurableSet E := (measurableSet_escapingDoubleSource root rank).preimage
    (rootedDoubleSourceProjection_preserves (b := b) p rate).measurable
  let w (g : RootedGridSample b d) := ν ((fun bits => (g,bits)) ⁻¹' E)
  let v (g : RootedGridSample b d) := ν ((fun bits => (g,bits)) ⁻¹' (E ∩ A))
  let f (g : RootedGridSample b d) :=
    ν[(fun bits => (g,bits)) ⁻¹' A | (fun bits => (g,bits)) ⁻¹' E]
  have hw : Measurable w := measurable_measure_prodMk_left hE
  have hv : Measurable v := measurable_measure_prodMk_left (hE.inter hA)
  have hf : ∀ g, f g = (w g)⁻¹ * v g := by
    intro g
    exact cond_apply (hE.preimage (measurable_const.prodMk measurable_id)) ν _
  have hF : Measurable f := by
    simp only [show f = fun g => (w g)⁻¹ * v g from funext hf]
    exact hw.inv.mul hv
  have hμ : μ.map Prod.fst = ((Γ.prod ν) E)⁻¹ • Γ.withDensity w := by
    apply Measure.ext
    intro X hX
    rw [Measure.map_apply measurable_fst hX,show μ = (Γ.prod ν)[|E] from rfl,cond_apply hE,
      Measure.smul_apply,withDensity_apply _ hX,smul_eq_mul,Measure.prod_apply (hE.inter (measurable_fst hX))]
    congr 1
    rw [← lintegral_indicator hX]
    congr 1
    ext g
    by_cases hg : g ∈ X
    · rw [indicator_of_mem hg]
      congr 1
      ext bits
      exact ⟨fun H => H.1,fun H => ⟨H,hg⟩⟩
    · rw [indicator_of_notMem hg]
      have he : Prod.mk g ⁻¹' (E ∩ Prod.fst ⁻¹' X) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ H => hg H.2
      rw [he,measure_empty]
  change (Γ.prod ν)[A | E] = ∫⁻ g, f g ∂μ.map Prod.fst
  rw [hμ,cond_apply hE,Measure.prod_apply (hE.inter hA),lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul Γ hw hF]
  congr 1
  apply lintegral_congr
  intro g
  change v g = w g * f g
  rw [hf]
  change v g = w g * ((w g)⁻¹ * v g)
  by_cases hz : w g = 0
  · have hv0 : v g = 0 := le_antisymm ((measure_mono (preimage_mono inter_subset_left)).trans_eq hz) bot_le
    simp [hz,hv0]
  · rw [← mul_assoc,ENNReal.mul_inv_cancel hz (measure_ne_top ν _),one_mul]

/-- The full physical geometry section, including the cut flags, has the
original marked Palm law and independent physical thresholds with exactly
the root flag forced. -/
theorem originalRoutePalm_threshold_fullGeometry [NeZero b]
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (root : State d) (rank : State d → ℕ) :
    MeasurePreserving
      (fun z : AnchorGeometrySample b d × (PhysicalBond d → I) =>
        (z.1.1,z.1.2,forceRootCut (physicalBond root) (thresholdCuts rate z.2)) : _ → RootedGridSample b d)
      ((originalRoutePalm (b := b) p root).prod (latticeThresholdLaw d))
      ((escapingSignedPalm (b := b) p rate root rank).map Prod.fst) := by
  let L := latticeCutLaw d rate
  let Γ := (gridDigitLaw b d).prod (markedEnvironmentLaw d p)
  let A : Set (AnchorGeometrySample b d) := {z | Nonreturning (fun x => (z.2 x).2) root}
  let T : Set (PhysicalBond d → Bool) := {c | c (physicalBond root) = true}
  let q : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹)^2
  let E := rootedDoubleSourceProjection (b := b) ⁻¹' escapingDoubleSource root rank
  let e := (MeasurableEquiv.prodAssoc : AnchorGeometrySample b d × (PhysicalBond d → Bool) ≃ᵐ
    RootedGridSample b d)
  let W := {z : RootedGridSample b d | Nonreturning (sampleMatching z) root ∧
    sampleCut z (physicalBond root) = true}
  haveI : IsProbabilityMeasure Γ := by unfold Γ gridDigitLaw markedEnvironmentLaw; infer_instance
  haveI : IsProbabilityMeasure L := by unfold L latticeCutLaw; infer_instance
  haveI : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  have hΓ := measurePreserving_prodAssoc (gridDigitLaw b d) (markedEnvironmentLaw d p) L
  have hA : MeasurableSet A :=
    (measurable_pi_iff.mpr fun x => measurable_snd.comp ((measurable_pi_apply x).comp measurable_snd))
      (measurableSet_nonreturning root)
  have hT : MeasurableSet T :=
    (measurable_pi_apply (physicalBond root) : Measurable (fun c : PhysicalBond d → Bool => c (physicalBond root)))
      (measurableSet_singleton true)
  have hW : MeasurableSet W := (measurable_sampleMatching (measurableSet_nonreturning root)).inter
    ((measurable_pi_apply _).comp measurable_sampleCut (measurableSet_singleton true))
  have hE : MeasurableSet E := (rootedDoubleSourceProjection_preserves (b := b) p rate).measurable
    (measurableSet_escapingDoubleSource root rank)
  have hLT : L T ≠ 0 := by
    rw [show L T = ENNReal.ofReal (rate : ℝ) from latticeCutLaw_root root rate]
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have hq : q ≠ 0 := by norm_num [q]
  have hm : Measurable (fun z : AnchorGeometrySample b d × (PhysicalBond d → I) =>
      e (z.1,forceRootCut (physicalBond root) (thresholdCuts rate z.2))) :=
    e.measurable.comp (measurable_fst.prodMk ((measurable_forceRootCut _).comp
      ((thresholdCuts_preserves d rate).measurable.comp measurable_snd)))
  let P := (originalRoutePalm (b := b) p root).prod (latticeThresholdLaw d)
  let f (z : AnchorGeometrySample b d × (PhysicalBond d → I)) :=
    e (z.1,forceRootCut (physicalBond root) (thresholdCuts rate z.2))
  let Q := escapingSignedPalm (b := b) p rate root rank
  haveI : IsProbabilityMeasure (latticeThresholdLaw d) := by unfold latticeThresholdLaw; infer_instance
  haveI : IsFiniteMeasure (originalRoutePalm (b := b) p root) := by unfold originalRoutePalm; infer_instance
  haveI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  haveI : IsProbabilityMeasure (latticeCutLaw d rate) := by unfold latticeCutLaw; infer_instance
  haveI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  haveI : IsProbabilityMeasure (rootedSignedLaw b d p rate) := by
    unfold rootedSignedLaw markedCutSampleLaw
    infer_instance
  haveI : IsFiniteMeasure Q := by unfold Q escapingSignedPalm; infer_instance
  haveI : IsFiniteMeasure (P.map f) := P.isFiniteMeasure_map f
  haveI : IsFiniteMeasure (Q.map Prod.fst) := Q.isFiniteMeasure_map Prod.fst
  haveI : IsFiniteMeasure ((P.map f).map e.symm) := (P.map f).isFiniteMeasure_map _
  haveI : IsFiniteMeasure ((Q.map Prod.fst).map e.symm) := (Q.map Prod.fst).isFiniteMeasure_map _
  refine ⟨hm,?_⟩
  change P.map f = Q.map Prod.fst
  apply e.symm.measurableEmbedding.map_injective
  apply Measure.ext_prod
  intro X Y hX hY
  have hmap : (L.map (forceRootCut (physicalBond root))) = L[|T] := by
    apply Measure.ext
    intro F hF
    rw [Measure.map_apply (measurable_forceRootCut _) hF]
    exact (latticeCutLaw_cond_root _ rate hpos hF).symm
  let J := e.symm ⁻¹' (X ×ˢ Y)
  have hJ : MeasurableSet J := e.symm.measurable (hX.prod hY)
  have hExp : e ⁻¹' W = A ×ˢ T := rfl
  have hU : (gridDigitLaw b d).prod (markedCutSampleLaw d p rate) W = Γ A * L T := by
    change ((gridDigitLaw b d).prod ((markedEnvironmentLaw d p).prod L)) W = _
    rw [← hΓ.measure_preimage hW.nullMeasurableSet]
    exact Measure.prod_prod A T
  have hV : ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)) (W ∩ J) =
      Γ (A ∩ X) * L (T ∩ Y) := by
    change ((gridDigitLaw b d).prod ((markedEnvironmentLaw d p).prod L)) (W ∩ J) = _
    rw [← hΓ.measure_preimage (hW.inter hJ).nullMeasurableSet]
    change (Γ.prod L) (e ⁻¹' (W ∩ J)) = _
    rw [preimage_inter,hExp,show e ⁻¹' J = X ×ˢ Y by ext z; simp [J],prod_inter_prod,Measure.prod_prod]
  have hnormal : rootedSignedLaw b d p rate E = q * (Γ A * L T) := by
    simpa [E,q,hU,W] using rootedEscapingDoubleSource_marked_mass (b := b)
      p rate hpos root rank univ MeasurableSet.univ
  rw [Measure.map_apply e.symm.measurable (hX.prod hY),Measure.map_apply hm hJ,
    Measure.map_apply e.symm.measurable (hX.prod hY),Measure.map_apply measurable_fst hJ]
  have hpre : (fun z : AnchorGeometrySample b d × (PhysicalBond d → I) =>
      e (z.1,forceRootCut (physicalBond root) (thresholdCuts rate z.2))) ⁻¹' J =
      X ×ˢ ((fun u => forceRootCut (physicalBond root) (thresholdCuts rate u)) ⁻¹' Y) := by
    ext z
    simp [J]
  rw [hpre,Measure.prod_prod]
  change (originalRoutePalm (b := b) p root) X *
      (latticeThresholdLaw d) ((forceRootCut (physicalBond root) ∘ thresholdCuts rate) ⁻¹' Y) = _
  rw [← Measure.map_apply
    ((measurable_forceRootCut _).comp (thresholdCuts_preserves d rate).measurable) hY,
    ← Measure.map_map (measurable_forceRootCut _) (thresholdCuts_preserves d rate).measurable,
    (thresholdCuts_preserves d rate).map_eq,hmap]
  change Γ[X | A] * L[Y | T] = (rootedSignedLaw b d p rate)[Prod.fst ⁻¹' J | E]
  rw [cond_apply hA,cond_apply hT,cond_apply hE,hnormal,
    rootedEscapingDoubleSource_marked_mass p rate hpos root rank J hJ,hV]
  have hqT : q * L T ≠ ⊤ := ENNReal.mul_ne_top (by norm_num [q]) (measure_ne_top _ _)
  rw [show q * (Γ A * L T) = (q * L T) * Γ A by ac_rfl,
    ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inl hqT),
    ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inr hLT)]
  calc
    _ = ((q⁻¹ * q) * (Γ A)⁻¹ * Γ (A ∩ X)) * ((L T)⁻¹ * L (T ∩ Y)) := by
      rw [ENNReal.inv_mul_cancel hq (by norm_num [q]),one_mul]
    _ = _ := by
      change _ = ((q⁻¹ * (L T)⁻¹) * (Γ A)⁻¹) * (q * (Γ (A ∩ X) * L (T ∩ Y)))
      ac_rfl

/-- Exact integration of joint original-law tests with the same threshold
tape at every positive rate. The sign section is the conditional sign law,
so repeated path observations retain their dependence. -/
theorem escapingSignedPalm_apply_thresholdSigns [NeZero b]
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (root : State d) (rank : State d → ℕ)
    (A : Set (RootedSignedSample b d)) (hA : MeasurableSet A) :
    let E := rootedDoubleSourceProjection ⁻¹' escapingDoubleSource root rank
    let g (z : AnchorGeometrySample b d × (PhysicalBond d → I)) : RootedGridSample b d :=
      (z.1.1,z.1.2,forceRootCut (physicalBond root) (thresholdCuts rate z.2))
    escapingSignedPalm p rate root rank A =
      ∫⁻ z, (commonSignLaw d)[(fun bits => (g z,bits)) ⁻¹' A | (fun bits => (g z,bits)) ⁻¹' E]
        ∂(originalRoutePalm (b := b) p root).prod (latticeThresholdLaw d) := by
  intro E g
  have hE : MeasurableSet E := (rootedDoubleSourceProjection_preserves (b := b) p rate).measurable
    (measurableSet_escapingDoubleSource root rank)
  let ν := commonSignLaw d
  haveI : IsProbabilityMeasure ν := by unfold ν commonSignLaw; infer_instance
  let F (s : RootedGridSample b d) := ν[Prod.mk s ⁻¹' A | Prod.mk s ⁻¹' E]
  have hF : Measurable F := by
    have he s : F s = (ν (Prod.mk s ⁻¹' E))⁻¹ * ν (Prod.mk s ⁻¹' (E ∩ A)) :=
      cond_apply (hE.preimage (measurable_const.prodMk measurable_id)) ν _
    rw [show F = _ from funext he]
    exact (measurable_measure_prodMk_left hE).inv.mul (measurable_measure_prodMk_left (hE.inter hA))
  have hG : MeasurePreserving g _ _ := originalRoutePalm_threshold_fullGeometry (b := b) p rate hpos root rank
  change _ = ∫⁻ z, F (g z) ∂_
  rw [hG.lintegral_comp hF]
  exact escapingSignedPalm_apply_conditionalSigns p rate root rank A hA

/-- The sign section in the exact Palm disintegration is the pair of
source flags of the original infinite chart on each escaping geometry
with its two actual terminal readouts. -/
theorem escapingSignedPalm_signSection_eq_sourceFlags [NeZero b]
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (g : RootedGridSample b d) (root : State d)
    (hEscape : Nonreturning (sampleMatching g) root)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    {a c : State d} {n m : ℕ}
    (ha : terminalReadout (sampleMatching g) (infiniteKept (sampleCut g)) root = some (n,a))
    (hc : terminalReadout (sampleMatching g) (infiniteKept (sampleCut g)) (reverseState root) = some (m,c)) :
    {bits | rootedDoubleSourceProjection (g,bits) ∈ escapingDoubleSource root rank} =
    {bits | rootedOutgoingCutSource rank root (g,bits) ∧
      rootedOutgoingCutSource rank (reverseState root) (g,bits)} := by
  ext bits
  change (rootedDoubleSourceProjection (g,bits) ∈ doubleSourceEvent root rank ∧
    Nonreturning (sampleMatching g) root) ↔ _
  rw [and_iff_left hEscape]
  exact rootedDoubleSource_iff_graphSources rank hr (g,bits) boxes hex ha hc

end LorentzMirror.Homogenization
