import LorentzMirror.Homogenization.PhysicalFluxHeadToTail
import LorentzMirror.Homogenization.PositiveAnchorPhaseStationarity
import LorentzMirror.Homogenization.PhysicalFluxCurrentStationarity

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]
local instance fluxHeadReportReadoutSpace : MeasurableSpace (RootedGraphReadout d) := ⊤

/-- Read the occupied-head replacement cost from the original
observed chart and the actual physical cell anchor. -/
noncomputable def observedHeadAnchorCost (L M K h : ℝ)
    (k : Space d) (ε : ℝ) (ref : Port d) (q x : Site d) (z : RootedSignedSample b d) : ℝ≥0∞ :=
  if x ∈ rootedInfiniteCore (B := B) L M K h z then
    ENNReal.ofReal ‖chartWalkMean (reportedWalkChart (positiveObservedReport (B := B) L M K h z))
      (.inl (x,ref)) (midpointFourierPayoff k ε) -
      positiveObservedAnchorValue (B := B) L M K h (midpointFourierPayoff k ε) ref q z‖
  else 0

theorem measurable_observedHeadAnchorCost (L M K h : ℝ)
    (k : Space d) (ε : ℝ) (ref : Port d) (q x : Site d) :
    Measurable (observedHeadAnchorCost (B := B) (b := b) L M K h k ε ref q x) := by
  let f := midpointFourierPayoff k ε
  have hm : Measurable (fun g : RootedGraphReport d => chartWalkMean (reportedWalkChart g) (.inl (x,ref)) f) :=
    measurable_reportedWalkMean_from (fun _ => .inl (x,ref)) measurable_const f
  exact (((hm.comp (measurable_positiveObservedReport (B := B) L M K h)).sub
    (measurable_positiveObservedAnchorValue (B := B) L M K h f ref q)).norm.ennreal_ofReal).ite
      (measurable_fst (measurableSet_infiniteMarkedGridCore (B := B) L M K h x)) measurable_const

/-- The original occupied-head error is invariant under whole-cell
translation after removing the exact common Fourier phase. -/
theorem ae_observedHeadAnchorCost_shift (L M K h p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (rate : I) (hpos : 0 < (rate : ℝ)) (k : Space d) (ε : ℝ) (ref : Port d) (v q x : Site d) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      observedHeadAnchorCost (B := B) L M K h k ε ref (v+q) (cellOffset B v+x) z =
        observedHeadAnchorCost (B := B) L M K h k ε ref q x (shiftPositiveObserved (B := B) v z) := by
  let T := shiftPositiveObserved (B := B) (b := b) v
  let ν := positiveObservedLaw b d p rate rank
  let f := midpointFourierPayoff k ε
  let c := positiveAnchorShiftPhase B k ε v
  let s := cellOffset B v
  have hT : MeasurePreserving T ν ν := shiftPositiveObserved_preserves p rate hpos hb v rank hr
  have hE := ae_positiveObservedReport_chart (B := B) L M K h p rate hpos rank hb ref
  filter_upwards [hE,hT.quasiMeasurePreserving.ae hE,
    ae_rootedInfiniteCore_shiftPositiveObserved (B := B) L M K h p rate hpos rank hr hb v,
    ae_positiveObservedChart_shift (B := B) L M K h p rate hb rank,
    ae_positiveObservedAnchorValue_phase_shift (B := B) L M K h p rate hpos hb rank hr v k ε ref]
    with z hreport hreport' hcore hchart hanchor
  have hcore' : x ∈ rootedInfiniteCore (B := B) L M K h (T z) ↔
      s+x ∈ rootedInfiniteCore (B := B) L M K h z := by rw [hcore]; rfl
  have hp : f ∘ shiftState s = fun t => c * f t :=
    funext (midpointFourierPayoff_shift k ε s)
  have hhead := chartWalkMean_shift (positiveObservedChart (B := B) L M K h z)
    (positiveObservedChart (B := B) L M K h (T z)) s
    (hchart v).1 (hchart v).2 f (fun t => (norm_midpointFourierPayoff k ε t).le) (.inl (x,ref))
  rw [hp,chartWalkMean_phase] at hhead
  unfold observedHeadAnchorCost
  change (if s+x ∈ rootedInfiniteCore (B := B) L M K h z then _ else 0) =
    if x ∈ rootedInfiniteCore (B := B) L M K h (T z) then _ else 0
  rw [hcore']
  split
  · rw [hreport,hreport',hanchor q]
    change ENNReal.ofReal ‖chartWalkMean (positiveObservedChart (B := B) L M K h z)
      (shiftDart s (.inl (x,ref))) f - c*positiveObservedAnchorValue (B := B) L M K h f ref q (T z)‖ = _
    rw [← hhead,← mul_sub,norm_mul,norm_positiveAnchorShiftPhase,one_mul]
  · rfl

/-- Pull back the observed head cost to the exact rooted physical
head value, including the same occupied-core event. -/
theorem ae_observedHeadAnchorCost_pullback (L M K h p : ℝ)
    (rank : State d → ℕ) (hb : 1 < b)
    (rate : I) (hpos : 0 < (rate : ℝ)) (k : Space d) (ε : ℝ) (ref : Port d) (q x : Site d) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      observedHeadAnchorCost (B := B) L M K h k ε ref q x (observePositiveSigns rank z) =
        {w | x ∈ rootedInfiniteCore (B := B) L M K h w}.indicator (fun w =>
          ENNReal.ofReal ‖chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank w)
            (midpointFourierPayoff k ε) (.inl (x,ref)) -
            spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref q w‖) z := by
  have ho := observePositiveSigns_preserves (b := b) p rate rank
  have hreport := ho.quasiMeasurePreserving.ae
    (ae_positiveObservedReport_chart (B := B) L M K h p rate hpos rank hb ref)
  filter_upwards [hreport,ae_positiveObservedChart_eq_rooted (B := B) L M K h p rate hb hpos rank,
    ae_positiveObservedAnchorValue_eq_spatialAnchorValue (B := B) L M K h (midpointFourierPayoff k ε)
      ref p rate hpos hb rank] with z hc he ha
  unfold observedHeadAnchorCost
  rw [hc,he,ha q]
  rfl

/-- The true head-to-tail anchor mean error is exactly independent
of the departure cell. Thus a single bounded candidate window
controls the entire normalized physical spatial sum. -/
theorem rootedHeadAnchorCost_translate_lintegral_eq (L M K h p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (rate : I) (hpos : 0 < (rate : ℝ)) (k : Space d) (ε : ℝ) (ref : Port d) (v q x : Site d) :
    let μ := rootedSignedLaw b d p rate
    let f := midpointFourierPayoff k ε
    let F (q' x' : Site d) (z : RootedSignedSample b d) :=
      ENNReal.ofReal ‖chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z)
        f (.inl (x',ref)) - spatialAnchorValue (B := B) L M K h rank f ref q' z‖
    (∫⁻ z in {w | cellOffset B v+x ∈ rootedInfiniteCore (B := B) L M K h w},
      F (v+q) (cellOffset B v+x) z ∂μ) =
      ∫⁻ z in {w | x ∈ rootedInfiniteCore (B := B) L M K h w}, F q x z ∂μ := by
  intro μ f F
  let ν := positiveObservedLaw b d p rate rank
  let G := observedHeadAnchorCost (B := B) (b := b) L M K h k ε ref
  have hG (q' x' : Site d) : Measurable (G q' x') := measurable_observedHeadAnchorCost L M K h k ε ref q' x'
  have ho : MeasurePreserving (observePositiveSigns rank) μ ν := observePositiveSigns_preserves p rate rank
  have hT : MeasurePreserving (shiftPositiveObserved (B := B) v) ν ν :=
    shiftPositiveObserved_preserves p rate hpos hb v rank hr
  have hread (q' x' : Site d) :
      (∫⁻ z in {w | x' ∈ rootedInfiniteCore (B := B) L M K h w}, F q' x' z ∂μ) =
        ∫⁻ z, G q' x' z ∂ν := by
    have hS : MeasurableSet {w : RootedSignedSample b d | x' ∈ rootedInfiniteCore (B := B) L M K h w} :=
      measurable_fst (measurableSet_infiniteMarkedGridCore (B := B) L M K h x')
    rw [← lintegral_indicator hS (F q' x'),← ho.lintegral_comp (hG q' x')]
    have he : (fun z => G q' x' (observePositiveSigns rank z)) =ᵐ[μ]
        ({w | x' ∈ rootedInfiniteCore (B := B) L M K h w}.indicator (F q' x')) :=
      ae_observedHeadAnchorCost_pullback (B := B) L M K h p rank hb rate hpos k ε ref q' x'
    exact lintegral_congr_ae he.symm
  rw [hread,hread,← hT.lintegral_comp (hG q x)]
  exact lintegral_congr_ae (ae_observedHeadAnchorCost_shift (B := B) L M K h p rank hr hb
    rate hpos k ε ref v q x)


/-- A bounded head-selected coefficient has a uniform actual
head-to-departure-anchor error over every translated cell. The
uniform envelope is the sum over the one fixed physical head window. -/
theorem rootedSelectedHeadAnchor_uniform_lintegral_le
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (rate : I) (hpos : 0 < (rate : ℝ)) (k : Space d) (ε : ℝ) (ref : Port d)
    (q : Site d) (S : Finset (Site d)) (C : ℝ)
    (F V : RootedSignedSample b d → ℂ) (hF : ∀ z, ‖F z‖ ≤ C)
    (hsel : ∀ᵐ z ∂rootedSignedLaw b d p rate, F z ≠ 0 → ∃ x ∈ S,
      cellOffset B q+x ∈ rootedInfiniteCore (B := B) L M K h z ∧
        V z = chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z)
          (midpointFourierPayoff k ε) (.inl (cellOffset B q+x,ref))) :
    let μ := rootedSignedLaw b d p rate
    let f := midpointFourierPayoff k ε
    let U := spatialAnchorValue (B := B) L M K h rank f ref
    (∫⁻ z, ENNReal.ofReal ‖F z * (V z-U q z)‖ ∂μ) ≤
      ENNReal.ofReal C * ∑ x ∈ S, ∫⁻ z in {w | x ∈ rootedInfiniteCore (B := B) L M K h w},
        ENNReal.ofReal ‖chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z)
          f (.inl (x,ref)) - U 0 z‖ ∂μ := by
  intro μ f U
  let T (x : Site d) := {z : RootedSignedSample b d | cellOffset B q+x ∈ rootedInfiniteCore (B := B) L M K h z}
  let G (x : Site d) (z : RootedSignedSample b d) :=
    ENNReal.ofReal ‖chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z)
      f (.inl (cellOffset B q+x,ref)) - U q z‖
  have hT (x : Site d) : MeasurableSet (T x) :=
    measurable_fst (measurableSet_infiniteMarkedGridCore (B := B) L M K h _)
  have hG (x : Site d) : Measurable (G x) := by
    have hm : Measurable (fun z : RootedSignedSample b d =>
        chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f (.inl (cellOffset B q+x,ref))) := by
      have he (z : RootedSignedSample b d) :
          chartGroundedWalkMean (reportedWalkChart (rootedGraphReport (B := B) L M K h rank z)) f
            (.inl (cellOffset B q+x,ref)) =
          chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f
            (.inl (cellOffset B q+x,ref)) :=
        congrArg (fun A => chartGroundedWalkMean A f (.inl (cellOffset B q+x,ref)))
          (reportedWalkChart_eq_rootedInfiniteChart (B := B) L M K h rank z ref)
      simp_rw [← he]
      exact (measurable_reportedGroundedWalkMean f (.inl (cellOffset B q+x,ref))).comp
        (measurable_rootedGraphReport (B := B) L M K h rank)
    exact (hm.sub (measurable_spatialAnchorValue (B := B) L M K h rank f ref q)).norm.ennreal_ofReal
  have hm (x : Site d) : Measurable ((T x).indicator (G x)) := (hG x).indicator (hT x)
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal C * ∑ x ∈ S, (T x).indicator (G x) z ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hsel] with z hz
      change ENNReal.ofReal ‖F z * (V z-U q z)‖ ≤ ENNReal.ofReal C * ∑ x ∈ S, (T x).indicator (G x) z
      by_cases h0 : F z = 0
      · simp [h0]
      · obtain ⟨x,hx,ht,he⟩ := hz h0
        rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _),he]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hF z)) ?_
        have ht' : z ∈ T x := ht
        exact (le_of_eq (Set.indicator_of_mem ht' (G x)).symm).trans (Finset.single_le_sum
          (f := fun y => (T y).indicator (G y) z) (fun _ _ => zero_le) hx)
    _ = _ := by
      rw [lintegral_const_mul _ (Finset.measurable_sum S fun x _ => hm x),
        lintegral_finsetSum _ (fun x _ => hm x)]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      rw [lintegral_indicator (hT x) (G x)]
      have he := rootedHeadAnchorCost_translate_lintegral_eq (B := B) L M K h p rank hr hb rate
        hpos k ε ref q 0 x
      simpa only [add_zero] using he


/-- The total compact bounded-head replacement error vanishes after
the physical normalization. The number of departure cells may grow
as ε⁻ᵈ. Every head choice uses the same finite relative window. -/
theorem rootedSelectedHeadAnchor_normalized_tendsto_zero {n : ℕ}
    (L K M : ℕ) (h p : ℝ) (rank : State (n+3) → ℕ)
    (hi : Function.Injective rank) (hb : 3 ≤ b)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hrate : ∀ j, (rates j : ℝ) = (ε j)^2)
    (hlim : Tendsto ε atTop (𝓝 0)) (k : Space (n+3)) (ref : Port (n+3))
    (S : Finset (Site (n+3))) (T : ℕ → Finset (Site (n+3))) (C : ℝ) (V : ℝ≥0∞) (hV : V ≠ ∞)
    (hT : ∀ j, (ENNReal.ofReal (ε j))^(n+3) * ((T j).card : ℝ≥0∞) ≤ V)
    (F Y : ℕ → Site (n+3) → RootedSignedSample b (n+3) → ℂ)
    (hF : ∀ j q z, ‖F j q z‖ ≤ C)
    (hmF : ∀ j q, Measurable (F j q)) (hmY : ∀ j q, Measurable (Y j q))
    (hsel : ∀ j q, ∀ᵐ z ∂rootedSignedLaw b (n+3) p (rates j), F j q z ≠ 0 → ∃ x ∈ S,
      cellOffset B q+x ∈ rootedInfiniteCore (B := B) L M K h z ∧
        Y j q z = chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z)
          (midpointFourierPayoff k (ε j)) (.inl (cellOffset B q+x,ref))) :
    let U j := spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k (ε j)) ref
    Tendsto (fun j => ∫⁻ z, (ENNReal.ofReal (ε j))^(n+3) *
      ∑ q ∈ T j, ENNReal.ofReal ‖F j q z * (Y j q z-U j q z)‖
      ∂rootedSignedLaw b (n+3) p (rates j)) atTop (𝓝 0) := by
  intro U
  let μ j := rootedSignedLaw b (n+3) p (rates j)
  let H (j : ℕ) (x : Site (n+3)) (z : RootedSignedSample b (n+3)) :=
    ENNReal.ofReal ‖chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z)
      (midpointFourierPayoff k (ε j)) (.inl (x,ref)) - U j 0 z‖
  let A j := ∑ x ∈ S, ∫⁻ z in {w | x ∈ rootedInfiniteCore (B := B) L M K h w}, H j x z ∂μ j
  have hA : Tendsto A atTop (𝓝 0) := by
    have ht (x : Site (n+3)) : Tendsto (fun j => ∫⁻ z in {w | x ∈ rootedInfiniteCore (B := B) L M K h w},
        H j x z ∂μ j) atTop (𝓝 0) :=
      physicalFlux_actualHead_tailAnchor_lintegral_tendsto_zero (B := B) hb L K M h p hcap hsize hpos
        r hr hw rank hi rates ε hε hrate hlim k ref 0 x
    simpa only [A,Finset.sum_const_zero] using tendsto_finsetSum S (fun x _ => ht x)
  have hVA : V * ENNReal.ofReal C ≠ ∞ := ENNReal.mul_ne_top hV ENNReal.ofReal_ne_top
  have hlimA : Tendsto (fun j => (V * ENNReal.ofReal C) * A j) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using ((ENNReal.continuous_const_mul hVA).tendsto 0).comp hA
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimA
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun j => ?_)
  let G (q : Site (n+3)) (z : RootedSignedSample b (n+3)) := ENNReal.ofReal ‖F j q z * (Y j q z-U j q z)‖
  have hm (q : Site (n+3)) : Measurable (G q) := by
    have hu : Measurable (U j q) :=
      measurable_spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k (ε j)) ref q
    exact ((hmF j q).mul ((hmY j q).sub hu)).norm.ennreal_ofReal
  have hp : 0 < (rates j : ℝ) := by rw [hrate]; exact pow_pos (hε j) 2
  have hh (q : Site (n+3)) : (∫⁻ z, G q z ∂μ j) ≤ ENNReal.ofReal C * A j :=
    rootedSelectedHeadAnchor_uniform_lintegral_le (B := B) L M K h p rank hi (by omega)
      (rates j) hp k (ε j) ref q S C (F j q) (Y j q) (hF j q) (hsel j q)
  change (∫⁻ z, (ENNReal.ofReal (ε j))^(n+3) * ∑ q ∈ T j, G q z ∂μ j) ≤ _
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun q _ => hm q),
    lintegral_finsetSum _ (fun q _ => hm q)]
  calc
    _ ≤ (ENNReal.ofReal (ε j))^(n+3) * ∑ _q ∈ T j, ENNReal.ofReal C * A j :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun q _ => hh q)
    _ = ((ENNReal.ofReal (ε j))^(n+3) * ((T j).card : ℝ≥0∞)) * ENNReal.ofReal C * A j := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' (hT j) le_rfl) le_rfl


end LorentzMirror.Homogenization
