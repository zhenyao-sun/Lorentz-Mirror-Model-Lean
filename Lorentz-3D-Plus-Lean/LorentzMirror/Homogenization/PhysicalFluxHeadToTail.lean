import LorentzMirror.Homogenization.PhysicalFluxHeadReplacement
import LorentzMirror.Homogenization.PhysicalFluxAnchorOffset

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention LorentzMirror.Moments.CutVolume

variable {n b B : ℕ} [NeZero b] [NeZero B]

/-- A fixed physical head candidate can use the anchor in the departure
cell in the Hessian pairing. The integral is restricted to actual
positive-rate occupancy, so frozen-core failures are charged to the
original disagreement event. -/
theorem physicalFlux_actualHead_tailAnchor_lintegral_tendsto_zero
    (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r)
    (rank : State (n+3) → ℕ) (hi : Function.Injective rank) (rates : ℕ → I)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hrate : ∀ j, (rates j : ℝ) = (ε j)^2)
    (hlim : Tendsto ε atTop (𝓝 0)) (k : Space (n+3)) (ref : Port (n+3))
    (q x : Site (n+3)) :
    let E := {z : RootedSignedSample b (n+3) | x ∈ rootedInfiniteCore (B := B) L M K h z}
    let u (j : ℕ) (z : RootedSignedSample b (n+3)) := chartGroundedWalkMean
      (rootedInfiniteChart (B := B) L M K h rank z) (midpointFourierPayoff k (ε j)) (.inl (x,ref))
    let U (j : ℕ) := spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k (ε j)) ref q
    Tendsto (fun j => ∫⁻ z in E, ENNReal.ofReal ‖u j z-U j z‖
      ∂rootedSignedLaw b (n+3) p (rates j)) atTop (𝓝 0) := by
  intro E u U
  let μ (j : ℕ) := rootedSignedLaw b (n+3) p (rates j)
  let q' := gridCellIndex B x
  let V (j : ℕ) := spatialAnchorValue (B := B) (b := b) L M K h rank (midpointFourierPayoff k (ε j)) ref q'
  have hcell : x ∈ cellSites (gridCellCorner B q') B :=
    Finset.mem_image.mpr ⟨walkWithinCell B x, Finset.mem_univ _, walkCellSite_reconstruct x⟩
  have hv : Tendsto (fun j => ∫⁻ z in E, ENNReal.ofReal ‖u j z-V j z‖ ∂μ j) atTop (𝓝 0) :=
    physicalFlux_actualHead_anchor_lintegral_tendsto_zero (B := B) hb L M K h p hcap hsize hpos
      rank hi rates ε hε hrate hlim k ref q' x rfl hcell
  obtain ⟨C,hC,hshift⟩ := exists_positiveAnchorOffset_mean_le (B := B) hb L K M h p
    hcap hsize hpos r hr hw (q' - q)
  have hw' (j : ℕ) : (∫⁻ z, ENNReal.ofReal ‖V j z-U j z‖ ∂μ j) ≤ ENNReal.ofReal (ε j) * C := by
    have hh := hshift (rates j) (ε j) (hε j) (hrate j) k rank hi ref q
    dsimp only at hh
    rw [show q + (q' - q) = q' by abel] at hh
    refine le_trans (le_of_eq (lintegral_congr fun z => congrArg ENNReal.ofReal (norm_sub_rev _ _))) hh
  have hcont : Tendsto (fun j => ENNReal.ofReal (ε j) * C) atTop (𝓝 0) := by
    have hf : Tendsto (ENNReal.ofReal ∘ ε) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def,zero_mul] using
      ((ENNReal.continuous_mul_const hC.ne).tendsto 0).comp hf
  have hm (j : ℕ) : Measurable (fun z => ENNReal.ofReal ‖V j z-U j z‖) := by
    apply Measurable.ennreal_ofReal
    exact ((measurable_spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k (ε j)) ref q').sub
      (measurable_spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k (ε j)) ref q)).norm
  have hle (j : ℕ) : (∫⁻ z in E, ENNReal.ofReal ‖u j z-U j z‖ ∂μ j) ≤
      (∫⁻ z in E, ENNReal.ofReal ‖u j z-V j z‖ ∂μ j) + ENNReal.ofReal (ε j) * C := calc
    _ ≤ ∫⁻ z in E, ENNReal.ofReal ‖V j z-U j z‖ + ENNReal.ofReal ‖u j z-V j z‖ ∂μ j := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal ‖u j z-U j z‖ ≤
        ENNReal.ofReal ‖V j z-U j z‖ + ENNReal.ofReal ‖u j z-V j z‖
      rw [add_comm,← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_add_norm_sub _ (V j z) _)
    _ ≤ _ := by
      rw [lintegral_add_left (hm j),add_comm]
      exact add_le_add_right ((lintegral_mono_set (Set.subset_univ E)).trans
        (by simpa only [Measure.restrict_univ] using hw' j)) _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hv.add hcont)
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall hle)

/-- A bounded coefficient supported on a finite choice of occupied
physical heads may use the departure anchor. The selection may
depend on the whole environment and cut configuration. -/
theorem physicalFlux_boundedHead_tailAnchor_tendsto_zero
    (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r)
    (rank : State (n+3) → ℕ) (hi : Function.Injective rank) (rates : ℕ → I)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hrate : ∀ j, (rates j : ℝ) = (ε j)^2)
    (hlim : Tendsto ε atTop (𝓝 0)) (k : Space (n+3)) (ref : Port (n+3))
    (q : Site (n+3)) (S : Finset (Site (n+3)))
    (F V : ℕ → RootedSignedSample b (n+3) → ℂ) (C : ℝ) (hC : ∀ j z, ‖F j z‖ ≤ C)
    (hsel : ∀ j, ∀ᵐ z ∂rootedSignedLaw b (n+3) p (rates j),
      F j z ≠ 0 → ∃ x ∈ S, x ∈ rootedInfiniteCore (B := B) L M K h z ∧
      V j z = chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z)
        (midpointFourierPayoff k (ε j)) (.inl (x,ref))) :
    let U (j : ℕ) := spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k (ε j)) ref q
    Tendsto (fun j => ∫⁻ z, ENNReal.ofReal ‖F j z * (V j z-U j z)‖
      ∂rootedSignedLaw b (n+3) p (rates j)) atTop (𝓝 0) := by
  intro U
  let μ j := rootedSignedLaw b (n+3) p (rates j)
  let E (x : Site (n+3)) := {z : RootedSignedSample b (n+3) | x ∈ rootedInfiniteCore (B := B) L M K h z}
  let G (j : ℕ) (x : Site (n+3)) (z : RootedSignedSample b (n+3)) :=
    ENNReal.ofReal ‖chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z)
      (midpointFourierPayoff k (ε j)) (.inl (x,ref)) - U j z‖
  have hE (x : Site (n+3)) : MeasurableSet (E x) :=
    measurable_fst (measurableSet_infiniteMarkedGridCore (B := B) L M K h x)
  have hG (j : ℕ) (x : Site (n+3)) : Measurable (G j x) := by
    let f := midpointFourierPayoff k (ε j)
    have hm : Measurable (fun z : RootedSignedSample b (n+3) =>
        chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f (.inl (x,ref))) := by
      have he (z : RootedSignedSample b (n+3)) :
          chartGroundedWalkMean (reportedWalkChart (rootedGraphReport (B := B) L M K h rank z)) f (.inl (x,ref)) =
            chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f (.inl (x,ref)) :=
        congrArg (fun A => chartGroundedWalkMean A f (.inl (x,ref)))
          (reportedWalkChart_eq_rootedInfiniteChart (B := B) L M K h rank z ref)
      simp_rw [← he]
      exact (measurable_reportedGroundedWalkMean f (.inl (x,ref))).comp
        (measurable_rootedGraphReport (B := B) L M K h rank)
    exact (hm.sub (measurable_spatialAnchorValue (B := B) L M K h rank
      (midpointFourierPayoff k (ε j)) ref q)).norm.ennreal_ofReal
  have h₀ (x : Site (n+3)) : Tendsto (fun j => ∫⁻ z in E x, G j x z ∂μ j) atTop (𝓝 0) :=
    physicalFlux_actualHead_tailAnchor_lintegral_tendsto_zero (B := B) hb L K M h p hcap hsize
      hpos r hr hw rank hi rates ε hε hrate hlim k ref q x
  have hsum : Tendsto (fun j => ∑ x ∈ S, ∫⁻ z in E x, G j x z ∂μ j) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum S (fun x _ => h₀ x)
  have hlim' : Tendsto (fun j => ENNReal.ofReal C * ∑ x ∈ S, ∫⁻ z in E x, G j x z ∂μ j)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto 0).comp hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun j => ?_)
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal C * ∑ x ∈ S, (E x).indicator (G j x) z ∂μ j := by
      apply lintegral_mono_ae
      filter_upwards [hsel j] with z hs
      change ENNReal.ofReal ‖F j z * (V j z-U j z)‖ ≤
        ENNReal.ofReal C * ∑ x ∈ S, (E x).indicator (G j x) z
      by_cases hz : F j z = 0
      · simp [hz]
      · obtain ⟨x,hx,hEx,hV⟩ := hs hz
        rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _),hV]
        apply mul_le_mul' (ENNReal.ofReal_le_ofReal (hC j z))
        have hzE : z ∈ E x := hEx
        exact (le_of_eq (Set.indicator_of_mem hzE (G j x)).symm).trans
          (Finset.single_le_sum (f := fun y => (E y).indicator (G j y) z) (fun _ _ => zero_le) hx)
    _ = _ := by
      have hm (x : Site (n+3)) : Measurable ((E x).indicator (G j x)) :=
        (hG j x).indicator (hE x)
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun x _ => hm x),
        lintegral_finsetSum _ (fun x _ => hm x)]
      congr 1
      exact Finset.sum_congr rfl fun x _ => lintegral_indicator (hE x) (G j x)


end LorentzMirror.Homogenization
