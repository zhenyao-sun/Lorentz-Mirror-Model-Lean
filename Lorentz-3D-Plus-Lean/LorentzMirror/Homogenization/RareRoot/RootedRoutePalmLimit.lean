import LorentzMirror.Homogenization.RareRoot.RootedRouteFiniteLimit
import LorentzMirror.Homogenization.RareRoot.DyadicPhysicalCutCap
import LorentzMirror.Homogenization.RareRoot.SelectedRouteAlmostSure

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- On the actual positive-rate Palm law, every original core point
is still present in the infinite cut chart. -/
theorem escapingSignedPalm_ae_oldCore (L M K h : ℝ) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (a : State d) (rank : State d → ℕ) :
    ∀ᵐ z ∂escapingSignedPalm (b := b) p rate a rank,
      ∀ x ∈ zeroCutMarkedGridCore (B := B) L M K h (sampleMark z.1) (sampleMatching z.1)
        (sampleDigits z.1), x ∈ rootedInfiniteCore (B := B) L M K h z := by
  let γ := gridDigitLaw b d
  let _ : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  have hD : MeasurePreserving (fun z : RootedSignedSample b d => z.1.1) (rootedSignedLaw b d p rate) γ :=
    measurePreserving_fst.comp measurePreserving_fst
  have hproj : MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d)
      (rootedSignedLaw b d p rate) (γ.prod (markedCutSampleLaw d p rate)) := measurePreserving_fst
  apply ProbabilityTheory.cond_absolutelyContinuous.ae_le
  filter_upwards [hD.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B)),
    hproj.quasiMeasurePreserving.ae (markedGridCore_eventually_joint_ae (B := B) L M K h hb p rate hpos)]
    with z hex hcore x hx
  have hh : ∀ᶠ n : ℕ in atTop, x ∈ rootedInfiniteCore (B := B) L M K h z := by
    filter_upwards [hex x,hcore x] with n hn hstable
    exact hstable.mp (zeroCutMarkedGridCore_mem_finite_of_mem_box (NeZero.pos b) L M K h _ _ _ _ _ x hx hn)
  exact hh.exists.choose_spec

theorem escapingSignedPalm_ae_route_variation_le_liminf (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (ref : Port d)
    (r : PositiveRootSlot d) (hθ : environmentLaw d p {ω | Nonreturning ω r.state} ≠ 0) (hrCell : r.1 ∈ CutVolume.cellSites 0 B) (scale H : ℕ) (hscale : 0 < scale)
    (G : Set (RootedSignedSample b d))
    (hfit : ∀ z ∈ G, rootedDyadicRouteGood (B := B) L M K h scale z)
    (hcap : ∀ z ∈ G, (groundedCoarseCutSlots B scale (sampleCut z.1)).card ≤ H) :
    let R := groundedComparisonRadius B scale
    let corner : Site d := fun _ => -(R : ℤ)
    let S := exclusionCubeEdges 0 (2*scale)
    ∀ᵐ z ∂escapingSignedPalm (b := b) p rate r.state rank,
    (if z ∈ G then ENNReal.ofReal (exclusionCubeVariation
      (fun q => rootedAnchorWalkValue (B := B) L M K h rank f ref q z) 0 (2*scale)) else 0) ≤
      liminf (fun n => (ENNReal.ofReal
        (rootedFiniteGroundedChargeAt (B := B) L M K h rank hr n f r R H z)) ^ (1/2 : ℝ) *
        (originalWindowLoadSq (B := B) L M K h corner (2*R+1) S z) ^ (1/2 : ℝ)) atTop := by
  intro R corner S
  let γ := gridDigitLaw b d
  let ν := markedEnvironmentLaw d p
  let _ : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hD : MeasurePreserving (fun z : RootedSignedSample b d => z.1.1) (rootedSignedLaw b d p rate) γ :=
    measurePreserving_fst.comp measurePreserving_fst
  have hBlankOriginal : ∀ᵐ z ∂originalRoutePalm (b := b) p r.state,
      ∀ x, (z.2 x).1 = false → (z.2 x).2 = Matching.straight d :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le
      ((measurePreserving_snd (μ := γ) (ν := ν)).quasiMeasurePreserving.ae
        (markedEnvironmentLaw_ae_blank_straight d p))
  have hBlank : ∀ᵐ z ∂escapingSignedPalm (b := b) p rate r.state rank,
      ∀ x, sampleMark z.1 x = false → sampleMatching z.1 x = Matching.straight d :=
    (rootedEscapingDoubleSource_originalRoutePalm_preserving (b := b) p rate hpos
      r.state rank hθ).quasiMeasurePreserving.ae hBlankOriginal
  filter_upwards [hBlank,
    ProbabilityTheory.cond_absolutelyContinuous.ae_le
      (hD.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))),
    escapingSignedPalm_ae_oldCore (B := B) L M K h hb p rate hpos r.state rank,
    ProbabilityTheory.cond_absolutelyContinuous.ae_le
      (ae_rootedGroundedFiniteValue_tendsto (B := B) L M K h rank hr hb p rate hpos f hf),
    ProbabilityTheory.cond_absolutelyContinuous.ae_le
      (ae_rootedOutgoingCutSource_eventually_finiteArrow (B := B) L M K h rank hr hb p rate hpos),
    escapingSignedPalm_ae_graphSources (B := B) rank hr hb p rate r.state] with z hblank hex hcore hv hs hsource
  by_cases hz : z ∈ G
  · rw [ite_eq_left hz]
    apply rootedDyadicVariation_le_liminf_charge L M K h rank hr f hf ref r hrCell scale H z
      (hfit z hz) hblank hex
    · intro a m x ha
      have hx := hcore x ((zeroCutAnchor_some_retained L M K h (sampleMark z.1) (sampleMatching z.1)
        (sampleDigits z.1) a m x ha).2 |> fun hc =>
          zeroCutAnchorCandidates_subset_core L M K h (sampleMark z.1) (sampleMatching z.1)
            (sampleDigits z.1) (NeZero.pos b) a m
            (zeroCutAnchor_some_retained L M K h (sampleMark z.1) (sampleMatching z.1)
              (sampleDigits z.1) a m x ha).1 hc)
      exact hv (.inl (x,ref)) fun t ht => (congrArg Prod.fst (Sum.inl.inj ht)) ▸ hx
    · have hcount := (groundedPhysicalCutCount_le_coarse r.1 scale hscale hrCell (sampleCut z.1)).trans (hcap z hz)
      filter_upwards [finiteRootCutCount_eventually_eq (sampleCut z.1) (digitRootBox B (sampleDigits z.1))
          hex r.1 (R+R),hs r.state hsource.1,hs (reverseState r.state) hsource.2] with n hn h₁ h₂
      let V := rootedCurrentVolume (B := B) n z
      let C := rootedCurrentCore (B := B) L M K h n z
      let s := rootedCurrentSigns (B := B) rank hr n z
      refine ⟨(finiteDoubleSource_iff_named_arrows V (sampleMatching z.1) C s r).mpr ?_,hn ▸ hcount⟩
      exact ⟨hsource.1.1,h₁,h₂⟩
  · rw [ite_eq_right hz]
    exact bot_le

end LorentzMirror.Homogenization
