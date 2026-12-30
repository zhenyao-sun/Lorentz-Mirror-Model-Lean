import LorentzMirror.Homogenization.PositiveAnchorWindowMean
import LorentzMirror.Homogenization.PositiveNeighborAnchorExpense

open Filter MeasureTheory Set
open scoped Classical ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume

variable {n b B : ℕ} [NeZero b] [NeZero B]

/-- A genuine covered core head has an ordinary-law comparison to
its actual cell anchor. The same argument applies to a fixed
candidate before it is selected by a bounded flux coefficient. -/
theorem physicalFlux_occupiedHead_anchor_lintegral_le
    (hb : 3 ≤ b) (L M K h p : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank) (rate : I)
    (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space (n+3))
    (ref : Port (n+3)) (q x : Site (n+3)) (hx : gridCellIndex B x = q)
    (hcell : x ∈ cellSites (gridCellCorner B q) B) :
    let μ := rootedSignedLaw b (n+3) p rate
    let E := {z : RootedSignedSample b (n+3) |
      x ∈ zeroSampleCore (B := B) L M K h (z.1.1,z.1.2.1)}
    let u (z : RootedSignedSample b (n+3)) := chartGroundedWalkMean
      (rootedInfiniteChart (B := B) L M K h rank z) (midpointFourierPayoff k ε) (.inl (x,ref))
    let U := spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref q
    (∫⁻ z in E, ENNReal.ofReal ‖u z-U z‖ ∂μ) ≤
      2 * ENNReal.ofReal ε * ((((3^(n+3) * B^(n+3) : ℕ) : ℝ≥0∞)^2 *
        (Fintype.card (Port (n+3)) : ℝ≥0∞) *
          (ENNReal.ofReal ((B : ℝ)^(n+3) * (4 * ((n+3 : ℕ) : ℝ)) + 1)) ^ (1/2 : ℝ) *
          (μ E)^(1/2 : ℝ))) +
      2 * ((anchorWindowSites B q 1).card : ℝ≥0∞) * (n+3 : ℕ) * ENNReal.ofReal (ε^2) := by
  intro μ E u U
  let γ := gridDigitLaw b (n+3)
  let η := markedEnvironmentLaw (n+3) p
  let g (z : RootedSignedSample b (n+3)) : AnchorGeometrySample b (n+3) := (z.1.1,z.1.2.1)
  haveI : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  haveI : IsProbabilityMeasure η := by unfold η markedEnvironmentLaw; infer_instance
  haveI : IsProbabilityMeasure (commonSignLaw (n+3)) := by unfold commonSignLaw; infer_instance
  have hg : MeasurePreserving g μ (γ.prod η) :=
    ((MeasurePreserving.id γ).prod
      (measurePreserving_fst (μ := η) (ν := latticeCutLaw (n+3) rate))).comp
        (measurePreserving_fst (μ := γ.prod (markedCutSampleLaw (n+3) p rate)) (ν := commonSignLaw (n+3)))
  have hE : MeasurableSet E := hg.measurable (measurableSet_zeroSampleCore (B := B) L M K h x)
  have hbox := hg.quasiMeasurePreserving.ae ((Measure.quasiMeasurePreserving_fst (μ := γ) (ν := η)).ae
    (digitRootBox_exhausts_ae (B := B) (d := n+3) (by omega : 1 < b) (NeZero.pos B)))
  have hstraight := hg.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := γ) (ν := η)).ae (markedEnvironment_blank_ae (n+3) p))
  have hroute : ∀ᵐ z ∂μ.restrict E, ∃ a w,
      zeroCutAnchor (B := B) L M K h (sampleMark z.1) (sampleMatching z.1)
        (sampleDigits z.1) q = some (0,a) ∧
        originalRouteEligible (B := B) L M K h (g z) q 1 x a w := by
    filter_upwards [ae_restrict_of_ae hbox,ae_restrict_of_ae hstraight,ae_restrict_mem hE]
      with z hz hs he
    have he' : x ∈ zeroSampleCore (B := B) L M K h (g z) := he
    rw [zeroSampleCore_eq_of_exhaustion L M K h (g z) hz] at he'
    exact originalWithinCellAnchorRoute_exists hb L M K h hcap hsize hpos (g z) q x hx hcell hz hs he'
  let y (z : RootedSignedSample b (n+3)) :=
    ((zeroCutAnchor (B := B) L M K h (sampleMark z.1) (sampleMatching z.1) (sampleDigits z.1) q).getD
      (0,0)).2
  have hw : ∀ᵐ z ∂μ.restrict E, ∃ w,
      originalRouteEligible (B := B) L M K h (g z) q 1 x (y z) w := by
    filter_upwards [hroute] with z ⟨a,w,ha,hw⟩
    exact ⟨w,by simpa only [y,ha,Option.getD_some] using hw⟩
  let u' (z : RootedSignedSample b (n+3)) (a : Site (n+3)) := chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z)
    (midpointFourierPayoff k ε) (.inl (a,ref))
  have hread : ∀ᵐ z ∂μ.restrict E, U z = u' z (y z) := by
    filter_upwards [hroute] with z ⟨a,w,ha,hw⟩
    have he := spatialAnchorValue_some L M K h rank (midpointFourierPayoff k ε) ref q a z 0 ha
    simpa only [y,ha,Option.getD_some] using he
  calc
    _ = ∫⁻ z in E, ENNReal.ofReal ‖u' z x - u' z (y z)‖ ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hread] with z hz
      rw [hz] <;> rfl
    _ ≤ _ := by
      simpa only [Nat.mul_one,one_mul] using lintegral_originalRoute_grounded_window_le (B := B)
        L M K h rank hr (by omega : 1 < b) p rate ε hε hrate k ref q 1 E (fun _ => x) y hw

end LorentzMirror.Homogenization
