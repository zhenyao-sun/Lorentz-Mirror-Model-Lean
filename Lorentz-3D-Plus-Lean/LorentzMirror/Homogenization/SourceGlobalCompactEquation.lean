import LorentzMirror.Homogenization.SourceMassiveWindowExtraction
import LorentzMirror.Homogenization.SourceWeightedCompactPairing
import LorentzMirror.Homogenization.SpatialAnchorWeakLimit

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical NNReal ENNReal ContDiff Topology BigOperators

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero B] [NeZero b]

/-- A single global weighted cluster solves the same compact tested
massive equation. A compact test uses a further local extraction, whose
scalar pairings agree with the chosen global cluster. -/
theorem sourceGlobalCompactEquation_of_windows (L M K h p mass : ℝ) (rank : State d → ℕ)
    (Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d)
    (hWindow : SourceMassiveWindows (B := B) (b := b) L M K h p mass rank Q)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hle : ∀ j, ε j ≤ 1) (hlim : Tendsto ε atTop (𝓝 0))
    (k : Space d) (ref : Port d) (Z : ℕ → RootedSignedSample b d → ℂ)
    (hZ : ∀ j, Measurable (Z j)) (hZ₁ : ∀ j z, ‖Z j z‖ ≤ 1) :
    let μr j := rootedSignedLaw b d p (quadraticTerminalCutRate (ε j) (hε j) (hle j))
    let E j := spatialAnchorExpectation (B := B) L M K h rank (μr j) (midpointFourierPayoff k (ε j))
      ref (ε j*(B:ℝ)) (Z j)
    let ν := physicalCommonWaveMeasure d
    ∃ (r : ℕ → ℕ) (z₀ : ℂ) (u : Lp ℂ 2 ν), StrictMono r ∧ (∀ᵐ x ∂volume, ‖u x‖ ≤ 1) ∧
      Tendsto (fun j => ∫ z, Z (r j) z ∂μr (r j)) atTop (𝓝 z₀) ∧
      (∀ g : Lp ℂ 2 ν, Tendsto (fun j => ∫ x, star (E (r j) x) * g x ∂ν) atTop (𝓝 (inner ℂ u g))) ∧
      ∀ (φ : Space d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, |φ x| ≤ 1) →
        (mass : ℂ) * (∫ x, (φ x:ℂ)*u x) - (∫ x, (sourceMatrixSecondDerivative Q φ x : ℂ)*u x) =
          (mass : ℂ) * z₀ * (∫ x, (φ x:ℂ)*terminalMassPlaneWave k x) := by
  intro μr E ν
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ (j : ℕ) : IsProbabilityMeasure (μr j) := by unfold μr rootedSignedLaw markedCutSampleLaw; infer_instance
  let _ : IsFiniteMeasure ν := physicalCommonWaveMeasure_finite d
  obtain ⟨r,u,z₀,hr,hu,_,hmean,hweak⟩ := spatialAnchorExpectation_subsequence (B := B) L M K h rank ν μr
    (fun j => ε j*(B:ℝ)) (fun j => midpointFourierPayoff k (ε j)) ref Z hZ₁ (fun _ _ => (norm_midpointFourierPayoff _ _ _).le)
  refine ⟨r,z₀,u,hr,?_,hmean,hweak,?_⟩
  · exact (ae_physicalCommonWaveMeasure_iff (d := d)).mp hu
  intro φ hφ hc hφ₁
  obtain ⟨T⟩ := exists_sourceCompactFluxBounds φ hφ hc
  let V : Set (Space d) := Metric.closedBall 0 (T.R+B)
  have hV : MeasurableSet V := Metric.isClosed_closedBall.measurableSet
  have hVf : (volume : Measure (Space d)) V ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  obtain ⟨s,z₁,u₁,hs,hu₁,hz₁,hmean₁,hweak₁,he⟩ := hWindow (ε ∘ r) (fun j => hε (r j))
    (fun j => hle (r j)) (hlim.comp hr.tendsto_atTop) k ref V hV hVf (fun j => Z (r j)) (fun j => hZ (r j))
    (fun j => hZ₁ (r j))
  have hz : z₁ = z₀ := tendsto_nhds_unique hmean₁ (hmean.comp hs.tendsto_atTop)
  have hpair (g : Space d → ℂ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C)
      (hgb : ∀ x, ‖g x‖ ≤ C) (hgs : ∀ x, T.R < ‖x‖ → g x = 0) :
      (∫ x, g x*u x) = ∫ x, g x*u₁ x := by
    have hgV (x : Space d) (hx : x ∉ V) : g x = 0 := by
      apply hgs x
      by_contra! hn
      apply hx
      apply (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (Nat.cast_nonneg B)))
      simpa [Metric.mem_closedBall,dist_zero_right] using hn
    exact physicalWeakCompactPairing_eq V hV hVf (E ∘ r) u hweak u₁ s hs.tendsto_atTop hweak₁
      g hg C T.R hC T.hR hgb hgs hgV
  have hsupp (g : Space d → ℂ) (hg : Function.support g ⊆ tsupport φ) (x : Space d)
      (hx : T.R < ‖x‖) : g x = 0 := by
    by_contra hn
    have hm := T.hSupport (hg hn)
    simpa [Metric.mem_closedBall,dist_zero_right,not_le.mpr hx] using hm
  have hp := hpair (fun x => (φ x:ℂ)) (Complex.continuous_ofReal.measurable.comp hφ.continuous.measurable)
    1 zero_le_one (fun x => by simpa using hφ₁ x) (hsupp _ (fun x hx => subset_tsupport _ (by simpa using hx)))
  let g (x : Space d) := (sourceMatrixSecondDerivative Q φ x : ℂ)
  have hgc : Continuous g := Complex.continuous_ofReal.comp (continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => continuous_const.mul (contDiff_sourceFluxTestHessian φ hφ i j).continuous)
  have hgs : Function.support g ⊆ tsupport φ := by
    intro x hx
    by_contra hh
    have h₀ (i j) : sourceFluxTestHessian φ i j x = 0 := by
      by_contra hz
      exact hh (sourceFluxTestHessian_tsupport_subset φ i j (subset_tsupport _ hz))
    exact hx (by simp [g,sourceMatrixSecondDerivative,h₀])
  have hgcc : HasCompactSupport g := hc.mono' hgs
  obtain ⟨C,hC⟩ := hgcc.exists_bound_of_continuous hgc
  have hD := hpair g hgc.measurable (max C 0) (le_max_right _ _) (fun x => (hC x).trans (le_max_left _ _))
    (hsupp g hgs)
  rw [hp,hD,← hz]
  exact he φ T hφ hc hφ₁ subset_rfl

end LorentzMirror.Homogenization
