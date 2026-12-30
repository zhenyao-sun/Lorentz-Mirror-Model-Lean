import LorentzMirror.Homogenization.SourceMassiveWindowExtraction
import LorentzMirror.Homogenization.SourceWeightedCompactPairing
import LorentzMirror.Homogenization.SourcePlaneWaveRootTest
import LorentzMirror.Homogenization.PhysicalCommonRootSymbol

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical NNReal ENNReal ContDiff Topology unitInterval

namespace LorentzMirror.Homogenization

variable {n B b : ℕ} [NeZero B] [NeZero b]

/-- The unweighted source plane wave identifies the same quadratic
symbol from the ordinary root limit. -/
theorem sourcePhysicalRootEquation_of_windows (L M K h p mass : ℝ) (rank : State (n+3) → ℕ)
    (hb : 1 < b) (hr : Function.Injective rank) (Q : PhysicalSlope (n+3) →ₗ[ℝ] PhysicalSlope (n+3))
    (hWindow : SourceMassiveWindows (B := B) (b := b) L M K h p mass rank Q)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hle : ∀ j, ε j ≤ 1) (hlim : Tendsto ε atTop (𝓝 0))
    (ref : Port (n+3)) (k : PhysicalSlope (n+3)) (s : ℕ → ℕ) (hs : StrictMono s) (c : ℂ)
    (hc : Tendsto (fun j => physicalRootWaveMean (B := B) (b := b) L M K h p rank ref
      (quadraticTerminalCutRate (ε (s j)) (hε (s j)) (hle (s j))) (ε (s j)) k) atTop (𝓝 c)) :
    ((mass + physicalFluxSymbol Q k : ℝ) : ℂ)*c = mass := by
  let k' : Space (n+3) := WithLp.toLp 2 k
  let rate j := quadraticTerminalCutRate (ε (s j)) (hε (s j)) (hle (s j))
  let μr j := rootedSignedLaw b (n+3) p (rate j)
  let E j := spatialAnchorExpectation (B := B) L M K h rank (μr j) (midpointFourierPayoff k' (ε (s j)))
    ref (ε (s j)*(B:ℝ)) (fun _ => 1)
  obtain ⟨φ,hφ,hφc,hφ₁,hφp⟩ := exists_sourcePlaneWaveRootTest k'
  obtain ⟨T⟩ := exists_sourceCompactFluxBounds φ hφ hφc
  let V : Set (Space (n+3)) := Metric.closedBall 0 (T.R+B)
  let τ := (volume : Measure (Space (n+3))).restrict V
  have hV : MeasurableSet V := Metric.isClosed_closedBall.measurableSet
  have hVf : (volume : Measure (Space (n+3))) V ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  let _ : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr hVf
  obtain ⟨r,z₀,u,hr',hu,hz₀,hZ,hWeak,hEq⟩ := hWindow (ε ∘ s) (fun j => hε (s j))
    (fun j => hle (s j)) (hlim.comp hs.tendsto_atTop) k' ref V hV hVf
    (fun _ _ => 1) (fun _ => measurable_const) (by simp)
  let _ : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw (n+3) p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw (n+3)) := by unfold commonSignLaw; infer_instance
  let _ (j : ℕ) : IsProbabilityMeasure (μr j) := by unfold μr rootedSignedLaw markedCutSampleLaw; infer_instance
  have hz : z₀ = 1 := by
    apply tendsto_nhds_unique hZ
    change Tendsto (fun j => ∫ _ : RootedSignedSample b (n+3), (1:ℂ) ∂μr (r j)) atTop (𝓝 1)
    simp only [integral_const,probReal_univ,one_smul]
    exact tendsto_const_nhds
  have hTest := hEq φ T hφ hφc hφ₁ subset_rfl
  rw [hz,mul_one] at hTest
  have hLocal (g : Space (n+3) → ℂ) (hg : Measurable g) (Cg : ℝ) (hCg : ∀ x, ‖g x‖ ≤ Cg)
      (hgV : ∀ x ∉ V, g x = 0) : (∫ x, g x * u x) = c*(∫ x, g x*terminalMassPlaneWave k' x) := by
    have hgI := (MemLp.of_bound (μ := τ) (p := 2) hg.aestronglyMeasurable Cg (ae_of_all _ hCg)).integrable
      (by norm_num)
    have hrate (j : ℕ) : 0 < (rate j : ℝ) := pow_pos (hε (s j)) _
    have hl := (spatialAnchorExpectation_one_pairing_tendsto (B := B) (b := b) L M K h p hb rank hr ref
      k' rate hrate (ε ∘ s) (fun j => hε (s j)) (hlim.comp hs.tendsto_atTop) c hc τ g hgI).comp hr'.tendsto_atTop
    have hu' := weakPhysicalScalarPairing_tendsto τ (E ∘ r) u hWeak g hg Cg hCg
    have he := tendsto_nhds_unique hu' hl
    have hterm : amplitudePlaneWave k' = terminalMassPlaneWave k' := by
      funext x
      simp [amplitudePlaneWave,terminalMassPlaneWave,mul_comm]
    rw [hterm] at he
    have hI (F : Space (n+3) → ℂ) : (∫ x, g x*F x ∂τ) = ∫ x, g x*F x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hgV x hx,zero_mul])
    rw [hI,hI] at he
    exact he
  have hφV (x : Space (n+3)) (hx : x ∉ V) : φ x = 0 := by
    by_contra hn
    apply hx
    exact Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (Nat.cast_nonneg B) : T.R ≤ T.R+(B:ℝ))
      (T.hSupport (subset_tsupport _ hn))
  have hφPair := hLocal (fun x => (φ x:ℂ)) (Complex.continuous_ofReal.measurable.comp hφ.continuous.measurable) 1
    (fun x => by simpa using hφ₁ x) (fun x hx => by simp [hφV x hx])
  let g x := (sourceMatrixSecondDerivative Q φ x : ℂ)
  have hgm : Measurable g := Complex.continuous_ofReal.measurable.comp
    (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ =>
      measurable_const.mul (contDiff_sourceFluxTestHessian φ hφ i j).continuous.measurable)))
  have hgc : HasCompactSupport g := hφc.mono' (by
    intro x hx
    by_contra hh
    have h₀ (i j) : sourceFluxTestHessian φ i j x = 0 := by
      by_contra hz
      exact hh (sourceFluxTestHessian_tsupport_subset φ i j (subset_tsupport _ hz))
    apply hx
    simp [g,sourceMatrixSecondDerivative,h₀])
  have hgV (x : Space (n+3)) (hx : x ∉ V) : g x = 0 := by
    by_contra hn
    apply hx
    apply Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (Nat.cast_nonneg B) : T.R ≤ T.R+(B:ℝ))
    apply T.hSupport
    have hG : Function.support g ⊆ tsupport φ := by
      intro x hx
      by_contra hh
      have h₀ (i j) : sourceFluxTestHessian φ i j x = 0 := by
        by_contra hz
        exact hh (sourceFluxTestHessian_tsupport_subset φ i j (subset_tsupport _ hz))
      apply hx
      simp [g,sourceMatrixSecondDerivative,h₀]
    exact hG hn
  have hgcont : Continuous g := Complex.continuous_ofReal.comp (continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => continuous_const.mul (contDiff_sourceFluxTestHessian φ hφ i j).continuous)
  obtain ⟨Cg,hCg⟩ := hgc.exists_bound_of_continuous hgcont
  have hgPair := hLocal g hgm Cg hCg hgV
  change (mass:ℂ) * (∫ x, (φ x:ℂ)*u x) - (∫ x, g x*u x) = _ at hTest
  rw [hφPair,hgPair] at hTest
  have hf := integral_sourceMatrixSecondDerivative_planeWave Q k' φ hφ hφc
  change (∫ x, g x * terminalMassPlaneWave k' x) =
    -(physicalFluxSymbol Q k : ℂ) * (∫ x, (φ x:ℂ) * terminalMassPlaneWave k' x) at hf
  rw [hf] at hTest
  apply mul_right_cancel₀ hφp
  push_cast
  linear_combination hTest

end LorentzMirror.Homogenization
