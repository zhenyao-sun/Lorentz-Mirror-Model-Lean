import LorentzMirror.Homogenization.ObservedSpatialWindows
import LorentzMirror.Homogenization.SignedErgodicity.SourceBlockAverage

open Filter MeasureTheory
open scoped Classical BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention Moments.CutVolume ClippedProbeScale

variable {b d B : ℕ} [NeZero b] [NeZero B]
/-- On the physical source choice the uncut departure-test discrepancy
vanishes as the centered block grows. For each fixed block,
observedDepartureBlock_integrals identifies this discrepancy as the
vanishing-cut limit on the original positive-rate laws. -/
theorem exists_odd_sourceDepartureBlock_means (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 1 < b ∧ ∃ s : ℝ, 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
        ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
        (L M K slope : ℝ) (P : Type) [Fintype P] (probe : P → State (n+3))
        (test : RootedZeroCutSample b (n+3) → (P → Bool) → ℝ)
        (htest : Measurable (Function.uncurry test)) (C : ℝ) (hC : ∀ z v, ‖test z v‖ ≤ C),
        let μ := zeroObservedLaw b (n+3) p rank
        let g (z : RootedZeroSignedSample b (n+3)) := test z.1
          (fun j => zeroObservedOutgoing (B := box p) L M K slope (probe j) z)
        Tendsto (fun R : ℕ => ∫ z, |latticeMeasureAverage (shiftZeroObserved (B := box p))
          (cellSites (fun _ => -(R : ℤ)) (2*R+1)) g z - ∫ y, g y ∂μ| ∂μ) atTop (𝓝 0) := by
  obtain ⟨b,ho,hb,s,hs,hp⟩ := exists_odd_sourceObservedBlockMeans n
  refine ⟨b,ho,hb,s,hs,?_⟩
  filter_upwards [hp] with p hp
  intro hB hb' rank hr L M K slope P hP probe test htest C hC μ g
  have hblock := (@hp hB hb').2 rank hr
  have hg : Measurable g := htest.comp (measurable_fst.prodMk (measurable_pi_iff.mpr
    fun j => measurable_zeroObservedOutgoing (B := box p) L M K slope (probe j)))
  let _ : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw (n+3) p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw (n+3)) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b (n+3) p) := by unfold rootedZeroSignedLaw; infer_instance
  have hobs := observeZeroSigns_preserves (b := b) p rank hr
  let _ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (zeroObservedLaw b (n+3) p rank)
    rw [← hobs.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff hobs.measurable.aemeasurable).mpr inferInstance
  have hgi : Integrable g μ := (integrable_const C).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun z => hC z.1 _)
  exact hblock.centered_integrable g hgi

end LorentzMirror.Homogenization
