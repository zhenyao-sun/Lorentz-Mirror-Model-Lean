import LorentzMirror.Homogenization.PhysicalFluxTestIntegrability

open MeasureTheory Filter
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

private theorem eLpNorm_two_le_of_fourth {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : X → ℝ) (hF : Measurable F)
    (A : ℝ≥0∞) (hA : (∫⁻ z, ENNReal.ofReal (|F z|^4) ∂μ) ≤ A) :
    eLpNorm F 2 μ ≤ (1+A)^(1/2 : ℝ) := by
  have h : (∫⁻ z, ENNReal.ofReal ((F z)^2) ∂μ) ≤ 1+A := by
    calc
      _ ≤ ∫⁻ z, (1 + ENNReal.ofReal (|F z|^4)) ∂μ := by
        apply lintegral_mono
        intro z
        have hz : (F z)^2 ≤ 1+|F z|^4 := by
          rw [show |F z|^4 = (|F z|^2)^2 by ring,sq_abs]
          nlinarith [sq_nonneg ((F z)^2 - 1)]
        simpa only [ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1) (pow_nonneg (abs_nonneg _) _),
          ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hz
      _ ≤ _ := by rw [lintegral_add_left measurable_const,lintegral_const,one_mul,measure_univ]; exact add_le_add le_rfl hA
  rw [lintegral_sq_ofReal_eq_eLpNorm_sq μ F hF] at h
  have hh := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← ENNReal.rpow_natCast_mul] at hh
  norm_num at hh
  exact hh

/-- Uniform displacement L² bounds for the same physical port in
both observed laws. The zero-law bound comes from the actual
threshold coupling and original fourth moments. -/
theorem observedDepartureDisplacement_eLpNorm_le
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) (a : State d) (i : Fin d)
    (A : ℝ≥0∞) (hA : ∀ n, (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B)
      L M K h rank (.inl a) i 4 z) ∂rootedSignedLaw b d p (rates n)) ≤ A) :
    let ν₀ := zeroObservedLaw b d p rank
    let ν n := positiveObservedLaw b d p (rates n) rank
    let D := positiveObservedCoreDepartureDisplacement (B := B) (b := b) L M K h a i
    let D₀ (z : RootedZeroSignedSample b d) := zeroCoreDepartureDisplacement (B := B) L M K h a i z.1
      (zeroObservedOutgoing (B := B) L M K h a z)
    eLpNorm D₀ 2 ν₀ ≤ (1+A)^(1/2 : ℝ) ∧ ∀ n, eLpNorm D 2 (ν n) ≤ (1+A)^(1/2 : ℝ) := by
  intro ν₀ ν D D₀
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure ν₀ := by unfold ν₀ zeroObservedLaw rootedZeroSignedLaw; infer_instance
  have hD : Measurable D := measurable_positiveObservedCoreDepartureDisplacement L M K h a i
  have hD₀ : Measurable D₀ := (measurable_zeroCoreDepartureDisplacement (B := B) L M K h a i).comp
    (measurable_fst.prodMk (measurable_zeroObservedOutgoing (B := B) L M K h a))
  constructor
  · apply eLpNorm_two_le_of_fourth ν₀ D₀ hD₀
    have ho := observeZeroSigns_preserves (b := b) p rank hr
    have hf := ho.lintegral_comp ((continuous_abs.measurable.comp hD₀).pow_const 4).ennreal_ofReal
    change (∫⁻ z, ENNReal.ofReal (|D₀ (observeZeroSigns rank z)|^4) ∂rootedZeroSignedLaw b d p) =
      ∫⁻ z, ENNReal.ofReal (|D₀ z|^4) ∂ν₀ at hf
    have he (z : RootedZeroSignedSample b d) :
        zeroObservedOutgoing (B := B) L M K h a (observeZeroSigns rank z) =
          rootedZeroOutgoing (B := B) L M K h rank a z := by
      apply Bool.eq_iff_iff.mpr
      simp only [zeroObservedOutgoing,zeroOutgoing,observeZeroSigns,rootedZeroOutgoing,
        decide_eq_true_eq,Bool.and_eq_true]
      exact ⟨@of_decide_eq_true _ (Classical.propDecidable _), @decide_eq_true _ (Classical.propDecidable _)⟩
    rw [← hf]
    simp only [D₀,he]
    exact rootedZeroDepartureDisplacement_fourth_le (B := B) L M K h p rank hr hb hmiss rates hpos hlim a i A hA
  · intro n
    let _ : IsProbabilityMeasure (rootedSignedLaw b d p (rates n)) := by unfold rootedSignedLaw; infer_instance
    have hp := observePositiveSigns_preserves (b := b) p (rates n) rank
    let _ : IsProbabilityMeasure (ν n) := ⟨by
      change (positiveObservedLaw b d p (rates n) rank) Set.univ = 1
      rw [← hp.map_eq,Measure.map_apply hp.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
    apply eLpNorm_two_le_of_fourth (ν n) D hD
    have hf := hp.lintegral_comp ((continuous_abs.measurable.comp hD).pow_const 4).ennreal_ofReal
    change (∫⁻ z, ENNReal.ofReal (|D (observePositiveSigns rank z)|^4) ∂rootedSignedLaw b d p (rates n)) =
      ∫⁻ z, ENNReal.ofReal (|D z|^4) ∂ν n at hf
    have he (z : RootedSignedSample b d) : |D (observePositiveSigns rank z)|^4 =
        rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inl a) i 4 z := by
      unfold D
      rw [positiveObservedCoreDepartureDisplacement_pullback]
      unfold rootedCoreDepartureDisplacement rootedInfiniteFluxSlotMoment
      split
      · rfl
      · norm_num
    rw [← hf]
    simp_rw [he]
    exact hA n

end LorentzMirror.Homogenization
