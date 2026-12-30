import LorentzMirror.Homogenization.PhysicalFluxCylinderDisplacement

open Filter MeasureTheory
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Bounded measurable tests of the actual departing displacement
converge on the original signed laws. Endpoint matching is used
before taking expectations, and the realized sign is transferred
by the original finite-window law. -/
theorem rootedCoreDepartureDisplacement_integrals_tendsto
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) (a : State d) (i : Fin d)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) :
    Tendsto (fun n => ∫ z, φ (rootedCoreDepartureDisplacement (B := B) L M K h rank a i z)
      ∂rootedSignedLaw b d p (rates n)) atTop
      (𝓝 (∫ z, φ (zeroCoreDepartureDisplacement (B := B) L M K h a i z.1
        (rootedZeroOutgoing (B := B) L M K h rank a z)) ∂rootedZeroSignedLaw b d p)) := by
  let μ := (((gridDigitLaw b d).prod ((markedEnvironmentLaw d p).prod
    (latticeThresholdLaw d))).prod (commonSignLaw d))
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (latticeThresholdLaw d) := by unfold latticeThresholdLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let ν n := rootedSignedLaw b d p (rates n)
  let _ (n : ℕ) : IsProbabilityMeasure (ν n) := by unfold ν rootedSignedLaw; infer_instance
  let T n := rootedThresholdApply (b := b) (d := d) (rates n)
  let A (z : RootedSignedSample b d) := φ (rootedCoreDepartureDisplacement (B := B) L M K h rank a i z)
  let F (z : RootedZeroCutSample b d) (e : Bool) := φ (zeroCoreDepartureDisplacement (B := B) L M K h a i z e)
  let G (z : RootedSignedSample b d) := F (forgetRootedCuts z)
    (rootedInfiniteOutgoing (B := B) L M K h rank a z)
  have hA : Measurable A := hφ.comp (measurable_rootedCoreDepartureDisplacement L M K h rank a i)
  have hF : Measurable (Function.uncurry F) := hφ.comp
    (measurable_zeroCoreDepartureDisplacement (B := B) L M K h a i)
  have hG : Measurable G := hF.comp (measurable_forgetRootedCuts.prodMk
    (measurable_rootedInfiniteOutgoing (B := B) L M K h rank a))
  have hT (n : ℕ) : MeasurePreserving (T n) μ (ν n) := rootedThresholdApply_preserves p (rates n)
  have herror : Tendsto (fun n => ∫ z, A z - G z ∂ν n) atTop (𝓝 0) := by
    have hmap (n : ℕ) : (∫ z, A z - G z ∂ν n) = ∫ z, A (T n z) - G (T n z) ∂μ := by
      rw [← (hT n).map_eq]
      exact integral_map (hT n).measurable.aemeasurable (hA.sub hG).aestronglyMeasurable
    simp_rw [hmap]
    rw [← integral_zero (μ := μ) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => C+C)
    · exact fun n => ((hA.sub hG).comp (hT n).measurable).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => Eventually.of_forall fun _ =>
        (norm_sub_le _ _).trans (add_le_add (hC _) (hC _))
    · filter_upwards [ae_rootedThreshold_departureDisplacement_matches (B := B) L M K h p rank hb
        hmiss rates hpos hlim a i] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [hz] with n hn
      simp only [← rootedInfiniteOutgoing_eq_arrowName] at hn
      change rootedCoreDepartureDisplacement (B := B) L M K h rank a i (T n z) =
        zeroCoreDepartureDisplacement (B := B) L M K h a i (forgetRootedCuts (T n z))
          (rootedInfiniteOutgoing (B := B) L M K h rank a (T n z)) at hn
      simp only [A,G,F,hn,sub_self]
  let test (z : RootedZeroCutSample b d) (u : (Empty → ℝ) × (Unit → Bool)) := F z (u.2 ())
  have ht : Measurable (Function.uncurry test) :=
    hF.comp (measurable_fst.prodMk ((measurable_pi_apply ()).comp (measurable_snd.comp measurable_snd)))
  have htest := rootedInfiniteSignedWindows_integral_tendsto_zero (B := B) L M K h rank hr hb p hmiss
    (fun (_ : Empty) => a) (fun _ => i) (fun _ => 0) (fun _ _ => 0)
    (fun (_ : Unit) => a) rates hpos hlim test ht C (fun _ _ => hC _)
  have hi (n : ℕ) : (∫ z, A z - G z ∂ν n) + (∫ z, G z ∂ν n) = ∫ z, A z ∂ν n := by
    have ha : Integrable A (ν n) := Integrable.of_bound hA.aestronglyMeasurable C (Eventually.of_forall fun _ => hC _)
    have hg : Integrable G (ν n) := Integrable.of_bound hG.aestronglyMeasurable C (Eventually.of_forall fun _ => hC _)
    rw [integral_sub ha hg,sub_add_cancel]
  have hz := herror.add htest
  simp only [test,F,zero_add] at hz
  exact hz.congr hi

/-- The zero-cut physical displacement inherits the same fourth
moment bound from the actual positive laws. No cut-law
uniform-integrability premise is required for this lower bound. -/
theorem rootedZeroDepartureDisplacement_fourth_le
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) (a : State d) (i : Fin d)
    (A : ℝ≥0∞)
    (hA : ∀ n, (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B)
      L M K h rank (.inl a) i 4 z) ∂rootedSignedLaw b d p (rates n)) ≤ A) :
    (∫⁻ z, ENNReal.ofReal (|zeroCoreDepartureDisplacement (B := B) L M K h a i z.1
      (rootedZeroOutgoing (B := B) L M K h rank a z)|^4) ∂rootedZeroSignedLaw b d p) ≤ A := by
  let μ n := rootedSignedLaw b d p (rates n)
  let ν := rootedZeroSignedLaw b d p
  let D := rootedCoreDepartureDisplacement (B := B) (b := b) L M K h rank a i
  let D₀ (z : RootedZeroSignedSample b d) := zeroCoreDepartureDisplacement (B := B) L M K h a i z.1
    (rootedZeroOutgoing (B := B) L M K h rank a z)
  let φ (m : ℕ) (x : ℝ) := min (|x|^4) (m : ℝ)
  let F (m : ℕ) (z : RootedZeroSignedSample b d) := ENNReal.ofReal (φ m (D₀ z))
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν rootedZeroSignedLaw; infer_instance
  let _ (n : ℕ) : IsProbabilityMeasure (μ n) := by unfold μ rootedSignedLaw; infer_instance
  have hD : Measurable D := measurable_rootedCoreDepartureDisplacement L M K h rank a i
  have hD₀ : Measurable D₀ := (measurable_zeroCoreDepartureDisplacement (B := B) L M K h a i).comp
    (measurable_fst.prodMk (measurable_rootedZeroOutgoing (B := B) L M K h rank hr a))
  have hφ (m : ℕ) : Measurable (φ m) := (continuous_abs.measurable.pow_const 4).min measurable_const
  have hn (m : ℕ) (x : ℝ) : 0 ≤ φ m x := le_min (by positivity) (by positivity)
  have hbnd (m : ℕ) (x : ℝ) : ‖φ m x‖ ≤ m := by
    rw [Real.norm_of_nonneg (hn m x)]
    exact min_le_right _ _
  have hj (m : ℕ) : (∫⁻ z, F m z ∂ν) ≤ A := by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (rootedCoreDepartureDisplacement_integrals_tendsto (B := B) L M K h p rank hr hb
        hmiss rates hpos hlim a i (φ m) (hφ m) m (hbnd m))
    have hi₀ : Integrable (φ m ∘ D₀) ν := Integrable.of_bound
      ((hφ m).comp hD₀).aestronglyMeasurable _ (Eventually.of_forall fun z => hbnd m (D₀ z))
    have hi (n : ℕ) : Integrable (φ m ∘ D) (μ n) := Integrable.of_bound
      ((hφ m).comp hD).aestronglyMeasurable _ (Eventually.of_forall fun z => hbnd m (D z))
    change Tendsto (fun n => ENNReal.ofReal (∫ z, (φ m ∘ D) z ∂μ n)) atTop
        (𝓝 (ENNReal.ofReal (∫ z, (φ m ∘ D₀) z ∂ν))) at ht
    rw [ofReal_integral_eq_lintegral_ofReal hi₀ (Eventually.of_forall fun z => hn m (D₀ z))] at ht
    have hp (n : ℕ) : ENNReal.ofReal (∫ z, (φ m ∘ D) z ∂μ n) ≤ A := by
      rw [ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall fun z => hn m (D z))]
      refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (min_le_left (|D z|^4) (m : ℝ))).trans ?_
      have hEq (z : RootedSignedSample b d) : |D z|^4 =
          rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inl a) i 4 z := by
        unfold D rootedCoreDepartureDisplacement rootedInfiniteFluxSlotMoment
        split
        · rfl
        · norm_num
      simpa only [hEq] using hA n
    exact le_of_tendsto ht (Eventually.of_forall hp)
  have hsup (z : RootedZeroSignedSample b d) : (⨆ m, F m z) = ENNReal.ofReal (|D₀ z|^4) := by
    simp only [F,φ,ENNReal.ofReal_min,ENNReal.ofReal_natCast]
    rw [← inf_iSup_eq,ENNReal.iSup_natCast,inf_top_eq]
  change (∫⁻ z, ENNReal.ofReal (|D₀ z|^4) ∂ν) ≤ A
  simp_rw [← hsup]
  rw [lintegral_iSup (f := F) (fun m => ((hφ m).comp hD₀).ennreal_ofReal) (fun m n hmn z =>
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hmn)))]
  exact iSup_le hj


end LorentzMirror.Homogenization
