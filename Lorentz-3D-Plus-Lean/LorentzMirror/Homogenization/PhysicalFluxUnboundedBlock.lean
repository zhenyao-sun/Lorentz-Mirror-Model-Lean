import LorentzMirror.Homogenization.PhysicalFluxCenteredBlock
import LorentzMirror.Homogenization.PhysicalFluxObservedCylinder

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B n : ℕ} [NeZero b] [NeZero B]

/-- Test an original observed cell coefficient against the genuine
departure anchor with the same global multiplier. -/
noncomputable def physicalFluxAnchorPairing (L M K h p : ℝ) (rank : State (n+3) → ℕ)
    (rate : I) (ε : ℝ) (k : Space (n+3)) (ref : Port (n+3))
    (S : Finset (Site (n+3))) (ψ : Site (n+3) → ℂ)
    (Z : RootedSignedSample b (n+3) → ℂ) (F : RootedSignedSample b (n+3) → ℝ) : ℂ :=
  let U := spatialAnchorValue (B := B) (b := b) L M K h rank (midpointFourierPayoff k ε) ref
  let obs (q : Site (n+3)) := shiftPositiveObserved (B := B) (b := b) q ∘ observePositiveSigns rank
  (ε^(n+3) : ℝ) • (∫ z, Z z * ∑ q ∈ S, ψ q * U q z * (F (obs q z) : ℂ) ∂rootedSignedLaw b (n+3) p rate)

theorem norm_physicalFluxAnchorPairing_sub_le (L M K h p : ℝ) (rank : State (n+3) → ℕ)
    (hi : Function.Injective rank) (hb : 1 < b) (rate : I) (hp : 0 < (rate : ℝ))
    (ε : ℝ) (hε : 0 ≤ ε) (k : Space (n+3)) (ref : Port (n+3))
    (S : Finset (Site (n+3))) (ψ : Site (n+3) → ℂ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hψ : ∀ q ∈ S, ‖ψ q‖ ≤ Q)
    (Z : RootedSignedSample b (n+3) → ℂ) (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (F G : RootedSignedSample b (n+3) → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hFi : Integrable F (positiveObservedLaw b (n+3) p rate rank))
    (hGi : Integrable G (positiveObservedLaw b (n+3) p rate rank)) :
    ‖physicalFluxAnchorPairing (B := B) L M K h p rank rate ε k ref S ψ Z F -
      physicalFluxAnchorPairing (B := B) L M K h p rank rate ε k ref S ψ Z G‖ ≤
      (ε^(n+3) * S.card) * Q * ∫ z, |F z-G z| ∂positiveObservedLaw b (n+3) p rate rank := by
  let μ := rootedSignedLaw b (n+3) p rate
  let ν := positiveObservedLaw b (n+3) p rate rank
  let U := spatialAnchorValue (B := B) (b := b) L M K h rank (midpointFourierPayoff k ε) ref
  let obs (q : Site (n+3)) := shiftPositiveObserved (B := B) (b := b) q ∘ observePositiveSigns rank
  let P (A : RootedSignedSample b (n+3) → ℝ) (z : RootedSignedSample b (n+3)) :=
    Z z * ∑ q ∈ S, ψ q * U q z * (A (obs q z) : ℂ)
  have ho (q : Site (n+3)) : MeasurePreserving (obs q) μ ν :=
    (shiftPositiveObserved_preserves (B := B) p rate hp hb q rank hi).comp
      (observePositiveSigns_preserves p rate rank)
  have hu (q : Site (n+3)) (z : RootedSignedSample b (n+3)) : ‖U q z‖ ≤ 1 :=
    norm_spatialAnchorValue_le (B := B) L M K h rank (midpointFourierPayoff k ε) ref q
      (fun a => (norm_midpointFourierPayoff k ε a).le) z
  have hmU (q : Site (n+3)) : Measurable (U q) :=
    measurable_spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref q
  have hP (A : RootedSignedSample b (n+3) → ℝ) (hi : Integrable A ν) : Integrable (P A) μ := by
    have h (q : Site (n+3)) (hq : q ∈ S) :
        Integrable (fun z => ψ q * U q z * (A (obs q z) : ℂ)) μ := by
      have hh : Integrable (fun z => (A (obs q z) : ℂ)) μ :=
        ((ho q).integrable_comp_of_integrable hi).ofReal
      exact hh.bdd_mul (measurable_const.mul (hmU q)).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hu q z)).trans (hψ q hq))
    exact (integrable_finsetSum S h).bdd_mul hZ.aestronglyMeasurable (Eventually.of_forall hZb)
  have he (z : RootedSignedSample b (n+3)) : P F z - P G z = P (F-G) z := by
    simp only [P,← mul_sub,← Finset.sum_sub_distrib,← Complex.ofReal_sub,Pi.sub_apply]
  change ‖(ε^(n+3) : ℝ) • (∫ z, P F z ∂μ) - (ε^(n+3) : ℝ) • (∫ z, P G z ∂μ)‖ ≤ _
  rw [← smul_sub,← integral_sub (hP F hFi) (hP G hGi)]
  simp_rw [he]
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hε _)]
  let W q z := (((F-G) (obs q z) : ℝ) : ℂ)
  have hmW (q : Site (n+3)) : Measurable (W q) := Complex.continuous_ofReal.measurable.comp
    ((hF.sub hG).comp (ho q).measurable)
  have hWi (q : Site (n+3)) : Integrable (fun z => ‖W q z‖) μ := by
    simpa only [W,Complex.norm_real,Real.norm_eq_abs,Function.comp_def,Pi.sub_apply] using
      (ho q).integrable_comp_of_integrable (hFi.sub hGi).abs
  have hcost (q : Site (n+3)) : (∫ z, ‖W q z‖ ∂μ) = ∫ z, |F z-G z| ∂ν := by
    simp only [W,Complex.norm_real,Real.norm_eq_abs,Pi.sub_apply]
    rw [← (ho q).map_eq]
    exact (integral_map (ho q).measurable.aemeasurable
      (continuous_abs.measurable.comp (hF.sub hG)).aestronglyMeasurable).symm
  have hm : Measurable (P (F-G)) := hZ.mul (Finset.measurable_sum S fun q _ =>
    (measurable_const.mul (hmU q)).mul (hmW q))
  exact physicalFlux_block_pairing_error μ S ψ Z U W ε (n+3) hε hZb hu
    (fun q _ => hWi q) hm.aestronglyMeasurable Q _ hψ (fun q _ => (hcost q).le)
    hQ (integral_nonneg fun _ => abs_nonneg _)

/-- Remove bounded cylinder truncation in the original observed
anchor pairing. Approximation is in the same cut law and the
zero-law mean discrepancy is removed before block averaging. -/
theorem physicalFlux_observedAnchor_tendsto_zero_of_L1
    (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hslope : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r)
    (rank : State (n+3) → ℕ) (hi : Function.Injective rank)
    (hmiss : ∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (hblock : LatticeBlockMeanConclusions (zeroObservedLaw b (n+3) p rank) (shiftZeroObserved (B := B)))
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j)
    (hrate : ∀ j, (rates j : ℝ) = (ε j)^2)
    (hlim : Tendsto ε atTop (𝓝 0)) (k : Space (n+3)) (ref : Port (n+3))
    (Z : ℕ → RootedSignedSample b (n+3) → ℂ) (hZ : ∀ j, Measurable (Z j))
    (hZb : ∀ j z, ‖Z j z‖ ≤ 1)
    (F : ℕ → RootedSignedSample b (n+3) → ℝ) (hFm : ∀ j, Measurable (F j))
    (hFi : ∀ j, Integrable (F j) (positiveObservedLaw b (n+3) p (rates j) rank))
    (hApprox : ∀ η : ℝ, 0 < η → ∃ C : RealDepartureCylinder b (n+3), 0 ≤ C.bound ∧
      |(∫ z, C.zeroObserved (B := B) L M K h z ∂zeroObservedLaw b (n+3) p rank)| ≤ η ∧
      ∀ᶠ j in atTop, (∫ z, |F j z-C.positiveObserved (B := B) L M K h z|
        ∂positiveObservedLaw b (n+3) p (rates j) rank) ≤ η)
    (S : ℕ → Finset (Site (n+3))) (ψ : ℕ → Site (n+3) → ℂ)
    (Q V : ℝ) (hQ : 0 ≤ Q) (hV : 0 ≤ V)
    (hS : ∀ j, (ε j)^(n+3) * (S j).card ≤ V)
    (hψ : ∀ j q, q ∉ S j → ψ j q = 0)
    (hψb : ∀ j q, ‖ψ j q‖ ≤ Q)
    (R : Site (n+3) → ℝ) (hR : ∀ v, 0 ≤ R v)
    (hψs : ∀ j v q, ‖ψ j (q-v)-ψ j q‖ ≤ R v*ε j) :
    Tendsto (fun j => physicalFluxAnchorPairing (B := B) L M K h p rank (rates j)
      (ε j) k ref (S j) (ψ j) (Z j) (F j)) atTop (𝓝 0) := by
  let ν j := positiveObservedLaw b (n+3) p (rates j) rank
  let ν₀ := zeroObservedLaw b (n+3) p rank
  let X (G : ℕ → RootedSignedSample b (n+3) → ℝ) (j : ℕ) :=
    physicalFluxAnchorPairing (B := B) L M K h p rank (rates j) (ε j) k ref (S j) (ψ j) (Z j) (G j)
  let _ : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw (n+3) p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw (n+3)) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure ν₀ := by unfold ν₀ zeroObservedLaw rootedZeroSignedLaw; infer_instance
  have hp (j : ℕ) : 0 < (rates j : ℝ) := by rw [hrate]; exact pow_pos (hε j) 2
  have hprob (j : ℕ) : IsProbabilityMeasure (ν j) := by
    let _ : IsProbabilityMeasure (rootedSignedLaw b (n+3) p (rates j)) := by
      unfold rootedSignedLaw; infer_instance
    have ho := observePositiveSigns_preserves (b := b) p (rates j) rank
    refine ⟨?_⟩
    change (positiveObservedLaw b (n+3) p (rates j) rank) Set.univ = 1
    rw [← ho.map_eq,Measure.map_apply ho.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]
  change Tendsto (X F) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ξ hξ
  let η := ξ / (4*(V*Q+1))
  have hη : 0 < η := div_pos hξ (by positivity)
  obtain ⟨C,hC,hm,hA⟩ := hApprox η hη
  let f := C.positiveObserved (B := B) L M K h
  let f₀ := C.zeroObserved (B := B) L M K h
  let m := ∫ z, f₀ z ∂ν₀
  let G (z : RootedSignedSample b (n+3)) := f z-m
  let test (z : RootedZeroCutSample b (n+3)) (u : C.labels → Bool) := C.eval (z,u)-m
  have htest : Measurable (Function.uncurry test) := C.measurable_eval.sub measurable_const
  have hbnd (z u) : ‖test z u‖ ≤ C.bound + |m| :=
    (abs_sub _ _).trans (add_le_add (C.bounded _) le_rfl)
  have hi₀ : Integrable f₀ ν₀ := Integrable.of_bound
    (C.measurable_zeroObserved (B := B) L M K h).aestronglyMeasurable C.bound
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact C.bounded _)
  have hc : (∫ z, test z.1 (fun j : C.labels => zeroObservedOutgoing (B := B) L M K h j.val z) ∂ν₀) = 0 := by
    change (∫ z, f₀ z-m ∂ν₀) = 0
    rw [integral_sub hi₀ (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self m
  have hl := physicalFlux_centeredObservedAnchor_tendsto_zero (B := B) hb L K M h p hcap hsize hslope
    r hr hw rank hi hmiss hblock rates ε hε hrate hlim k ref Z hZ hZb
    (fun j : C.labels => j.val) test htest _ (add_nonneg hC (abs_nonneg _)) hbnd hc
    S ψ Q V hQ hV hS hψ hψb R hR hψs
  change Tendsto (X (fun _ => G)) atTop (𝓝 0) at hl
  have hGm : Measurable G := (C.measurable_positiveObserved (B := B) L M K h).sub measurable_const
  filter_upwards [hA,(Metric.tendsto_nhds.mp hl) (ξ/2) (by positivity)] with j hj hl'
  let _ : IsProbabilityMeasure (ν j) := hprob j
  have hfi : Integrable f (ν j) := Integrable.of_bound
    (C.measurable_positiveObserved (B := B) L M K h).aestronglyMeasurable C.bound
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact C.bounded _)
  have hGi : Integrable G (ν j) := hfi.sub (integrable_const _)
  have hcost : (∫ z, |F j z-G z| ∂ν j) ≤ 2*η := by
    calc
      _ ≤ ∫ z, |F j z-f z| + |m| ∂ν j := by
        refine integral_mono ((hFi j).sub hGi).abs (((hFi j).sub hfi).abs.add (integrable_const _)) fun z => ?_
        have ht := abs_add_le (F j z-f z) m
        rwa [show F j z-f z+m = F j z-G z by unfold G; ring] at ht
      _ ≤ _ := by
        have hi' : Integrable (fun z => |F j z-f z|) (ν j) := ((hFi j).sub hfi).abs
        rw [integral_add hi' (integrable_const _),integral_const,probReal_univ,one_smul,two_mul]
        exact add_le_add hj hm
  have hdiff := norm_physicalFluxAnchorPairing_sub_le (B := B) L M K h p rank hi (by omega)
    (rates j) (hp j) (ε j) (hε j).le k ref (S j) (ψ j) Q hQ (fun q _ => hψb j q)
    (Z j) (hZ j) (hZb j) (F j) G (hFm j) hGm (hFi j) hGi
  have hd : dist (X F j) (X (fun _ => G) j) ≤ V*Q*(2*η) := by
    rw [dist_eq_norm]
    exact hdiff.trans (mul_le_mul (mul_le_mul_of_nonneg_right (hS j) hQ) hcost
      (integral_nonneg fun _ => abs_nonneg _) (mul_nonneg hV hQ))
  have hη' : V*Q*(2*η) ≤ ξ/2 := by
    unfold η
    rw [show V*Q*(2*(ξ/(4*(V*Q+1)))) = (V*Q*(2*ξ))/(4*(V*Q+1)) by ring]
    apply (div_le_iff₀ (show 0 < 4*(V*Q+1) by positivity)).mpr
    nlinarith only [hξ]
  exact (dist_triangle _ (X (fun _ => G) j) 0).trans_lt (by linarith only [hd,hl',hη'])


end LorentzMirror.Homogenization
