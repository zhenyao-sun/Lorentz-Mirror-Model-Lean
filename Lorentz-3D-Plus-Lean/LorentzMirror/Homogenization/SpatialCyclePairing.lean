import LorentzMirror.Homogenization.SpatialVerifiedCycle
import LorentzMirror.Homogenization.NormalizedDepartureAtom

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology unitInterval InnerProductSpace

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 230000 in
/-- A physical departure observation supported on a specified cycle
has an error controlled by the actual probability of a head mismatch.
The estimate is uniform in the spatial point and the observation depth. -/
theorem PhysicalCycle.norm_spatialDeparturePairing_le
    {P A : Type*} [Fintype P] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (C : PhysicalCycle d) (D : DeparturePartition b d P A) (L M K slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
    (k : Space d) (Z : RootedSignedSample b d → ℂ)
    (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1) (x : Space d)
    (c : A → ℂ) (M₀ : ℝ) (hM₀ : 0 ≤ M₀) (hc : ∀ i, ‖c i‖ ≤ M₀)
    (hsupp : ∀ z, c (D.positive (B := B) L M K slope z) ≠ 0 →
      C.presentReadout (B := B) L M K slope (forgetRootedCuts z)
        (fun a => positiveObservedOutgoing (B := B) L M K slope a z)) :
    ‖∑ i ∈ Finset.range C.length, C.sign i *
      (∑ j, c j * spatialDepartureAtomExpectation (B := B) D L M K slope rank p rate ε k
        (.inl (C.slot i)) Z (x,j))‖ ≤
      (C.length : ℝ) * (Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1) *
        Real.sqrt ((positiveObservedLaw b d p rate rank).real (C.badHeads (B := B) L M K slope) * M₀^2)) := by
  let μ := rootedSignedLaw b d p rate
  let ν := positiveObservedLaw b d p rate rank
  let q : Site d := fun j => ⌊x j / (ε * B)⌋
  let T := shiftPositiveObserved (B := B) q ∘ observePositiveSigns (b := b) rank
  let F₀ (z : RootedSignedSample b d) := c (D.positive (B := B) L M K slope z)
  let E := C.badHeads (B := B) (b := b) L M K slope
  let F₁ := E.indicator F₀
  let W i (z : RootedSignedSample b d) :=
    rootedGroundedWalkGradient (B := B) L M K slope rank (midpointFourierPayoff k ε)
      (shiftDart (cellOffset B q) (.inl (C.slot i))) z / (ε : ℂ)
  let phase := Complex.exp ((ε * ⟪k, realSite (cellOffset B q)⟫_ℝ : ℝ) * Complex.I)
  have hpos : 0 < (rate : ℝ) := by rw [hrate]; positivity
  have hobs := observePositiveSigns_preserves (b := b) p rate rank
  have hT : MeasurePreserving T μ ν :=
    (shiftPositiveObserved_preserves (B := B) p rate hpos hb q rank hr).comp hobs
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν positiveObservedLaw; infer_instance
  have hE : MeasurableSet E := C.measurableSet_badHeads (B := B) L M K slope
  have hm₀ : Measurable F₀ := (measurable_of_finite c).comp (D.measurable_positive (B := B) L M K slope)
  have hm₁ : Measurable F₁ := hm₀.indicator hE
  have hb₀ (z : RootedSignedSample b d) : ‖F₀ z‖ ≤ M₀ := hc _
  have hb₁ (z : RootedSignedSample b d) : ‖F₁ z‖ ≤ M₀ := by
    by_cases hz : z ∈ E <;> simp [F₁,hz,hb₀,hM₀]
  have hbW (i : ℕ) (z : RootedSignedSample b d) : ‖W i z‖ ≤ 2 / ε := by
    dsimp only [W]
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hε.le]
    exact div_le_div_of_nonneg_right
      (norm_rootedGroundedWalkGradient_le (B := B) L M K slope rank _
        (fun a => (norm_midpointFourierPayoff k ε a).le) _ z) hε.le
  have hI (F : RootedSignedSample b d → ℂ) (hF : Measurable F) (hFb : ∀ z, ‖F z‖ ≤ M₀)
      (i : ℕ) : Integrable (fun z => Z z * F (T z) * W i z) μ := by
    have hmW : Measurable (W i) := (measurable_rootedGroundedWalkGradient
      (B := B) L M K slope rank _ _).div_const _
    refine Integrable.of_bound ((hZ.mul (hF.comp hT.measurable)).mul hmW).aestronglyMeasurable
      (M₀ * (2 / ε)) (Eventually.of_forall fun z => ?_)
    rw [norm_mul,norm_mul]
    exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (hZb z)).trans (hFb _))
      (hbW i z) (norm_nonneg _) hM₀
  have hshift (i : ℕ) : ∀ᵐ z ∂μ,
      W i z = phase * (positiveObservedGradient (B := B) L M K slope (midpointFourierPayoff k ε)
        (.inl (C.slot i)) (T z) / (ε : ℂ)) := by
    filter_upwards [hobs.quasiMeasurePreserving.ae (ae_positiveObservedScaledFourierSlot_shift
      (B := B) L M K slope p rate hpos rank hr hb q k ε (C.slot i))] with z hz
    change positiveObservedGradient (B := B) L M K slope (midpointFourierPayoff k ε)
      (.inl (shiftState (cellOffset B q) (C.slot i))) (observePositiveSigns rank z) / (ε : ℂ) = _ at hz
    rw [positiveObservedGradient_pullback] at hz
    exact hz
  have hsame :
      (∑ i ∈ Finset.range C.length, C.sign i * (∫ z, Z z * F₀ (T z) * W i z ∂μ)) =
      (∑ i ∈ Finset.range C.length, C.sign i * (∫ z, Z z * F₁ (T z) * W i z ∂μ)) := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun i _ => (hI F₀ hm₀ hb₀ i).const_mul (C.sign i)),
      ← integral_finsetSum _ (fun i _ => (hI F₁ hm₁ hb₁ i).const_mul (C.sign i))]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hshift] with z hz
    by_cases he : T z ∈ E
    · simp [F₁,he]
    · have hz₁ : F₁ (T z) = 0 := indicator_of_notMem he _
      rw [hz₁]
      simp only [mul_zero,zero_mul,Finset.sum_const_zero]
      by_cases hf : F₀ (T z) = 0
      · simp [hf]
      · simp_rw [hz]
        have heq (i : ℕ) (u : ℂ) :
            C.sign i * (Z z * F₀ (T z) * (phase * u)) =
              (Z z * F₀ (T z) * phase) * (C.sign i * u) := by ring
        simp_rw [heq, ← Finset.mul_sum]
        rw [C.sum_positiveScaledGradient_eq_zero_of_heads (B := B) L M K slope
          (midpointFourierPayoff k ε) (fun a => (norm_midpointFourierPayoff k ε a).le)
          ε (T z) (hsupp _ hf) he,mul_zero]
  have htest (i : ℕ) :
      (∑ j, c j * spatialDepartureAtomExpectation (B := B) D L M K slope rank p rate ε k
        (.inl (C.slot i)) Z (x,j)) = ∫ z, Z z * F₀ (T z) * W i z ∂μ :=
    spatialDepartureAtomExpectation_pairing (B := B) D L M K slope rank p rate ε hε k
      (.inl (C.slot i)) Z hZ hZb x c
  have hF : MemLp (F₁ ∘ T) 2 μ :=
    MemLp.of_bound (hm₁.comp hT.measurable).aestronglyMeasurable M₀
      (Eventually.of_forall fun z => hb₁ (T z))
  have hF₂ : (∫ z, ‖F₁ (T z)‖^2 ∂μ) ≤ ν.real E * M₀^2 := by
    have hh : (∫ z, ‖F₁ (T z)‖^2 ∂μ) = ∫ z, ‖F₁ z‖^2 ∂ν := by
      rw [← hT.map_eq]
      exact (integral_map hT.measurable.aemeasurable (hm₁.norm.pow_const 2).aestronglyMeasurable).symm
    rw [hh]
    have hi : Integrable (fun z => ‖F₁ z‖^2) ν := Integrable.of_bound
      (hm₁.norm.pow_const 2).aestronglyMeasurable (M₀^2)
      (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; gcongr; exact hb₁ z)
    have hj : Integrable (E.indicator (fun _ => M₀^2)) ν := (integrable_const _).indicator hE
    refine (integral_mono hi hj (fun z => ?_)).trans_eq ?_
    · by_cases hz : z ∈ E <;> simp [F₁,hz,sq_le_sq₀ (norm_nonneg _) hM₀,hb₀]
    · rw [integral_indicator hE,setIntegral_const,smul_eq_mul]
  simp_rw [htest]
  rw [hsame]
  let Q := Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1) * Real.sqrt (ν.real E * M₀^2)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => Q) fun i _ => ?_).trans_eq ?_)
  · rw [norm_mul]
    have hi : ‖C.sign i‖ = 1 := by unfold PhysicalCycle.sign; split <;> simp
    rw [hi,one_mul]
    exact (rootedGroundedFourierScaledSlot_pairing_le (B := B) L M K slope rank hr hb p rate ε hε hrate
      k (shiftDart (cellOffset B q) (.inl (C.slot i))) Z (F₁ ∘ T) hZ hZb hF).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hF₂) (Real.sqrt_nonneg _))
  · simp [Q,ν,E]

end LorentzMirror.Homogenization
