import LorentzMirror.Homogenization.ObservedSpatialWindows
import LorentzMirror.Homogenization.ObservedSpatialPairing
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- A finite observation uses the original geometry and finitely many
actual departures in the same physical labels at positive and zero cut. -/
structure DeparturePartition (b d : ℕ) (P A : Type*) [MeasurableSpace A] where
  probe : P → State d
  read : RootedZeroCutSample b d → (P → Bool) → A
  measurable_read : Measurable (Function.uncurry read)

noncomputable def DeparturePartition.positive {P A : Type*} [MeasurableSpace A] [Fintype P]
    (D : DeparturePartition b d P A) (L M K slope : ℝ) (z : RootedSignedSample b d) : A :=
  D.read (forgetRootedCuts z)
    (fun j => positiveObservedOutgoing (B := B) L M K slope (D.probe j) z)

noncomputable def DeparturePartition.zero {P A : Type*} [MeasurableSpace A] [Fintype P]
    (D : DeparturePartition b d P A) (L M K slope : ℝ) (z : RootedZeroSignedSample b d) : A :=
  D.read z.1 (fun j => zeroObservedOutgoing (B := B) L M K slope (D.probe j) z)

theorem DeparturePartition.measurable_positive {P A : Type*} [MeasurableSpace A] [Fintype P]
    (D : DeparturePartition b d P A) (L M K slope : ℝ) :
    Measurable (D.positive (B := B) L M K slope) :=
  D.measurable_read.comp (measurable_forgetRootedCuts.prodMk
    (measurable_pi_iff.mpr fun j =>
      measurable_positiveObservedOutgoing (B := B) L M K slope (D.probe j)))

theorem DeparturePartition.measurable_zero {P A : Type*} [MeasurableSpace A] [Fintype P]
    (D : DeparturePartition b d P A) (L M K slope : ℝ) :
    Measurable (D.zero (B := B) L M K slope) :=
  D.measurable_read.comp (measurable_fst.prodMk
    (measurable_pi_iff.mpr fun j =>
      measurable_zeroObservedOutgoing (B := B) L M K slope (D.probe j)))

/-- Actual atom weights converge across vanishing cuts, for every finite
observation of the departure field and original geometry. -/
theorem DeparturePartition.atomMass_tendsto {P A : Type*} [MeasurableSpace A] [Fintype P] [MeasurableSingletonClass A]
    (D : DeparturePartition b d P A) (L M K slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) (i : A) :
    Tendsto (fun n => (positiveObservedLaw b d p (rates n) rank).real {z | D.positive (B := B) L M K slope z = i}) atTop
      (𝓝 ((zeroObservedLaw b d p rank).real {z | D.zero (B := B) L M K slope z = i})) := by
  let T (z : RootedZeroCutSample b d) (u : (Empty → ℝ) × (P → Bool)) : ℝ :=
    if D.read z u.2 = i then 1 else 0
  have hT : Measurable (Function.uncurry T) :=
    measurable_const.ite (((D.measurable_read.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
        (measurableSet_singleton i)) measurable_const
  have hB (z : RootedZeroCutSample b d) (u : (Empty → ℝ) × (P → Bool)) : ‖T z u‖ ≤ 1 := by
    unfold T
    split <;> simp
  have H := observedSpatialWindow_integrals (B := B) L M K slope rank hr hb p hmiss
    (J := Empty) Empty.elim Empty.elim Empty.elim Empty.elim D.probe rates hpos hlim T hT 1 hB
  change Tendsto (fun n => ∫ z : RootedSignedSample b d,
    (if D.positive (B := B) L M K slope z = i then 1 else 0 : ℝ)
      ∂positiveObservedLaw b d p (rates n) rank) atTop
    (𝓝 (∫ z : RootedZeroSignedSample b d, (if D.zero (B := B) L M K slope z = i then 1 else 0 : ℝ)
      ∂zeroObservedLaw b d p rank)) at H
  have h₁ (n : ℕ) : (∫ z : RootedSignedSample b d, (if D.positive (B := B) L M K slope z = i then 1 else 0 : ℝ)
      ∂positiveObservedLaw b d p (rates n) rank) = (positiveObservedLaw b d p (rates n) rank).real
        {z | D.positive (B := B) L M K slope z = i} := by
    have hm : MeasurableSet {z | D.positive (B := B) L M K slope z = i} := by
      change MeasurableSet ((D.positive (B := B) L M K slope) ⁻¹' {i})
      exact D.measurable_positive (B := B) L M K slope (measurableSet_singleton i)
    rw [← integral_indicator_one hm]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by simp [Set.indicator_apply]
  have h₂ : (∫ z : RootedZeroSignedSample b d, (if D.zero (B := B) L M K slope z = i then 1 else 0 : ℝ)
      ∂zeroObservedLaw b d p rank) = (zeroObservedLaw b d p rank).real {z | D.zero (B := B) L M K slope z = i} := by
    have hm : MeasurableSet {z | D.zero (B := B) L M K slope z = i} := by
      change MeasurableSet ((D.zero (B := B) L M K slope) ⁻¹' {i})
      exact D.measurable_zero (B := B) L M K slope (measurableSet_singleton i)
    rw [← integral_indicator_one hm]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by simp [Set.indicator_apply]
  simpa only [h₁,h₂] using H

theorem integral_partition_normSq {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A] (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Ω → A) (hR : Measurable R) (c : A → ℂ) :
    (∫ z, ‖c (R z)‖^2 ∂μ) = ∑ i : A, μ.real {z | R z = i} * ‖c i‖^2 := by
  let F (i : A) := ‖c i‖^2
  have hF : Measurable F := measurable_of_countable F
  have hI : Integrable F (μ.map R) := Integrable.of_finite
  calc
    _ = ∫ i, F i ∂μ.map R := (integral_map hR.aemeasurable hF.aestronglyMeasurable).symm
    _ = _ := by
      rw [integral_fintype hI]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_eq_mul,measureReal_def,Measure.map_apply hR (measurableSet_singleton i)]
      rfl

/-- On any fixed finite physical departure partition, the coefficient
test norm is uniformly dominated by its original uncut L² norm.
Only coefficients of zero-mass uncut atoms are discarded. -/
theorem DeparturePartition.eventually_normSq_le {P A : Type*} [MeasurableSpace A]
    [Fintype P] [Fintype A] [MeasurableSingletonClass A]
    (D : DeparturePartition b d P A) (L M K slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ c : A → ℂ,
      (∀ i, (zeroObservedLaw b d p rank).real {z | D.zero (B := B) L M K slope z = i} = 0 →
        c i = 0) →
      (∫ z, ‖c (D.positive (B := B) L M K slope z)‖^2
        ∂positiveObservedLaw b d p (rates n) rank) ≤
      (1+δ) * (∫ z, ‖c (D.zero (B := B) L M K slope z)‖^2 ∂zeroObservedLaw b d p rank) := by
  let Z := D.zero (B := B) L M K slope
  let R := D.positive (B := B) L M K slope
  let ν := zeroObservedLaw b d p rank
  let μ n := positiveObservedLaw b d p (rates n) rank
  let w (i : A) := ν.real {z | Z z = i}
  have he (i : A) : ∀ᶠ n : ℕ in atTop, 0 < w i →
      (μ n).real {z | R z = i} ≤ (1+δ) * w i := by
    by_cases hi : 0 < w i
    · have hlt : w i < (1+δ) * w i := by nlinarith [mul_pos hδ hi]
      have ht := D.atomMass_tendsto (B := B) L M K slope rank hr hb p hmiss rates hpos hlim i
      exact (ht.eventually_lt_const hlt).mono (fun _ hn _ => hn.le)
    · exact Eventually.of_forall fun _ h => (hi h).elim
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b d p) := by unfold rootedZeroSignedLaw; infer_instance
  let _ : IsFiniteMeasure ν := by unfold ν zeroObservedLaw; infer_instance
  let _ (n : ℕ) : IsProbabilityMeasure (rootedSignedLaw b d p (rates n)) := by unfold rootedSignedLaw; infer_instance
  let _ (n : ℕ) : IsFiniteMeasure (μ n) := by unfold μ positiveObservedLaw; infer_instance
  filter_upwards [eventually_all.mpr he] with n hn c hc
  change (∫ z, ‖c (R z)‖^2 ∂μ n) ≤ (1+δ) * (∫ z, ‖c (Z z)‖^2 ∂ν)
  rw [integral_partition_normSq (μ n) R (D.measurable_positive (B := B) L M K slope),
    integral_partition_normSq ν Z (D.measurable_zero (B := B) L M K slope),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change (μ n).real {z | R z = i} * ‖c i‖^2 ≤ (1+δ) * (w i * ‖c i‖^2)
  by_cases hi : 0 < w i
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hn i hi) (sq_nonneg _)
  · have hzero : w i = 0 := le_antisymm (le_of_not_gt hi) measureReal_nonneg
    simp [hc i hzero]

/-- On any fixed finite departure partition, the actual spatial
pairings have an eventual bound by the limiting observed test norm.
Both the rates and the arbitrary whole-sample multipliers are kept. -/
theorem DeparturePartition.eventually_spatialPairing_le {P A : Type*} [MeasurableSpace A]
    [Fintype P] [Fintype A] [MeasurableSingletonClass A]
    (D : DeparturePartition b d P A) (L M K slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrates : ∀ n, (rates n : ℝ) = (ε n)^2)
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ)
    (k : Space d) (Q : ℕ → Finset (Site d)) (a : PhysicalDart d) (ψ : ℕ → Site d → ℂ)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n))
    (hZb : ∀ n z, ‖Z n z‖ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ c : A → ℂ,
      (∀ i, (zeroObservedLaw b d p rank).real {z | D.zero (B := B) L M K slope z = i} = 0 →
        c i = 0) →
      (ε n * B)^d * ‖∑ q ∈ Q n, ψ n q * ∫ z, Z n z *
        c (D.positive (B := B) L M K slope (shiftPositiveObserved (B := B) q (observePositiveSigns rank z))) *
        (rootedGroundedWalkGradient (B := B) L M K slope rank (midpointFourierPayoff k (ε n))
          (shiftDart (cellOffset B q) a) z / (ε n : ℂ)) ∂rootedSignedLaw b d p (rates n)‖ ≤
      ((ε n * B)^d * ∑ q ∈ Q n, ‖ψ n q‖) *
        (Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1) *
          Real.sqrt ((1+δ) * ∫ z, ‖c (D.zero (B := B) L M K slope z)‖^2
            ∂zeroObservedLaw b d p rank)) := by
  have hpos n : 0 < (rates n : ℝ) := by rw [hrates n]; exact pow_pos (hε n) _
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ (n : ℕ) : IsProbabilityMeasure (rootedSignedLaw b d p (rates n)) := by unfold rootedSignedLaw; infer_instance
  let _ (n : ℕ) : IsFiniteMeasure (positiveObservedLaw b d p (rates n) rank) := by
    unfold positiveObservedLaw
    infer_instance
  filter_upwards [D.eventually_normSq_le (B := B) L M K slope rank hr hb p hmiss rates hpos hlim δ hδ]
    with n hn c hc
  let F (z : RootedSignedSample b d) := c (D.positive (B := B) L M K slope z)
  have hF : Measurable F := (measurable_of_countable c).comp
    (D.measurable_positive (B := B) L M K slope)
  have hFi : MemLp F 2 (positiveObservedLaw b d p (rates n) rank) := by
    refine MemLp.of_bound hF.aestronglyMeasurable (∑ i : A, ‖c i‖) (Eventually.of_forall fun z => ?_)
    exact Finset.single_le_sum (fun i _ => norm_nonneg (c i)) (Finset.mem_univ (D.positive (B := B) L M K slope z))
  refine (observedSpatialSlotPairing_le (B := B) L M K slope rank hr hb p (rates n)
    (ε n) (hε n) (hrates n) k (Q n) a (ψ n) (Z n) F (hZ n) (hZb n) hF hFi).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hn c hc)) (Real.sqrt_nonneg _))
    (mul_nonneg (pow_nonneg (mul_nonneg (hε n).le (Nat.cast_nonneg B)) _)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))

/-- Weight of a finite partition's atoms which have zero uncut
observed mass, evaluated at the current positive-cut rate. -/
noncomputable def DeparturePartition.discardedMass {P A : Type*} [MeasurableSpace A]
    [Fintype P] [Fintype A] (D : DeparturePartition b d P A) (L M K slope : ℝ)
    (rank : State d → ℕ) (p : ℝ) (rate : I) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : A =>
    (zeroObservedLaw b d p rank).real {z | D.zero (B := B) L M K slope z = i} = 0),
    (positiveObservedLaw b d p rate rank).real {z | D.positive (B := B) L M K slope z = i}

theorem DeparturePartition.discardedMass_tendsto {P A : Type*} [MeasurableSpace A]
    [Fintype P] [Fintype A] [MeasurableSingletonClass A]
    (D : DeparturePartition b d P A) (L M K slope : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => D.discardedMass (B := B) L M K slope rank p (rates n)) atTop (𝓝 0) := by
  unfold DeparturePartition.discardedMass
  have hsum (i : A) (hi : i ∈ Finset.univ.filter (fun i : A =>
      (zeroObservedLaw b d p rank).real {z | D.zero (B := B) L M K slope z = i} = 0)) :
      Tendsto (fun n => (positiveObservedLaw b d p (rates n) rank).real
        {z | D.positive (B := B) L M K slope z = i}) atTop (𝓝 0) := by
    simpa only [(Finset.mem_filter.mp hi).2] using
      D.atomMass_tendsto (B := B) L M K slope rank hr hb p hmiss rates hpos hlim i
  simpa only [Finset.sum_const_zero] using tendsto_finset_sum _ hsum

end LorentzMirror.Homogenization
