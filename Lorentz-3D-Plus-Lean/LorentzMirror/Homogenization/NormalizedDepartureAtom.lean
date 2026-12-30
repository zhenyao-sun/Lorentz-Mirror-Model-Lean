import LorentzMirror.Homogenization.ObservedDepartureRefinement
import LorentzMirror.Homogenization.SpatialDepartureWeakField

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

private theorem normalizedAtom_dual_bound {A : Type*} [Fintype A]
    (mass : A → ℝ) (hMass : ∀ i, 0 ≤ mass i) (val : A → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ c : A → ℂ, (∀ i, mass i = 0 → c i = 0) →
      ‖∑ i, c i * val i‖ ≤ C * Real.sqrt (∑ i, mass i * ‖c i‖^2)) :
    (∑ i, mass i * ‖val i / (mass i : ℂ)‖^2) ≤ C^2 := by
  let w (i : A) := val i / (mass i : ℂ)
  let S := ∑ i, mass i * ‖w i‖^2
  have hn : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (hMass i) (sq_nonneg _)
  have hc (i : A) (hi : mass i = 0) : star (w i) = 0 := by simp [w,hi]
  have he (i : A) : star (w i) * val i = ((mass i * ‖w i‖^2 : ℝ) : ℂ) := by
    by_cases hi : mass i = 0
    · simp [w,hi]
    · have hne : (mass i : ℂ) ≠ 0 := by exact_mod_cast hi
      have hval : val i = w i * (mass i : ℂ) := by
        rw [show w i = val i / (mass i : ℂ) from rfl,div_mul_cancel₀ _ hne]
      have hsq : star (w i) * w i = (‖w i‖^2 : ℝ) := by
        rw [mul_comm]
        simpa only [Complex.sq_norm,Complex.star_def] using Complex.mul_conj (w i)
      calc
        _ = (star (w i) * w i) * (mass i : ℂ) := by
          rw [mul_assoc,← hval]
        _ = _ := by rw [hsq,Complex.ofReal_mul,mul_comm]
  have huv := h (fun i => star (w i)) hc
  have ht : S ≤ C * Real.sqrt S := by
    have hs : (∑ i, star (w i) * val i) = (S : ℂ) := by
      simp_rw [he]
      exact (Complex.ofReal_sum _ _).symm
    simpa only [hs,Complex.norm_real,Real.norm_of_nonneg hn,norm_star,S] using huv
  have hroot : Real.sqrt S ≤ C := by
    by_contra! hb
    have hz : 0 < Real.sqrt S := hC.trans_lt hb
    have hl := mul_lt_mul_of_pos_right hb hz
    rw [← pow_two,Real.sq_sqrt hn] at hl
    exact not_lt_of_ge ht hl
  exact (Real.sq_sqrt hn).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2)

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]
variable {P A : Type*} [MeasurableSpace A] [Fintype P] [Fintype A] [MeasurableSingletonClass A]

/-- Testing the actual atom expectations by a coefficient vector is
exactly testing the original scaled slot by its finite readout. -/
theorem spatialDepartureAtomExpectation_pairing (D : DeparturePartition b d P A)
    (L M K slope : ℝ) (rank : State d → ℕ) (p : ℝ) (rate : I) (ε : ℝ) (hε : 0 < ε)
    (k : Space d) (a : PhysicalDart d) (Z : RootedSignedSample b d → ℂ) (hZ : Measurable Z)
    (hZb : ∀ z, ‖Z z‖ ≤ 1) (x : Space d) (c : A → ℂ) :
    let q : Site d := fun j => ⌊x j / (ε * B)⌋
    (∑ i, c i * spatialDepartureAtomExpectation (B := B) D L M K slope rank p rate ε k a Z (x,i)) =
      ∫ z, Z z * c (D.positive (B := B) L M K slope
        (shiftPositiveObserved (B := B) q (observePositiveSigns rank z))) *
        (rootedGroundedWalkGradient (B := B) L M K slope rank (midpointFourierPayoff k ε)
          (shiftDart (cellOffset B q) a) z / (ε : ℂ)) ∂rootedSignedLaw b d p rate := by
  intro q
  let μ := rootedSignedLaw b d p rate
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw gridDigitLaw commonSignLaw; infer_instance
  let R (z : RootedSignedSample b d) := D.positive (B := B) L M K slope
    (shiftPositiveObserved (B := B) q (observePositiveSigns rank z))
  let G (z : RootedSignedSample b d) := rootedGroundedWalkGradient (B := B) L M K slope rank
    (midpointFourierPayoff k ε) (shiftDart (cellOffset B q) a) z / (ε : ℂ)
  let H (i : A) (z : RootedSignedSample b d) :=
    c i * (Z z * (if R z = i then 1 else 0) * G z)
  have hmR : Measurable R := (D.measurable_positive (B := B) L M K slope).comp
    (((shiftPositiveTape_preserves (B := B) (b := b) p rate q).measurable).comp
      (measurable_observePositiveSigns rank))
  have hmG : Measurable G := (measurable_rootedGroundedWalkGradient (B := B) L M K slope rank _
    (shiftDart (cellOffset B q) a)).div_const _
  have hI (i : A) : Integrable (H i) μ := by
    have hE : MeasurableSet {z | R z = i} := by
      change MeasurableSet (R ⁻¹' {i})
      exact hmR (measurableSet_singleton i)
    have ht : Measurable (fun z => if R z = i then (1 : ℂ) else 0) :=
      measurable_const.ite hE measurable_const
    have hh : Measurable (H i) := measurable_const.mul ((hZ.mul ht).mul hmG)
    apply Integrable.of_bound hh.aestronglyMeasurable (‖c i‖ * (2/ε))
    refine Eventually.of_forall fun z => ?_
    have hg : ‖G z‖ ≤ 2/ε := by
      unfold G
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hε.le]
      exact div_le_div_of_nonneg_right
        (norm_rootedGroundedWalkGradient_le (B := B) L M K slope rank _
          (fun t => (norm_midpointFourierPayoff k ε t).le) _ z) hε.le
    by_cases hz : R z = i
    · simp only [H,hz,if_true,mul_one,norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (mul_le_of_le_one_left (norm_nonneg _) (hZb z)).trans hg
    · simp [H,hz,show 0 ≤ ‖c i‖ * (2/ε) by positivity]
  change (∑ i, c i * ∫ z, Z z * (if R z = i then 1 else 0) * G z ∂μ) =
    ∫ z, Z z * c (R z) * G z ∂μ
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum (f := H) Finset.univ (fun i _ => hI i)]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change (∑ i, H i z) = Z z * c (R z) * G z
  rw [Finset.sum_eq_single (R z)]
  · simp [H]
    ring
  · intro i _ hi
    simp [H,Ne.symm hi]
  · simp

/-- Normalize the physical tested slot by the mass of its uncut atom.
Division assigns zero to zero-mass atoms. -/
noncomputable def normalizedDepartureSlotField (D : DeparturePartition b d P A)
    (L M K slope : ℝ) (rank : State d → ℕ) (p : ℝ) (rate : I) (ε : ℝ) (k : Space d)
    (a : PhysicalDart d) (Z : RootedSignedSample b d → ℂ) (x : Space d × RootedZeroSignedSample b d) : ℂ :=
  let i := D.zero (B := B) L M K slope x.2
  spatialDepartureAtomExpectation (B := B) D L M K slope rank p rate ε k a Z (x.1,i) /
    ((zeroObservedLaw b d p rank).real {z | D.zero (B := B) L M K slope z = i} : ℂ)

theorem measurable_normalizedDepartureSlotField (D : DeparturePartition b d P A)
    (L M K slope : ℝ) (rank : State d → ℕ) (p : ℝ) (rate : I) (ε : ℝ) (k : Space d)
    (a : PhysicalDart d) (Z : RootedSignedSample b d → ℂ) :
    Measurable (normalizedDepartureSlotField (B := B) D L M K slope rank p rate ε k a Z) := by
  have hD := D.measurable_zero (B := B) L M K slope
  exact ((measurable_spatialDepartureAtomExpectation (B := B) D L M K slope rank p rate ε k a Z).comp
    (measurable_id.prodMap hD)).div
      ((measurable_of_countable (fun i : A =>
        ((zeroObservedLaw b d p rank).real {z | D.zero (B := B) L M K slope z = i} : ℂ))).comp
        (hD.comp measurable_snd))

/-- The actual normalized field has a uniform fiberwise L² bound once
the finite positive-cut atom masses approximate their uncut values. -/
theorem eventually_all_normalizedDepartureSlotField_integral_sq_le (D : DeparturePartition b d P A)
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrates : ∀ n, (rates n : ℝ) = (ε n)^2)
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ)
    (k : Space d) (Z : ℕ → RootedSignedSample b d → ℂ)
    (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1) :
    ∀ᶠ n in atTop, ∀ (a : PhysicalDart d) (x : Space d),
      (∫ z, ‖normalizedDepartureSlotField (B := B) D L M K slope rank p (rates n) (ε n)
        k a (Z n) (x,z)‖^2 ∂zeroObservedLaw b d p rank) ≤
      (1+δ) * ((B : ℝ)^d * (4 * (d : ℝ)) + 1) := by
  have hpos n : 0 < (rates n : ℝ) := by rw [hrates n]; exact pow_pos (hε n) _
  let ν := zeroObservedLaw b d p rank
  let Z₀ := D.zero (B := B) L M K slope
  let C := (B : ℝ)^d * (4 * (d : ℝ)) + 1
  let mass (i : A) := ν.real {z | Z₀ z = i}
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b d p) := by unfold rootedZeroSignedLaw; infer_instance
  let _ : IsFiniteMeasure ν := by unfold ν zeroObservedLaw; infer_instance
  let _ (n : ℕ) : IsProbabilityMeasure (rootedSignedLaw b d p (rates n)) := by unfold rootedSignedLaw; infer_instance
  let _ (n : ℕ) : IsFiniteMeasure (positiveObservedLaw b d p (rates n) rank) := by
    unfold positiveObservedLaw
    infer_instance
  filter_upwards [D.eventually_normSq_le (B := B) L M K slope rank hr hb p hmiss
    rates hpos hlim δ hδ] with n hn a x
  let q : Site d := fun j => ⌊x j / (ε n * B)⌋
  let U (i : A) := spatialDepartureAtomExpectation (B := B) D L M K slope rank
    p (rates n) (ε n) k a (Z n) (x,i)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hδ' : 0 ≤ 1+δ := by linarith
  change (∫ z, ‖U (Z₀ z) / (mass (Z₀ z) : ℂ)‖^2 ∂ν) ≤ (1+δ)*C
  rw [integral_partition_normSq ν Z₀ (D.measurable_zero (B := B) L M K slope) (fun i => U i / (mass i : ℂ))]
  refine (normalizedAtom_dual_bound mass (fun _ => measureReal_nonneg) U
    (Real.sqrt C * Real.sqrt (1+δ)) (by positivity) ?_).trans_eq ?_
  · intro c hc
    let F (z : RootedSignedSample b d) := c (D.positive (B := B) L M K slope z)
    have hF : Measurable F := (measurable_of_countable c).comp
      (D.measurable_positive (B := B) L M K slope)
    have hFi : MemLp F 2 (positiveObservedLaw b d p (rates n) rank) := by
      refine MemLp.of_bound hF.aestronglyMeasurable (∑ i : A, ‖c i‖) (Eventually.of_forall fun z => ?_)
      exact Finset.single_le_sum (fun i _ => norm_nonneg (c i)) (Finset.mem_univ (D.positive (B := B) L M K slope z))
    have hp := observedSpatialSlotPairing_le (B := B) L M K slope rank hr hb p (rates n)
      (ε n) (hε n) (hrates n) k ({q} : Finset (Site d)) a (fun _ => 1) (Z n) F (hZ n) (hZb n) hF hFi
    simp only [Finset.sum_singleton,one_mul,norm_one,mul_one] at hp
    have hσ : 0 < (ε n * (B : ℝ))^d := pow_pos (mul_pos (hε n) (by exact_mod_cast NeZero.pos B)) _
    have hpair := le_of_mul_le_mul_left hp hσ
    have hN := hn c hc
    rw [integral_partition_normSq ν Z₀ (D.measurable_zero (B := B) L M K slope) c] at hN
    rw [show (∑ i, c i * U i) = _ from spatialDepartureAtomExpectation_pairing
      (B := B) D L M K slope rank p (rates n) (ε n) (hε n) k a (Z n) (hZ n) (hZb n) x c]
    exact hpair.trans (by
      rw [mul_assoc,← Real.sqrt_mul hδ']
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN) (Real.sqrt_nonneg _))
  · rw [mul_pow,Real.sq_sqrt hC,Real.sq_sqrt hδ',mul_comm]


/-- The uniform energy estimate specialized to one physical departure. -/
theorem eventually_normalizedDepartureSlotField_integral_sq_le (D : DeparturePartition b d P A)
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrates : ∀ n, (rates n : ℝ) = (ε n)^2)
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ)
    (k : Space d) (a : PhysicalDart d) (Z : ℕ → RootedSignedSample b d → ℂ)
    (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1) :
    ∀ᶠ n in atTop, ∀ x : Space d,
      (∫ z, ‖normalizedDepartureSlotField (B := B) D L M K slope rank p (rates n) (ε n)
        k a (Z n) (x,z)‖^2 ∂zeroObservedLaw b d p rank) ≤
      (1+δ) * ((B : ℝ)^d * (4 * (d : ℝ)) + 1) :=
  (eventually_all_normalizedDepartureSlotField_integral_sq_le (B := B) D L M K slope rank hr hb p
    hmiss rates ε hε hrates hlim δ hδ k Z hZ hZb).mono fun _ h => h a


/-- Pairing the normalized field with an uncut finite observation
recovers the actual positive-cut atom expectations. The only dropped
terms are the atoms of exactly zero uncut mass. -/
theorem normalizedDepartureSlotField_pairing (D : DeparturePartition b d P A)
    (L M K slope : ℝ) (rank : State d → ℕ) (p : ℝ) (rate : I) (ε : ℝ) (k : Space d)
    (a : PhysicalDart d) (Z : RootedSignedSample b d → ℂ) (x : Space d) (c : A → ℂ) :
    let μ := zeroObservedLaw b d p rank
    let R := D.zero (B := B) L M K slope
    let mass (i : A) := μ.real {z | R z = i}
    (∫ z, c (R z) * normalizedDepartureSlotField (B := B) D L M K slope rank p rate ε k a Z (x,z) ∂μ) =
      ∑ i, (if mass i = 0 then 0 else c i) *
        spatialDepartureAtomExpectation (B := B) D L M K slope rank p rate ε k a Z (x,i) := by
  intro μ R mass
  let u (i : A) := spatialDepartureAtomExpectation (B := B) D L M K slope rank p rate ε k a Z (x,i)
  let F (i : A) := c i * (u i / (mass i : ℂ))
  have hR := D.measurable_zero (B := B) L M K slope
  have hF : Measurable F := measurable_of_countable F
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b d p) := by unfold rootedZeroSignedLaw; infer_instance
  let _ : IsFiniteMeasure μ := by unfold μ zeroObservedLaw; infer_instance
  have hI : Integrable F (μ.map R) := Integrable.of_finite
  change (∫ z, F (R z) ∂μ) = ∑ i, (if mass i = 0 then 0 else c i) * u i
  rw [← integral_map hR.aemeasurable hF.aestronglyMeasurable,integral_fintype hI]
  apply Finset.sum_congr rfl
  intro i _
  have he : (μ.map R).real {i} = mass i := by
    rw [measureReal_def,Measure.map_apply hR (measurableSet_singleton i)]
    rfl
  rw [he,Complex.real_smul]
  by_cases hi : mass i = 0
  · simp [hi]
  · rw [if_neg hi]
    unfold F
    have hn : (mass i : ℂ) ≠ 0 := by exact_mod_cast hi
    calc
      (mass i : ℂ) * (c i * (u i / (mass i : ℂ))) =
          c i * ((u i / (mass i : ℂ)) * (mass i : ℂ)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hn]


/-- The discrepancy of a normalized test is charged only to the
positive-cut mass of observation atoms which are null at zero cut. -/
theorem normalizedDepartureSlotField_pairing_error_le (D : DeparturePartition b d P A)
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
    (k : Space d) (a : PhysicalDart d) (Z : RootedSignedSample b d → ℂ) (hZ : Measurable Z)
    (hZb : ∀ z, ‖Z z‖ ≤ 1) (x : Space d) (c : A → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ i, ‖c i‖ ≤ C) :
    ‖(∑ i, c i * spatialDepartureAtomExpectation (B := B) D L M K slope rank p rate ε k a Z (x,i)) -
        ∫ z, c (D.zero (B := B) L M K slope z) *
          normalizedDepartureSlotField (B := B) D L M K slope rank p rate ε k a Z (x,z)
            ∂zeroObservedLaw b d p rank‖ ≤
      Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1) *
        Real.sqrt (D.discardedMass (B := B) L M K slope rank p rate * C^2) := by
  let μ := positiveObservedLaw b d p rate rank
  let ν := zeroObservedLaw b d p rank
  let R := D.positive (B := B) L M K slope
  let R₀ := D.zero (B := B) L M K slope
  let zeroMass (i : A) := ν.real {z | R₀ z = i} = 0
  let keep (i : A) := if zeroMass i then 0 else c i
  let drop (i : A) := if zeroMass i then c i else 0
  let u (i : A) := spatialDepartureAtomExpectation (B := B) D L M K slope rank p rate ε k a Z (x,i)
  let q : Site d := fun j => ⌊x j / (ε * B)⌋
  have he := normalizedDepartureSlotField_pairing (B := B) D L M K slope rank p rate ε k a Z x c
  change (∫ z, c (R₀ z) * normalizedDepartureSlotField (B := B) D L M K slope rank p rate ε k a Z
    (x,z) ∂ν) = ∑ i, keep i * u i at he
  change ‖(∑ i, c i * u i) - ∫ z, c (R₀ z) *
    normalizedDepartureSlotField (B := B) D L M K slope rank p rate ε k a Z (x,z) ∂ν‖ ≤ _
  rw [he,← Finset.sum_sub_distrib]
  have hd : (∑ i, (c i * u i - keep i * u i)) = ∑ i, drop i * u i := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : zeroMass i <;> simp [keep,drop,hi]
  rw [hd,show (∑ i, drop i * u i) = _ from spatialDepartureAtomExpectation_pairing
    (B := B) D L M K slope rank p rate ε hε k a Z hZ hZb x drop]
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedSignedLaw b d p rate) := by unfold rootedSignedLaw; infer_instance
  let _ : IsFiniteMeasure μ := by unfold μ positiveObservedLaw; infer_instance
  let F (z : RootedSignedSample b d) := drop (R z)
  have hF : Measurable F := (measurable_of_countable drop).comp (D.measurable_positive (B := B) L M K slope)
  have hFi : MemLp F 2 μ := by
    refine MemLp.of_bound hF.aestronglyMeasurable C (Eventually.of_forall fun z => ?_)
    by_cases h : zeroMass (R z) <;> simp [F,drop,h,hc (R z),hC]
  have hN : (∫ z, ‖F z‖^2 ∂μ) ≤ D.discardedMass (B := B) L M K slope rank p rate * C^2 := by
    change (∫ z, ‖drop (R z)‖^2 ∂μ) ≤ _
    rw [integral_partition_normSq μ R (D.measurable_positive (B := B) L M K slope) drop]
    change (∑ i, μ.real {z | R z = i} * ‖drop i‖^2) ≤
      (∑ i ∈ Finset.univ.filter zeroMass, μ.real {z | R z = i}) * C^2
    rw [Finset.sum_mul,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    change μ.real {z | R z = i} * ‖drop i‖^2 ≤
      if zeroMass i then μ.real {z | R z = i} * C^2 else 0
    by_cases hi : zeroMass i
    · simp only [hi,drop,ite_true]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc i) _) measureReal_nonneg
    · simp [hi,drop]
  have hp := observedSpatialSlotPairing_le (B := B) L M K slope rank hr hb p rate ε hε
    hrate k ({q} : Finset (Site d)) a (fun _ => 1) Z F hZ hZb hF hFi
  simp only [Finset.sum_singleton,one_mul,norm_one,mul_one] at hp
  have hσ : 0 < (ε * (B : ℝ))^d := pow_pos (mul_pos hε (by exact_mod_cast NeZero.pos B)) _
  exact (le_of_mul_le_mul_left hp hσ).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN) (Real.sqrt_nonneg _))

end LorentzMirror.Homogenization
