import LorentzMirror.Homogenization.PhysicalFluxObservedCylinder

open MeasureTheory Filter
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- The observed coefficient of an actual core departure in the
leading sum. The displacement and stationary current are evaluated
in the same original physical slot. -/
noncomputable def observedAffineCoreCoefficient (L M K h : ℝ) (a : State d) (i : Fin d)
    (J : RootedSignedSample b d → ℝ) (z : RootedSignedSample b d) : ℝ :=
  positiveObservedCoreDepartureDisplacement (B := B) L M K h a i z + J z

/-- The exact uncut coefficient has the same frozen geometry and the
actual uncut outgoing flag. -/
noncomputable def zeroObservedAffineCoreCoefficient (L M K h : ℝ) (a : State d) (i : Fin d)
    (J : RootedZeroSignedSample b d → ℝ) (z : RootedZeroSignedSample b d) : ℝ :=
  zeroCoreDepartureDisplacement (B := B) L M K h a i z.1
    (zeroObservedOutgoing (B := B) L M K h a z) + J z

/-- Transfer the combined actual affine approximation to the
observed laws using the original stationary realizations of both
resolved currents. The two errors are for the same cylinder. -/
theorem exists_observedAffineDepartureCylinder
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (rates : ℕ → I) (a : State d) (i : Fin d)
    (J : ℕ → RootedSignedSample b d → ℝ) (J₀ : RootedZeroSignedSample b d → ℝ)
    (H : ℕ → RootedSignedSample b d → ℝ) (H₀ : RootedZeroSignedSample b d → ℝ)
    (hH : ∀ n, Measurable (H n)) (hH₀ : Measurable H₀)
    (hJ : ∀ n, H n ∘ observePositiveSigns rank =ᵐ[rootedSignedLaw b d p (rates n)] J n)
    (hJ₀ : H₀ ∘ observeZeroSigns rank =ᵐ[rootedZeroSignedLaw b d p] J₀)
    (F G : RealDepartureCylinder b d) (e : ℝ≥0∞)
    (hD₀ : eLpNorm (fun z => zeroCoreDepartureDisplacement (B := B) L M K h a i z.1
      (rootedZeroOutgoing (B := B) L M K h rank a z) - F.zero (B := B) L M K h rank z)
      2 (rootedZeroSignedLaw b d p) ≤ e)
    (hG₀ : eLpNorm (J₀ - G.zero (B := B) L M K h rank) 2 (rootedZeroSignedLaw b d p) ≤ e)
    (hD : ∀ᶠ n in atTop, eLpNorm (rootedCoreDepartureDisplacement (B := B) L M K h rank a i -
      F.positive (B := B) L M K h rank) 2 (rootedSignedLaw b d p (rates n)) ≤ e)
    (hG : ∀ᶠ n in atTop, eLpNorm (J n - G.positive (B := B) L M K h rank) 2
      (rootedSignedLaw b d p (rates n)) ≤ e) :
    let A n := observedAffineCoreCoefficient (B := B) L M K h a i (H n)
    let A₀ := zeroObservedAffineCoreCoefficient (B := B) L M K h a i H₀
    eLpNorm (A₀ - (F.add G).zeroObserved (B := B) L M K h) 2 (zeroObservedLaw b d p rank) ≤ e+e ∧
      ∀ᶠ n in atTop, eLpNorm (A n - (F.add G).positiveObserved (B := B) L M K h) 2
        (positiveObservedLaw b d p (rates n) rank) ≤ e+e := by
  intro A A₀
  let D := rootedCoreDepartureDisplacement (B := B) (b := b) L M K h rank a i
  let D₀ (z : RootedZeroSignedSample b d) :=
    zeroCoreDepartureDisplacement (B := B) L M K h a i z.1 (rootedZeroOutgoing (B := B) L M K h rank a z)
  have hmA (n : ℕ) : Measurable (A n) :=
    (measurable_positiveObservedCoreDepartureDisplacement (B := B) L M K h a i).add (hH n)
  have hmA₀ : Measurable A₀ :=
    ((measurable_zeroCoreDepartureDisplacement (B := B) L M K h a i).comp
      (measurable_fst.prodMk (measurable_zeroObservedOutgoing (B := B) (b := b) L M K h a))).add hH₀
  have hpull (n : ℕ) :
      A n ∘ observePositiveSigns rank =ᵐ[rootedSignedLaw b d p (rates n)] D + J n := by
    filter_upwards [hJ n] with z hz
    change positiveObservedCoreDepartureDisplacement (B := B) L M K h a i (observePositiveSigns rank z) +
      (H n ∘ observePositiveSigns rank) z = D z + J n z
    rw [positiveObservedCoreDepartureDisplacement_pullback,hz]
  have hpull₀ :
      A₀ ∘ observeZeroSigns rank =ᵐ[rootedZeroSignedLaw b d p] D₀ + J₀ := by
    filter_upwards [hJ₀] with z hz
    have he : zeroObservedOutgoing (B := B) L M K h a (observeZeroSigns rank z) =
        rootedZeroOutgoing (B := B) L M K h rank a z := by
      apply Bool.eq_iff_iff.mpr
      simp only [zeroObservedOutgoing,zeroOutgoing,observeZeroSigns,rootedZeroOutgoing,
        decide_eq_true_eq,Bool.and_eq_true]
      exact ⟨@of_decide_eq_true _ (Classical.propDecidable _), @decide_eq_true _ (Classical.propDecidable _)⟩
    change zeroCoreDepartureDisplacement (B := B) L M K h a i z.1
      (zeroObservedOutgoing (B := B) L M K h a (observeZeroSigns rank z)) +
      (H₀ ∘ observeZeroSigns rank) z = D₀ z + J₀ z
    rw [he,hz]
  obtain ⟨h₁,h₂⟩ := rootedAffineCoefficient_cylinderL2_le (B := B) L M K h p rank rates D D₀
    J J₀ F G e e hD₀ hG₀ hD hG
  refine ⟨?_,?_⟩
  · rw [(rootedAffineCylinder_observedL2_eq (B := B) L M K h p rank hr (rates 0)
      (F.add G) (A 0) A₀ (hmA 0) hmA₀).2]
    exact (eLpNorm_congr_ae (hpull₀.sub (EventuallyEq.rfl))).trans_le h₁
  · filter_upwards [h₂] with n hn
    rw [(rootedAffineCylinder_observedL2_eq (B := B) L M K h p rank hr (rates n)
      (F.add G) (A n) A₀ (hmA n) hmA₀).1]
    exact (eLpNorm_congr_ae ((hpull n).sub (EventuallyEq.rfl))).trans_le hn

/-- The actual current plus displacement has jointly accurate
bounded cylinders on the two observed laws. Both source estimates
are the checked original physical approximations. -/
theorem exists_observedAffineSourceCylinder_near
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ q : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h q) = 0)
    (a : State d) (i : Fin d)
    (S : ℕ → Finset (State d)) (hS : ∀ q, ∀ᶠ n in atTop, q ∈ S n)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (N : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (M₀ : ℕ → ℝ) (hM : ∀ j, 0 ≤ M₀ j)
    (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (J₀ : Lp ℝ 2 (rootedZeroSignedLaw b d p))
    (J : (n : ℕ) → Lp ℝ 2 (rootedSignedLaw b d p (rates n)))
    (h₀ : Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (M₀ j) ∘ rootedZeroPolynomialAt (B := B)
      L M K h rank a i (N j) (c j)) - (J₀ : _ → ℝ)) 2 (rootedZeroSignedLaw b d p)) atTop (𝓝 0))
    (hR : ∀ n j, eLpNorm ((J n : _ → ℝ) - clipIncidenceCurrent (M₀ j) ∘ rootedInfinitePolynomialAt (B := B)
      L M K h rank a i (N j) (c j)) 2 (rootedSignedLaw b d p (rates n)) ≤ δ j)
    (H : ℕ → RootedSignedSample b d → ℝ) (H₀ : RootedZeroSignedSample b d → ℝ)
    (hH : ∀ n, Measurable (H n)) (hH₀ : Measurable H₀)
    (hJ : ∀ n, H n ∘ observePositiveSigns rank =ᵐ[rootedSignedLaw b d p (rates n)] J n)
    (hJ₀ : H₀ ∘ observeZeroSigns rank =ᵐ[rootedZeroSignedLaw b d p] J₀)
    (A : ℝ≥0∞) (hAfin : A ≠ ∞)
    (hA : ∀ n, (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B)
      L M K h rank (.inl a) i 4 z) ∂rootedSignedLaw b d p (rates n)) ≤ A)
    (ρ : ℝ) (hρ : 0 < ρ) :
    let F n := observedAffineCoreCoefficient (B := B) L M K h a i (H n)
    let F₀ := zeroObservedAffineCoreCoefficient (B := B) L M K h a i H₀
    ∃ C : RealDepartureCylinder b d,
      eLpNorm (F₀ - C.zeroObserved (B := B) L M K h) 2 (zeroObservedLaw b d p rank) ≤ ENNReal.ofReal (4*ρ) ∧
      ∀ᶠ n in atTop, eLpNorm (F n - C.positiveObserved (B := B) L M K h) 2
        (positiveObservedLaw b d p (rates n) rank) ≤ ENNReal.ofReal (4*ρ) := by
  intro F F₀
  obtain ⟨Cd,hd₀,hd⟩ := exists_displacementDepartureCylinder (B := B) L M K h p rank hr hb hmiss
    rates hpos hlim a i A hAfin hA ρ hρ
  obtain ⟨Cj,hj₀,hj⟩ := exists_currentDepartureCylinder (B := B) L M K h p rank hr hb hmiss
    a i S hS rates hpos hlim N c M₀ hM δ hδ J₀ J h₀ hR ρ hρ
  have hd₀' := hd₀.trans (ENNReal.ofReal_le_ofReal (by linarith : ρ ≤ 2*ρ))
  obtain ⟨h₀',h'⟩ := exists_observedAffineDepartureCylinder (B := B) L M K h p rank hr rates a i
    (fun n => (J n : _ → ℝ)) (J₀ : _ → ℝ) H H₀ hH hH₀ hJ hJ₀ Cd Cj _ hd₀' hj₀ hd hj
  have he : ENNReal.ofReal (2*ρ) + ENNReal.ofReal (2*ρ) = ENNReal.ofReal (4*ρ) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  exact ⟨Cd.add Cj,h₀'.trans_eq he,h'.mono fun _ hn => hn.trans_eq he⟩


private theorem memLp_two_of_fourth_lintegral_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Ω → ℝ) (hF : Measurable F)
    (hfour : (∫⁻ z, ENNReal.ofReal (|F z|^4) ∂μ) < ∞) : MemLp F 2 μ := by
  apply (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr
  refine ⟨(hF.pow_const 2).aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg (F z))).mpr
  have h := lintegral_mono (μ := μ) (f := fun z => ENNReal.ofReal ((F z)^2))
    (g := fun z => 1 + ENNReal.ofReal (|F z|^4))
    (fun z => by
      have he : (F z)^2 ≤ 1 + |F z|^4 := by
        rw [show |F z|^4 = (|F z|^2)^2 by ring,sq_abs]
        nlinarith [sq_nonneg ((F z)^2 - 1)]
      have hh := ENNReal.ofReal_le_ofReal he
      rw [ENNReal.ofReal_add (by norm_num) (pow_nonneg (abs_nonneg _) _),ENNReal.ofReal_one] at hh
      exact hh)
  refine h.trans_lt ?_
  rw [lintegral_add_left measurable_const,lintegral_const,one_mul]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,hfour⟩

/-- Both genuine affine coefficient fields are square integrable
under the same original observed laws, by the checked source
fourth moments and the actual current representatives. -/
theorem observedAffineCoreCoefficient_memLp (L M K h p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ q : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h q) = 0)
    (a : State d) (i : Fin d) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (H : (n : ℕ) → Lp ℝ 2 (positiveObservedLaw b d p (rates n) rank))
    (H₀ : Lp ℝ 2 (zeroObservedLaw b d p rank))
    (A : ℝ≥0∞) (hAfin : A < ∞)
    (hA : ∀ n, (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B)
      L M K h rank (.inl a) i 4 z) ∂rootedSignedLaw b d p (rates n)) ≤ A) :
    (∀ n, MemLp (observedAffineCoreCoefficient (B := B) L M K h a i (H n)) 2
      (positiveObservedLaw b d p (rates n) rank)) ∧
    MemLp (zeroObservedAffineCoreCoefficient (B := B) L M K h a i H₀) 2 (zeroObservedLaw b d p rank) := by
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  constructor
  · intro n
    let μ := rootedSignedLaw b d p (rates n)
    let ν := positiveObservedLaw b d p (rates n) rank
    let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
    have ho := observePositiveSigns_preserves (b := b) p (rates n) rank
    let _ : IsProbabilityMeasure ν := ⟨by
      change (positiveObservedLaw b d p (rates n) rank) Set.univ = 1
      rw [← ho.map_eq,Measure.map_apply ho.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
    let D := positiveObservedCoreDepartureDisplacement (B := B) (b := b) L M K h a i
    have hm : Measurable D := measurable_positiveObservedCoreDepartureDisplacement L M K h a i
    have he (z : RootedSignedSample b d) : |D (observePositiveSigns rank z)|^4 =
        rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inl a) i 4 z := by
      unfold D
      rw [positiveObservedCoreDepartureDisplacement_pullback]
      unfold rootedCoreDepartureDisplacement rootedInfiniteFluxSlotMoment
      split
      · rfl
      · norm_num
    have hf := ho.lintegral_comp ((continuous_abs.measurable.comp hm).pow_const 4).ennreal_ofReal
    change (∫⁻ z, ENNReal.ofReal (|D (observePositiveSigns rank z)|^4) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (|D z|^4) ∂ν at hf
    simp_rw [he] at hf
    exact (memLp_two_of_fourth_lintegral_lt_top ν D hm (hf ▸ (hA n).trans_lt hAfin)).add (Lp.memLp (H n))
  · let μ := rootedZeroSignedLaw b d p
    let ν := zeroObservedLaw b d p rank
    let _ : IsProbabilityMeasure ν := by unfold ν zeroObservedLaw rootedZeroSignedLaw; infer_instance
    let D₀ (z : RootedZeroSignedSample b d) := zeroCoreDepartureDisplacement (B := B) L M K h a i z.1
      (zeroObservedOutgoing (B := B) L M K h a z)
    have hm : Measurable D₀ := (measurable_zeroCoreDepartureDisplacement (B := B) L M K h a i).comp
      (measurable_fst.prodMk (measurable_zeroObservedOutgoing (B := B) (b := b) L M K h a))
    have he (z : RootedZeroSignedSample b d) :
        zeroObservedOutgoing (B := B) L M K h a (observeZeroSigns rank z) =
          rootedZeroOutgoing (B := B) L M K h rank a z := by
      apply Bool.eq_iff_iff.mpr
      simp only [zeroObservedOutgoing,zeroOutgoing,observeZeroSigns,rootedZeroOutgoing,
        decide_eq_true_eq,Bool.and_eq_true]
      exact ⟨@of_decide_eq_true _ (Classical.propDecidable _), @decide_eq_true _ (Classical.propDecidable _)⟩
    have ho := observeZeroSigns_preserves (b := b) p rank hr
    have hf := ho.lintegral_comp ((continuous_abs.measurable.comp hm).pow_const 4).ennreal_ofReal
    change (∫⁻ z, ENNReal.ofReal (|D₀ (observeZeroSigns rank z)|^4) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (|D₀ z|^4) ∂ν at hf
    have ha := rootedZeroDepartureDisplacement_fourth_le (B := B) L M K h p rank hr hb hmiss
      rates hpos hlim a i A hA
    have hfour : (∫⁻ z, ENNReal.ofReal (|D₀ z|^4) ∂ν) < ∞ := by
      rw [← hf]
      simp only [D₀,he]
      exact ha.trans_lt hAfin
    exact (memLp_two_of_fourth_lintegral_lt_top ν D₀ hm hfour).add (Lp.memLp H₀)


/-- The actual affine coefficient has the same whole-cell covariance
as the signed current and the exact reported physical displacement. -/
theorem ae_observedAffineCoreCoefficient_shift (L M K h p : ℝ)
    (rate : I) (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (q : Site d) (ref : Port d)
    (i : Fin d) (H : State d → RootedSignedSample b d → ℝ)
    (hH : ∀ a, ∀ᵐ z ∂positiveObservedLaw b d p rate rank,
      H a (shiftPositiveObserved (B := B) q z) = H (shiftState (cellOffset B q) a) z) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank, ∀ a,
      observedAffineCoreCoefficient (B := B) L M K h a i (H a) (shiftPositiveObserved (B := B) q z) =
        observedAffineCoreCoefficient (B := B) L M K h (shiftState (cellOffset B q) a) i
          (H (shiftState (cellOffset B q) a)) z := by
  filter_upwards [ae_positiveObservedCoreDepartureDisplacement_shift (B := B) L M K h p rate
    hpos rank hr hb q ref,ae_all_iff.mpr hH] with z hd hj
  intro a
  unfold observedAffineCoreCoefficient
  rw [hd a i,hj a]


end LorentzMirror.Homogenization
