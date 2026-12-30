import LorentzMirror.Homogenization.NormalizedDepartureAtom

open Filter MeasureTheory Set TopologicalSpace
open scoped Classical ENNReal BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

private theorem norm_sq_Lp_eq_integral {α : Type*} [MeasurableSpace α] (μ : Measure α) (u : Lp ℂ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def]
  change Complex.reCLM (∫ x, inner ℂ (u x) (u x) ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) u u)]
  exact integral_congr_ae (Eventually.of_forall fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (u x))

/-- Each actual normalized atomic field is square integrable on a
finite spatial observation and the original uncut sample. -/
theorem memLp_normalizedDepartureSlotField {P A : Type*} [Fintype P] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : DeparturePartition b d P A) (L M K slope : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I) (ε : ℝ)
    (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (τ : Measure (Space d)) [IsFiniteMeasure τ]
    (k : Space d) (a : PhysicalDart d) (Z : RootedSignedSample b d → ℂ)
    (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1) :
    MemLp (normalizedDepartureSlotField (B := B) D L M K slope rank p rate ε k a Z)
      2 (τ.prod (zeroObservedLaw b d p rank)) := by
  let μ₀ := zeroObservedLaw b d p rank
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b d p) := by unfold rootedZeroSignedLaw; infer_instance
  let _ : IsFiniteMeasure μ₀ := by unfold μ₀ zeroObservedLaw; infer_instance
  let mass (i : A) := μ₀.real {z | D.zero (B := B) L M K slope z = i}
  let C := Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1)
  refine MemLp.of_bound (measurable_normalizedDepartureSlotField (B := B) D L M K slope
    rank p rate ε k a Z).aestronglyMeasurable (C * ∑ i : A, (mass i)⁻¹)
    (Eventually.of_forall fun v => ?_)
  let i := D.zero (B := B) L M K slope v.2
  change ‖spatialDepartureAtomExpectation (B := B) D L M K slope rank p rate ε k a Z
    (v.1,i) / (mass i : ℂ)‖ ≤ _
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg measureReal_nonneg,div_eq_mul_inv]
  exact mul_le_mul
    (norm_spatialDepartureAtomExpectation_le (B := B) D L M K slope rank hr hb p rate ε hε hrate
      k a Z hZ hZb (v.1,i))
    (Finset.single_le_sum (f := fun j => (mass j)⁻¹) (fun j _ => inv_nonneg.mpr measureReal_nonneg) (Finset.mem_univ i))
    (inv_nonneg.mpr measureReal_nonneg) (Real.sqrt_nonneg _)

/-- Simultaneous weak compactness in a countable uniformly bounded
family, using the compact metrizable weak dual balls. -/
private theorem countable_spatialHilbert_subsequence {H S : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    [Countable S] (u : ℕ → S → H) (C : ℝ) (hC : ∀ n i, ‖u n i‖ ≤ C) :
    ∃ (r : ℕ → ℕ) (w : S → H), StrictMono r ∧
      ∀ i (g : H), Tendsto (fun n => inner ℂ (u (r n) i) g) atTop (𝓝 (inner ℂ (w i) g)) := by
  let K := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H) C
  have hK : IsCompact K := WeakDual.isCompact_closedBall _ _
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : MetrizableSpace K := WeakDual.metrizable_of_isCompact ℂ H K hK
  let U (n : ℕ) (i : S) : K := ⟨(InnerProductSpace.toDual ℂ H (u n i)).toWeakDual,by
    change InnerProductSpace.toDual ℂ H (u n i) ∈ Metric.closedBall (0 : StrongDual ℂ H) C
    simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero,LinearIsometryEquiv.norm_map] using hC n i⟩
  obtain ⟨z,_,r,hr,hlim⟩ := (isCompact_univ : IsCompact (univ : Set (S → K))).isSeqCompact
    (fun n => show U n ∈ univ from mem_univ _)
  let w (i : S) := (InnerProductSpace.toDual ℂ H).symm (z i).val.toStrongDual
  refine ⟨r,w,hr,fun i g => ?_⟩
  have hcont : Continuous (fun v : S → K => (v i).val g) :=
    (WeakDual.eval_continuous g).comp (continuous_subtype_val.comp (continuous_apply i))
  have h := hcont.continuousAt.tendsto.comp hlim
  change Tendsto (fun n => InnerProductSpace.toDual ℂ H (u (r n) i) g) atTop
    (𝓝 ((z i).val.toStrongDual g)) at h
  simpa only [w,InnerProductSpace.toDual_apply_apply,InnerProductSpace.toDual_symm_apply] using h

set_option maxHeartbeats 800000 in
/-- The normalized fields of a countable family of physical slots for one prescribed sequence of
finite departure observations admit a single weak subsequence in L²
on the product of space and the original signed law. The anchor
expectation and the original multiplier converge on the same subsequence. -/
theorem normalizedDepartureFamilyAndAnchor_common_subsequence_withEnergy
    {S : Type*} [Countable S] {P A : ℕ → Type*} [∀ m, Fintype (P m)] [∀ m, Fintype (A m)]
    [∀ m, MeasurableSpace (A m)] [∀ m, MeasurableSingletonClass (A m)]
    (D : ∀ m, DeparturePartition b d (P m) (A m))
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrates : ∀ n, (rates n : ℝ) = (ε n)^2)
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (k : Space d) (a : S → PhysicalDart d) (port : Port d)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1) :
    let μ₀ := zeroObservedLaw b d p rank
    ∃ (r m : ℕ → ℕ) (w : S → Lp ℂ 2 (τ.prod μ₀)) (u : Lp ℂ 2 τ) (z₀ : ℂ),
      StrictMono r ∧ StrictMono m ∧ (∀ᵐ x ∂τ, ‖u x‖ ≤ 1) ∧ ‖z₀‖ ≤ 1 ∧
      Tendsto (fun n => ∫ z, Z (r n) z ∂rootedSignedLaw b d p (rates (r n))) atTop (𝓝 z₀) ∧
      Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K slope rank p (rates (r n)))
        atTop (𝓝 0) ∧
      (∀ i, ‖w i‖ ≤ Real.sqrt (2 * ((B : ℝ)^d * (4 * (d : ℝ)) + 1) * τ.real univ)) ∧
      (∀ i (g : Lp ℂ 2 (τ.prod μ₀)), Tendsto (fun n => ∫ v,
        star (normalizedDepartureSlotField (B := B) (D (m n)) L M K slope rank p
          (rates (r n)) (ε (r n)) k (a i) (Z (r n)) v) * g v ∂τ.prod μ₀)
        atTop (𝓝 (inner ℂ (w i) g))) ∧
      ∀ g : Lp ℂ 2 τ, Tendsto (fun n => ∫ x, star (spatialAnchorExpectation (B := B)
        L M K slope rank (rootedSignedLaw b d p (rates (r n))) (midpointFourierPayoff k (ε (r n)))
        port (ε (r n) * B) (Z (r n)) x) * g x ∂τ) atTop (𝓝 (inner ℂ u g)) := by
  intro μ₀
  let C := (2 : ℝ) * ((B : ℝ)^d * (4 * (d : ℝ)) + 1)
  have hpos (n : ℕ) : 0 < (rates n : ℝ) := by rw [hrates n]; exact pow_pos (hε n) _
  have htail (m : ℕ) := eventually_all_normalizedDepartureSlotField_integral_sq_le (B := B)
    (D m) L M K slope rank hr hb p hmiss rates ε hε hrates hlim 1 zero_lt_one k Z hZ hZb
  have hCut (m : ℕ) : ∃ N, ∀ n ≥ N,
      (D m).discardedMass (B := B) L M K slope rank p (rates n) ≤ 1/((m : ℝ)+1) ∧
      ∀ (i : S) (x : Space d),
      (∫ z, ‖normalizedDepartureSlotField (B := B) (D m) L M K slope rank p (rates n) (ε n)
        k (a i) (Z n) (x,z)‖^2 ∂μ₀) ≤ C := by
    apply eventually_atTop.mp
    have hd := (D m).discardedMass_tendsto (B := B) L M K slope rank hr hb p hmiss rates hpos hlim
    filter_upwards [hd.eventually_lt_const (show (0 : ℝ) < 1/((m : ℝ)+1) by positivity),htail m]
      with n hn ht
    exact ⟨hn.le,fun i x => by simpa only [C,one_add_one_eq_two] using ht (a i) x⟩
  choose N hN using hCut
  let R : ℕ → ℕ := Nat.rec (N 0) (fun m r => max (r+1) (N (m+1)))
  have hR : StrictMono R := strictMono_nat_of_lt_succ fun m =>
    lt_of_lt_of_le (Nat.lt_succ_self (R m)) (le_max_left _ _)
  have hNR (m : ℕ) : N m ≤ R m := by
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hdrop : Tendsto (fun m =>
      (D m).discardedMass (B := B) L M K slope rank p (rates (R m))) atTop (𝓝 0) := by
    apply squeeze_zero (fun m => ?_) (fun m => (hN m (R m) (hNR m)).1)
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact Finset.sum_nonneg fun _ _ => measureReal_nonneg
  let W (m : ℕ) (i : S) := normalizedDepartureSlotField (B := B) (D m) L M K slope rank p
    (rates (R m)) (ε (R m)) k (a i) (Z (R m))
  obtain ⟨T,hT,hgen,_⟩ := exists_countableDepartureCylinderGenerators (b := b) (d := d)
  let _ : MeasurableSpace.CountablyGenerated (RootedZeroSignedSample b d) := ⟨T,hT,hgen.symm⟩
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b d p) := by unfold rootedZeroSignedLaw; infer_instance
  let _ : IsFiniteMeasure μ₀ := by unfold μ₀ zeroObservedLaw; infer_instance
  let _ (n : ℕ) : IsProbabilityMeasure (rootedSignedLaw b d p (rates n)) := by unfold rootedSignedLaw; infer_instance
  have hM (m : ℕ) (i : S) : MemLp (W m i) 2 (τ.prod μ₀) :=
    memLp_normalizedDepartureSlotField (B := B) (D m) L M K slope rank hr hb p
      (rates (R m)) (ε (R m)) (hε (R m)) (hrates (R m)) τ k (a i) (Z (R m)) (hZ (R m)) (hZb (R m))
  let U (m : ℕ) (i : S) := (hM m i).toLp (W m i)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hBound (m : ℕ) (i : S) : ‖U m i‖ ≤ Real.sqrt (C * τ.real univ) := by
    have hSq : ‖U m i‖^2 ≤ C * τ.real univ := by
      rw [norm_sq_Lp_eq_integral]
      have he : (∫ v, ‖U m i v‖^2 ∂τ.prod μ₀) = ∫ v, ‖W m i v‖^2 ∂τ.prod μ₀ := by
        apply integral_congr_ae
        filter_upwards [MemLp.coeFn_toLp (hM m i)] with v hv
        rw [hv]
      rw [he]
      have hI := (memLp_two_iff_integrable_sq_norm (hM m i).aestronglyMeasurable).mp (hM m i)
      rw [integral_prod _ hI]
      exact (integral_mono hI.integral_prod_left (integrable_const C) ((hN m (R m) (hNR m)).2 i)).trans_eq
        (by rw [integral_const,smul_eq_mul,mul_comm])
    exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg hC measureReal_nonneg)).mpr hSq
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨s,w,hs,hp⟩ := countable_spatialHilbert_subsequence U _ hBound
  obtain ⟨t,u,z₀,ht,hu,hz₀,hZlim,ha⟩ :=
    spatialAnchorExpectation_subsequence (B := B) L M K slope rank τ
      (fun n => rootedSignedLaw b d p (rates (R (s n)))) (fun n => ε (R (s n)) * B)
      (fun n => midpointFourierPayoff k (ε (R (s n)))) port (fun n => Z (R (s n)))
      (fun n => hZb (R (s n))) (fun n v => (norm_midpointFourierPayoff k (ε (R (s n))) v).le)
  have hwBound (i : S) : ‖w i‖ ≤ Real.sqrt (C * τ.real univ) := by
    let C' := Real.sqrt (C * τ.real univ)
    have hlim : Tendsto (fun n => ‖inner ℂ (U (s n) i) (w i)‖) atTop (𝓝 ‖inner ℂ (w i) (w i)‖) :=
      (hp i (w i)).norm
    have hnorm : ‖inner ℂ (w i) (w i)‖ ≤ C' * ‖w i‖ :=
      le_of_tendsto hlim (Eventually.of_forall fun n =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hBound _ _) (norm_nonneg _)))
    by_cases hzero : ‖w i‖ = 0
    · rw [hzero]; positivity
    · have hpos : 0 < ‖w i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      have he : ‖inner ℂ (w i) (w i)‖ = ‖w i‖^2 := by
        rw [inner_self_eq_norm_sq_to_K,norm_pow]; simp
      rw [he,pow_two] at hnorm
      exact le_of_mul_le_mul_right hnorm hpos
  refine ⟨R ∘ s ∘ t,s ∘ t,w,u,z₀,hR.comp (hs.comp ht),hs.comp ht,hu,hz₀,hZlim,hdrop.comp (hs.comp ht).tendsto_atTop,hwBound,?_,ha⟩
  intro i g
  refine ((hp i g).comp ht.tendsto_atTop).congr fun n => ?_
  change inner ℂ (U (s (t n)) i) g = ∫ x, star (W (s (t n)) i x) * g x ∂τ.prod μ₀
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (hM (s (t n)) i)] with x hx
  change ((inner ℂ ((U (s (t n)) i : Lp ℂ 2 (τ.prod μ₀)) x) (g x)) : ℂ) =
    star (W (s (t n)) i x) * g x
  rw [hx]
  exact mul_comm _ _

/-- Compatibility form of common extraction when only the weak
limits and the common scalar multiplier are needed. -/
theorem normalizedDepartureFamilyAndAnchor_common_subsequence
    {S : Type*} [Countable S] {P A : ℕ → Type*} [∀ m, Fintype (P m)] [∀ m, Fintype (A m)]
    [∀ m, MeasurableSpace (A m)] [∀ m, MeasurableSingletonClass (A m)]
    (D : ∀ m, DeparturePartition b d (P m) (A m))
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrates : ∀ n, (rates n : ℝ) = (ε n)^2)
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (k : Space d) (a : S → PhysicalDart d) (port : Port d)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1) :
    let μ₀ := zeroObservedLaw b d p rank
    ∃ (r m : ℕ → ℕ) (w : S → Lp ℂ 2 (τ.prod μ₀)) (u : Lp ℂ 2 τ) (z₀ : ℂ),
      StrictMono r ∧ StrictMono m ∧ (∀ᵐ x ∂τ, ‖u x‖ ≤ 1) ∧ ‖z₀‖ ≤ 1 ∧
      Tendsto (fun n => ∫ z, Z (r n) z ∂rootedSignedLaw b d p (rates (r n))) atTop (𝓝 z₀) ∧
      Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K slope rank p (rates (r n)))
        atTop (𝓝 0) ∧
      (∀ i (g : Lp ℂ 2 (τ.prod μ₀)), Tendsto (fun n => ∫ v,
        star (normalizedDepartureSlotField (B := B) (D (m n)) L M K slope rank p
          (rates (r n)) (ε (r n)) k (a i) (Z (r n)) v) * g v ∂τ.prod μ₀)
        atTop (𝓝 (inner ℂ (w i) g))) ∧
      ∀ g : Lp ℂ 2 τ, Tendsto (fun n => ∫ x, star (spatialAnchorExpectation (B := B)
        L M K slope rank (rootedSignedLaw b d p (rates (r n))) (midpointFourierPayoff k (ε (r n)))
        port (ε (r n) * B) (Z (r n)) x) * g x ∂τ) atTop (𝓝 (inner ℂ u g)) := by
  obtain ⟨r,m,w,u,z₀,hr',hm,hu,hz,hZlim,hnull,_,hw,ha⟩ :=
    normalizedDepartureFamilyAndAnchor_common_subsequence_withEnergy (B := B)
      D L M K slope rank hr hb p hmiss rates ε hε hrates hlim τ k a port Z hZ hZb
  exact ⟨r,m,w,u,z₀,hr',hm,hu,hz,hZlim,hnull,hw,ha⟩

set_option maxHeartbeats 800000 in
/-- The normalized physical fields for one prescribed sequence of
finite departure observations admit a single weak subsequence in L²
on the product of space and the original signed law. The anchor
expectation and the original multiplier converge on the same subsequence. -/
theorem normalizedDepartureAndAnchor_common_subsequence
    {P A : ℕ → Type*} [∀ m, Fintype (P m)] [∀ m, Fintype (A m)]
    [∀ m, MeasurableSpace (A m)] [∀ m, MeasurableSingletonClass (A m)]
    (D : ∀ m, DeparturePartition b d (P m) (A m))
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrates : ∀ n, (rates n : ℝ) = (ε n)^2)
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (k : Space d) (a : PhysicalDart d) (port : Port d)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1) :
    let μ₀ := zeroObservedLaw b d p rank
    ∃ (r m : ℕ → ℕ) (w : Lp ℂ 2 (τ.prod μ₀)) (u : Lp ℂ 2 τ) (z₀ : ℂ),
      StrictMono r ∧ StrictMono m ∧ (∀ᵐ x ∂τ, ‖u x‖ ≤ 1) ∧ ‖z₀‖ ≤ 1 ∧
      Tendsto (fun n => ∫ z, Z (r n) z ∂rootedSignedLaw b d p (rates (r n))) atTop (𝓝 z₀) ∧
      Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K slope rank p (rates (r n)))
        atTop (𝓝 0) ∧
      (∀ g : Lp ℂ 2 (τ.prod μ₀), Tendsto (fun n => ∫ v,
        star (normalizedDepartureSlotField (B := B) (D (m n)) L M K slope rank p
          (rates (r n)) (ε (r n)) k a (Z (r n)) v) * g v ∂τ.prod μ₀)
        atTop (𝓝 (inner ℂ w g))) ∧
      ∀ g : Lp ℂ 2 τ, Tendsto (fun n => ∫ x, star (spatialAnchorExpectation (B := B)
        L M K slope rank (rootedSignedLaw b d p (rates (r n))) (midpointFourierPayoff k (ε (r n)))
        port (ε (r n) * B) (Z (r n)) x) * g x ∂τ) atTop (𝓝 (inner ℂ u g)) := by
  obtain ⟨r,m,w,u,z₀,hr',hm,hu,hz,hZlim,hdrop,hw,ha⟩ :=
    normalizedDepartureFamilyAndAnchor_common_subsequence (B := B) D L M K slope rank hr hb p
      hmiss rates ε hε hrates hlim τ k (fun _ : Unit => a) port Z hZ hZb
  exact ⟨r,m,w (),u,z₀,hr',hm,hu,hz,hZlim,hdrop,hw (),ha⟩

end LorentzMirror.Homogenization
