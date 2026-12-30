import LorentzMirror.Homogenization.RareRoot.RootedDyadicTelescope
import LorentzMirror.Homogenization.RareRoot.RootedRouteHeightTail

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter Finset Set
open scoped Classical ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

variable {n b B : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 1000000

/-- Sum a polynomial tail with one extra inverse power at every
dyadic radius. This bound is uniform over the terminal scale. -/
private theorem rootedDyadic_sum_tail (a R N : ℕ) (hR : 0 < R) :
    (∑ j ∈ range N, 1 / (((R*2^j : ℕ) : ℝ)^(a+1))) ≤ 2/(R:ℝ)^a := by
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  have hg : (∑ j ∈ range N, (1/2 : ℝ)^j) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    norm_num
    have hp : 0 ≤ (1/2:ℝ)^N := by positivity
    linarith
  calc
    _ ≤ ∑ j ∈ range N, (1/(R:ℝ)^a) * (1/2:ℝ)^j := by
      apply sum_le_sum
      intro j _
      push_cast
      rw [one_div_pow,one_div_mul_one_div (a := (R:ℝ)^a) (b := (2:ℝ)^j)]
      apply one_div_le_one_div_of_le (by positivity)
      rw [mul_pow,pow_succ,pow_succ]
      have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
      have hp : (1:ℝ) ≤ ((2:ℝ)^j)^a := one_le_pow₀ (one_le_pow₀ (by norm_num))
      nlinarith only [mul_nonneg (show 0 ≤ (R:ℝ)^a*(2:ℝ)^j by positivity)
        (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hr hp))]
    _ ≤ _ := by
      rw [← mul_sum]
      calc
        _ ≤ (1/(R:ℝ)^a)*2 := mul_le_mul_of_nonneg_left hg (by positivity)
        _ = _ := by ring

/-- The actual original-law dyadic comparison (26), including the
simultaneous exceptional mass and a possibly nondyadic terminal radius. -/
theorem escapingSignedPalm_anchorMean_dyadic_compare
    (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ) (hcap : 2*(K:ℝ) < B)
    (hsize : (K:ℝ)+1 < B) (hexp : 0 < h)
    (r : PositiveRootSlot (n+3)) (hrCell : r.1 ∈ CutVolume.cellSites 0 B)
    (hθ : environmentLaw (n+3) p {ω | Nonreturning ω r.state} ≠ 0)
    (s : ℝ≥0∞) (hs : s ≤ 1/2)
    (w : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h s)
    (a : ℕ) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
      ∀ (rate : I) (_ : 0 < (rate : ℝ)) (rank : State (n+3) → ℕ) (_ : Function.Injective rank)
        (k : Fin (n+3) → ℝ) (ε : ℝ) (ref : Port (n+3))
        (R finalRadius steps : ℕ) (_ : 0 < R)
        (_ : R ≤ finalRadius) (_ : finalRadius ≤ R*2^steps)
        (_ : ∀ j < steps, R*2^j ≤ finalRadius)
        (J : ℝ) (_ : 2 ≤ J) (_ : 2 * (((n+3:ℕ):ℝ)*(27*B:ℝ)^(n+3)) ≤ J),
      let d := n+3
      let P := (((n+3:ℕ):ℝ)*(27*B:ℝ)^(n+3))
      let f := groundedFourierPayoff k ε
      let μ := escapingSignedPalm (b := b) p rate r.state rank
      (∫⁻ z, ENNReal.ofReal
        ‖rootedAnchorMean (B := B) L M K h rank f ref 0 finalRadius z -
          rootedAnchorMean (B := B) L M K h rank f ref 0 R z‖ ∂μ) ≤
        ENNReal.ofReal (C * Real.sqrt J *
          ((R:ℝ)^(1-(d:ℝ)/2)/(1-((2:ℝ)^(1-(d:ℝ)/2))) +
            Real.sqrt (rate:ℝ)*((R*2^steps:ℕ):ℝ))) +
        2 * (ENNReal.ofReal (A/(R:ℝ)^a) + ENNReal.ofReal (4*P/J+8*P/J^2)) := by
  let d := n+3
  let θ := (environmentLaw d p {ω | Nonreturning ω r.state}).toReal
  have hb' : 1 < b := by omega
  have hd : 2 < d := by dsimp [d]; omega
  have hθf : environmentLaw d p {ω | Nonreturning ω r.state} ≠ ⊤ :=
    measure_ne_top _ _
  have hθp : 0 < θ := ENNReal.toReal_pos hθ hθf
  obtain ⟨c,hc,hcwin⟩ := escapingSignedPalm_originalWindowLoadSq_le hb' L K M h p r.state hθ s hs w
  obtain ⟨A,hA,hAwin⟩ := escapingSignedPalm_routeHeightBad_power_le hb' L K M h p r.state hθ hθf s hs w (a+1)
  let C := 10 * Real.sqrt ((24*(d:ℝ)) * (B:ℝ)^d / θ) * Real.sqrt (c*(11*B:ℝ)^d)
  refine ⟨C,2*A,by dsimp [C]; positivity,by positivity,?_⟩
  intro rate hpos rank hr k ε ref R finalRadius steps hR hRF hFd hlast J hJ hJP
  intro dim P f μ
  let large (j : ℕ) := R*2^j
  let size (j : ℕ) := min finalRadius (large j)
  let q (j : ℕ) := J * (1+(rate:ℝ)*(large j:ℝ)^d)
  let high (j : ℕ) := rootedRouteHeightBad (B := B) (b := b) (n := n) L M K h
    (large j) (Nat.log b (large j))
  let highBad := ⋃ j ∈ range steps, high j
  let cutBad : Set (RootedSignedSample b d) := {z | ∃ j < steps,
    q j ≤ (groundedCoarseCutSlots B (large j) (sampleCut z.1)).card}
  let Ready (z : RootedSignedSample b d) :=
    (∀ x, ∀ᶠ t : ℕ in atTop, x ∈ digitRootBox B (sampleDigits z.1) t) ∧
      ∀ x, sampleMark z.1 x = false → sampleMatching z.1 x = Matching.straight d
  have _ : IsProbabilityMeasure μ := escapingSignedPalm_isProbability p rate hpos r.state rank hθ
  let γ := gridDigitLaw b d
  let ν := markedEnvironmentLaw d p
  have _ : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  have _ : IsProbabilityMeasure ν := by unfold ν markedEnvironmentLaw; infer_instance
  have _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hD : MeasurePreserving (fun z : RootedSignedSample b d => z.1.1) (rootedSignedLaw b d p rate) γ :=
    measurePreserving_fst.comp measurePreserving_fst
  have hReady : ∀ᵐ z ∂μ, Ready z := by
    have he : ∀ᵐ z ∂μ, ∀ x, ∀ᶠ t : ℕ in atTop, x ∈ digitRootBox B (sampleDigits z.1) t :=
      ProbabilityTheory.cond_absolutelyContinuous.ae_le
      (hD.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae (B := B) (d := d) hb' (NeZero.pos B)))
    have hBlankOriginal : ∀ᵐ z ∂originalRoutePalm (b := b) p r.state,
        ∀ x, (z.2 x).1 = false → (z.2 x).2 = Matching.straight d :=
      ProbabilityTheory.cond_absolutelyContinuous.ae_le
        ((measurePreserving_snd (μ := γ) (ν := ν)).quasiMeasurePreserving.ae
          (markedEnvironmentLaw_ae_blank_straight d p))
    have hBlank :=
      (rootedEscapingDoubleSource_originalRoutePalm_preserving (b := b) p rate hpos
        r.state rank hθ).quasiMeasurePreserving.ae hBlankOriginal
    filter_upwards [he,hBlank] with z hz hs
    exact ⟨hz,hs⟩
  obtain ⟨nullBad,hnullIncl,hnullM,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hReady)
  let G := (toMeasurable μ cutBad ∪ highBad ∪ nullBad)ᶜ
  have hG : MeasurableSet G := ((measurableSet_toMeasurable μ cutBad).union
    (MeasurableSet.iUnion fun j : ℕ => MeasurableSet.iUnion fun _ =>
      measurableSet_rootedRouteHeightBad L M K h (large j) (Nat.log b (large j)))).union hnullM |>.compl
  have hlarge (j : ℕ) : 0 < large j := by dsimp [large]; positivity
  have hqw (j : ℕ) : q j =
      J * (1 + ((rate : ℝ) * (R : ℝ)^d) * ((2 : ℝ)^d)^j) := by
    dsimp [q,large]
    push_cast
    rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm j d]
    ring
  have hcut : μ cutBad ≤ ENNReal.ofReal (4*P/J+8*P/J^2) := by
    have hcut' := escapingSignedPalm_dyadic_coarseCutCap (B := B) (b := b) p rate hpos
      r.state rank hθ R steps hR (by omega : 0 < d) hJ hJP
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ cutBad)]
    apply ENNReal.ofReal_le_ofReal
    have he : cutBad = {z | ∃ j < steps,
        J * (1 + ((rate:ℝ)*(R:ℝ)^d)*((2:ℝ)^d)^j) ≤
        (groundedCoarseCutSlots B (large j) (sampleCut z.1)).card} := by
      ext z
      simp [cutBad,hqw]
    rw [he]
    exact hcut'
  have hhigh : μ highBad ≤ ENNReal.ofReal (2*A/(R:ℝ)^a) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (sum_le_sum fun j _ => hAwin rate hpos rank (large j) (hlarge j)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [div_eq_mul_inv,← Finset.mul_sum]
    simpa only [large,one_div,one_mul,div_eq_mul_inv,mul_left_comm A 2,mul_assoc] using
      (mul_le_mul_of_nonneg_left (rootedDyadic_sum_tail a R steps hR) hA)
  have hgood {z} (hz : z ∈ G) :
      z ∉ cutBad ∧ z ∉ highBad ∧ Ready z := by
    have hg : z ∉ toMeasurable μ cutBad ∪ highBad ∪ nullBad := hz
    exact ⟨fun h => hg (Or.inl (Or.inl (subset_toMeasurable _ _ h))),
      fun h => hg (Or.inl (Or.inr h)),
      not_not.mp (fun h => hg (Or.inr (hnullIncl h)))⟩
  have hbad : μ Gᶜ ≤ ENNReal.ofReal (2*A/(R:ℝ)^a) + ENNReal.ofReal (4*P/J+8*P/J^2) := by
    rw [show Gᶜ = toMeasurable μ cutBad ∪ highBad ∪ nullBad from compl_compl _]
    refine (measure_union_le _ _).trans ?_
    rw [hnull,add_zero]
    exact (measure_union_le (toMeasurable μ cutBad) highBad).trans (by
      rw [measure_toMeasurable]
      exact (add_le_add hcut hhigh).trans_eq (add_comm _ _))
  let value (j : ℕ) (z : RootedSignedSample b d) :=
    rootedAnchorMean (B := B) L M K h rank f ref 0 (size j) z
  let cost (j : ℕ) := C * (Real.sqrt J * ((large j:ℝ)^(1-(d:ℝ)/2)+Real.sqrt (rate:ℝ)*(large j:ℝ)))
  have hstep (j : ℕ) (hj : j < steps) :
      (∫⁻ z, G.indicator (fun z => ENNReal.ofReal ‖value (j+1) z - value j z‖) z ∂μ) ≤
        ENNReal.ofReal (cost j) := by
    let H := ⌊q j⌋₊
    have hq₀ : 0 ≤ q j := by dsimp [q]; positivity
    have hfloor : (H:ℝ) ≤ q j := Nat.floor_le hq₀
    have hphysical (z) (hz : z ∈ G) : (groundedCoarseCutSlots B (large j) (sampleCut z.1)).card ≤ H :=
      Nat.le_floor (le_of_lt (lt_of_not_ge fun he => (hgood hz).1 ⟨j,hj,he⟩))
    have hfit (z) (hz : z ∈ G) : rootedDyadicRouteGood (B := B) L M K h (large j) z :=
      rootedDyadicRouteGood_of_height hb L M K h hcap hsize hexp z (large j) _
        (Nat.pow_log_le_self _ (hlarge j).ne') (hgood hz).2.2.1 (hgood hz).2.2.2
        (fun he => (hgood hz).2.1 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨mem_range.mpr hj,he⟩⟩))
    have hdouble : large (j+1) = 2*large j := by
      simp [large,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    have hu₁ : large j ≤ size (j+1) := le_min (hlast j hj) (by rw [hdouble]; omega)
    have hu₂ : size (j+1) ≤ 2*large j := (min_le_right _ _).trans_eq hdouble
    have he := escapingSignedPalm_anchorMean_step_scale_le L M K h rank hr hb' p rate hpos k ε ref
      r hθ hθf hrCell (large j) (size (j+1)) H (hlarge j) hu₁ hu₂ G hfit hphysical J c
      (by linarith) hc hfloor (hcwin rate hpos rank _ _ _)
    have heq : size j = large j := min_eq_right (hlast j hj)
    let stepFun (z : RootedSignedSample b d) : ℝ≥0∞ :=
      @ite ℝ≥0∞ (z ∈ G) (Classical.propDecidable (z ∈ G))
        (ENNReal.ofReal ‖rootedAnchorMean (B := B) L M K h rank f ref 0 (large j) z -
          rootedAnchorMean (B := B) L M K h rank f ref 0 (size (j+1)) z‖) 0
    refine le_trans (lintegral_mono (g := stepFun) ?_) ?_
    · intro z
      by_cases hz : z ∈ G
      · simp only [Set.indicator_of_mem hz,stepFun,ite_eq_left hz,value,heq,norm_sub_rev,le_rfl]
      · rw [Set.indicator_of_notMem hz]
        exact bot_le
    · exact he
  have hvalM j : Measurable (value j) := measurable_rootedAnchorMean L M K h rank f
    (fun a => (groundedFourierPayoff_norm k ε a).le) ref 0 (size j)
  have hvalB j z : ‖value j z‖ ≤ 1 := norm_rootedAnchorMean_le L M K h rank f
    (fun a => (groundedFourierPayoff_norm k ε a).le) ref 0 (size j) z
  have ht := dyadic_lintegral_telescope μ G hG value hvalM hvalB steps cost
    (fun j _ => by dsimp [cost]; positivity) hstep
  have hf₀ : size 0 = R := by simpa [size,large] using min_eq_right hRF
  have hfN : size steps = finalRadius := min_eq_left hFd
  have hsums := rooted_dyadic_sum_cost d hd R steps hR C J (Real.sqrt (rate:ℝ))
    (by dsimp [C]; positivity) (by linarith) (Real.sqrt_nonneg _)
  simpa [value,hf₀,hfN,θ] using ht.trans (add_le_add (ENNReal.ofReal_le_ofReal hsums) (mul_le_mul_right hbad _))

/-- The least final doubling passes the requested radius by at most
a factor two, so the diffusive term uses the requested final radius. -/
theorem exists_dyadic_cover (R F : ℕ) (hR : 0 < R) (hRF : R ≤ F) :
    ∃ N, F ≤ R*2^N ∧ (∀ j < N, R*2^j ≤ F) ∧ R*2^N ≤ 2*F := by
  have hex : ∃ N : ℕ, F ≤ R*2^N :=
    ⟨F,Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hR)⟩
  let N := Nat.find hex
  have hN := Nat.find_spec hex
  have hlt (j : ℕ) (hj : j < N) : R*2^j ≤ F := le_of_lt
    (lt_of_not_ge fun he => Nat.find_min hex hj he)
  refine ⟨N,hN,hlt,?_⟩
  by_cases hzero : N=0
  · rw [hzero,pow_zero,mul_one]
    omega
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    have hprev := hlt j (by rw [hj]; omega)
    rw [hj,pow_succ,← mul_assoc,mul_comm (R*2^j)]
    exact Nat.mul_le_mul_left 2 hprev

end LorentzMirror.Homogenization
