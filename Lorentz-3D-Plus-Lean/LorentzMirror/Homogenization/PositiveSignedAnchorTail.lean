import LorentzMirror.Homogenization.PositiveSignedAnchors
import LorentzMirror.Escape.Retention.FullBoxMomentWitnessInterface
import LorentzMirror.Moments.FullBoxJumpScale

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

variable {n B b : ℕ} [NeZero B] [NeZero b]

private def signedAnchorHeightWindow (L M K h : ℝ)
    (e : Equiv.Perm (Fin (n+3))) (flip : Fin (n+3) → Bool) (q : Site (n+3)) (J : ℕ) :
    Set (RootedSignedSample b (n+3)) :=
  let g (z : RootedSignedSample b (n+3)) : AnchorGeometrySample b (n+3) := (z.1.1,z.1.2.1)
  {z | g z ∉ originalAnchorHeightBad (B := B) L M K h q J ∧
    g (signedPositiveSample B e flip z) ∉
      originalAnchorHeightBad (B := B) L M K h (signedCellName e flip q) J}

private theorem measurableSet_signedAnchorHeightWindow (L M K h p : ℝ) (rate : I)
    (e : Equiv.Perm (Fin (n+3))) (flip : Fin (n+3) → Bool) (q : Site (n+3)) (J : ℕ) :
    MeasurableSet (signedAnchorHeightWindow (B := B) (b := b) L M K h e flip q J) := by
  let g (z : RootedSignedSample b (n+3)) : AnchorGeometrySample b (n+3) := (z.1.1,z.1.2.1)
  have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hp := signedPositiveSample_preserves (b := b) B e flip p rate
  exact (hg (measurableSet_originalAnchorHeightBad (B := B) L M K h q J).compl).inter
    ((hg.comp hp.measurable)
      (measurableSet_originalAnchorHeightBad (B := B) L M K h (signedCellName e flip q) J).compl)

private theorem signedAnchorHeightWindow_compl_le (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (rate : I) (e : Equiv.Perm (Fin (n+3))) (flip : Fin (n+3) → Bool)
    (q : Site (n+3)) (J : ℕ) (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r) :
    rootedSignedLaw b (n+3) p rate
      (signedAnchorHeightWindow (B := B) L M K h e flip q J)ᶜ ≤ 8*r^(2^J) := by
  let d := n+3
  let g (z : RootedSignedSample b d) : AnchorGeometrySample b d := (z.1.1,z.1.2.1)
  let γ := gridDigitLaw b d
  let η := markedEnvironmentLaw d p
  let μ := rootedSignedLaw b d p rate
  let P := signedPositiveSample (b := b) B e flip
  let : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let : IsProbabilityMeasure η := by unfold η markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hg : MeasurePreserving g μ (γ.prod η) :=
    ((MeasurePreserving.id γ).prod
      (measurePreserving_fst (μ := η) (ν := latticeCutLaw d rate))).comp
        (measurePreserving_fst (μ := γ.prod (markedCutSampleLaw d p rate)) (ν := commonSignLaw d))
  have hP : MeasurePreserving P μ μ := signedPositiveSample_preserves B e flip p rate
  let W (u : Site d) := originalAnchorHeightBad (B := B) (b := b) L M K h u J
  have hW (u : Site d) : MeasurableSet (W u) := measurableSet_originalAnchorHeightBad L M K h u J
  have hbound (u : Site d) : (γ.prod η) (W u) ≤ 4*r^(2^J) :=
    originalAnchorHeightBad_le (by omega : 1 < b) L K M h p u J r hr hw
  have he : (signedAnchorHeightWindow (B := B) (b := b) L M K h e flip q J)ᶜ =
      g ⁻¹' W q ∪ (g ∘ P) ⁻¹' W (signedCellName e flip q) := by
    ext z
    change (¬(g z ∉ W q ∧ g (P z) ∉ W (signedCellName e flip q))) ↔
      g z ∈ W q ∨ g (P z) ∈ W (signedCellName e flip q)
    tauto
  rw [he]
  calc
    _ ≤ μ (g ⁻¹' W q) + μ ((g ∘ P) ⁻¹' W (signedCellName e flip q)) := measure_union_le _ _
    _ ≤ 4*r^(2^J) + 4*r^(2^J) := by
      rw [hg.measure_preimage (hW q).nullMeasurableSet,
        (hg.comp hP).measure_preimage (hW _).nullMeasurableSet]
      exact add_le_add (hbound q) (hbound _)
    _ = _ := by rw [← add_mul]; norm_num

omit [NeZero b] in
theorem originalAnchor_some_of_heightGood (hb : 3 ≤ b) (L M K h : ℝ)
    (hsize : K+1 < B) (hpos : 0 < h) (J : ℕ)
    (z : RootedSignedSample b (n+3)) (q : Site (n+3))
    (hz : (z.1.1,z.1.2.1) ∉ originalAnchorHeightBad (B := B) L M K h q J) :
    ∃ m ≤ J, ∃ x, zeroCutAnchor (B := B) L M K h (sampleMark z.1) (sampleMatching z.1)
      (sampleDigits z.1) q = some (m,x) := by
  let ds := sampleDigits z.1
  let good := goodAt (L := fun _ => Site (n+3)) (alignedTileChildren ds)
    (zeroCutMarkedGridBase (B := B) L M K h (sampleMark z.1) (sampleMatching z.1))
  have hJ : ∀ i ≥ J, good i (alignedAncestor ds q i) := not_not.mp hz
  have he : ∃ m, ∀ i ≥ m, good i (alignedAncestor ds q i) := ⟨J,hJ⟩
  have hb' : 0 < b := by omega
  have hn : 2 ≤ b^(n+3) := by
    have hpow := Nat.pow_le_pow_right hb' (show 1 ≤ n+3 by omega)
    rw [pow_one] at hpow
    omega
  have h01 : (0 : Fin (n+3)) ≠ 1 := by simp
  obtain ⟨m,x,hx,hm,_⟩ := zeroCutAnchor_exists (B := B) L M K h (sampleMark z.1)
    (sampleMatching z.1) ds hb' hn 0 1 h01 hsize hpos q he
  exact ⟨m,hm ▸ Nat.find_min' he hJ,x,hx⟩

/-- Actual difference of the grounded midpoint-wave values read at
the two signed anchor choices, with zero contribution off the pair. -/
noncomputable def signedAnchorFourierError (L M K h : ℝ) (k : Space (n+3)) (ε : ℝ)
    (e : Equiv.Perm (Fin (n+3))) (flip : Fin (n+3) → Bool)
    (rank : State (n+3) → ℕ) (ref : Port (n+3)) (q : Site (n+3))
    (z : RootedSignedSample b (n+3)) : ℝ :=
  let rank' := rank ∘ (signedCellState B e flip).symm
  let P := signedPositiveSample (b := b) B e flip
  let u (x : Site (n+3)) := chartGroundedWalkMean
    (rootedInfiniteChart (B := B) L M K h rank' (P z)) (midpointFourierPayoff k ε) (.inl (x,ref))
  match signedAnchorPairRead (B := B) L M K h e flip q z with
  | some (_,x,y) => ‖u x - u y‖
  | none => 0

/-- The unconditional original-law mean estimate for the two exact
anchor choices. The source full-box witness supplies the only
hierarchy tail; both cutoff terms are in the physical scaling. -/
theorem lintegral_signedAnchor_grounded_le (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space (n+3))
    (e : Equiv.Perm (Fin (n+3))) (flip : Fin (n+3) → Bool)
    (rank : State (n+3) → ℕ) (hrank : Function.Injective rank) (ref : Port (n+3))
    (q : Site (n+3)) (J : ℕ) (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r) :
    let d := n+3
    let R := b^J
    let μ := rootedSignedLaw b d p rate
    let err := signedAnchorFourierError (B := B) (b := b) L M K h k ε e flip rank ref q
    (∫⁻ z, ENNReal.ofReal (err z) ∂μ) ≤
      2 * ENNReal.ofReal ε * ((((2*R+1)^d * B^d : ℕ) : ℝ≥0∞)^2 *
        (Fintype.card (Port d) : ℝ≥0∞) * (ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ)) + 1)) ^
          (1/2 : ℝ)) +
      2 * ((anchorWindowSites B (signedCellName e flip q) R).card : ℝ≥0∞) * d * ENNReal.ofReal (ε^2) +
      16*r^(2^J) := by
  intro d R μ err
  let rank' := rank ∘ (signedCellState B e flip).symm
  let P := signedPositiveSample (b := b) B e flip
  let u (z : RootedSignedSample b d) (x : Site d) := chartGroundedWalkMean
    (rootedInfiniteChart (B := B) L M K h rank' (P z)) (midpointFourierPayoff k ε) (.inl (x,ref))
  let E := signedAnchorHeightWindow (B := B) (b := b) L M K h e flip q J
  have hEm : MeasurableSet E := measurableSet_signedAnchorHeightWindow L M K h p rate e flip q J
  have hE : ∀ᵐ z ∂μ.restrict E,
      ∃ j x y, signedAnchorPairRead (B := B) L M K h e flip q z = some (j,x,y) ∧ j ≤ J := by
    apply (ae_restrict_mem hEm).mono
    intro z hz
    have hz₁ : (z.1.1,z.1.2.1) ∉ originalAnchorHeightBad (B := B) L M K h q J := hz.1
    have hz₂ : ((P z).1.1,(P z).1.2.1) ∉
        originalAnchorHeightBad (B := B) L M K h (signedCellName e flip q) J := hz.2
    obtain ⟨j,hj,x,hx⟩ := originalAnchor_some_of_heightGood hb L M K h hsize hpos J z q hz₁
    obtain ⟨l,hl,y,hy⟩ := originalAnchor_some_of_heightGood hb L M K h hsize hpos J
      (P z) (signedCellName e flip q) hz₂
    exact ⟨l,signedCellSite B e flip x,y,by simp only [signedAnchorPairRead,P,hx,hy],hl⟩
  have hsmall := lintegral_signedAnchor_grounded_window_le hb L M K h p hcap hsize hpos
    rate ε hε hrate k e flip rank hrank ref q J E hE
  have herr (z : RootedSignedSample b d) : err z ≤ 2 := by
    have hu (a : Site d) : ‖u z a‖ ≤ 1 := norm_chartWalkMean_le _ _ _ zero_le_one
      (fun t => (norm_midpointFourierPayoff k ε t).le)
    dsimp only [err,signedAnchorFourierError]
    split
    · rename_i j x y hp
      exact (norm_sub_le _ _).trans ((add_le_add (hu x) (hu y)).trans (by norm_num))
    · norm_num
  have hbad : (∫⁻ z in Eᶜ, ENNReal.ofReal (err z) ∂μ) ≤ 16*r^(2^J) := by
    refine (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (herr z))).trans ?_
    rw [lintegral_const,Measure.restrict_apply_univ,ENNReal.ofReal_ofNat]
    exact (mul_le_mul_right (signedAnchorHeightWindow_compl_le hb L K M h p rate e flip q J r hr hw)
      (2 : ℝ≥0∞)).trans_eq (by rw [← mul_assoc]; norm_num)
  have hEone : (μ E)^(1/2 : ℝ) ≤ 1 := by
    let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
    let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
    let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
    let : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw markedCutSampleLaw; infer_instance
    simpa only [ENNReal.one_rpow] using
      ENNReal.rpow_le_rpow (show μ E ≤ 1 from prob_le_one) (by norm_num : (0 : ℝ) ≤ 1/2)
  rw [← lintegral_add_compl _ hEm]
  refine add_le_add (hsmall.trans ?_) hbad
  let C : ℝ≥0∞ := (((2*R+1)^d * B^d : ℕ) : ℝ≥0∞)^2 *
    (Fintype.card (Port d) : ℝ≥0∞) * (ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ)) + 1)) ^ (1/2 : ℝ)
  have hC : C * (μ E)^(1/2 : ℝ) ≤ C := (mul_le_mul_right hEone C).trans_eq (mul_one C)
  exact add_le_add (mul_le_mul_right hC (2 * ENNReal.ofReal ε)) le_rfl

/-- The physical mean error of changing to the transformed
lexicographic anchor tends to zero at the original positive cut rate
ε². The finite-window estimate is used before removing the ancestor
cutoff under the original source probability. -/
theorem signedAnchorFourierError_mean_tendsto (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (rate : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m)
    (hrate : ∀ m, (rate m : ℝ) = (ε m)^2) (hlim : Tendsto ε atTop (𝓝 0))
    (k : Space (n+3)) (e : Equiv.Perm (Fin (n+3))) (flip : Fin (n+3) → Bool)
    (rank : State (n+3) → ℕ) (hrank : Function.Injective rank) (ref : Port (n+3))
    (q : Site (n+3)) (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r) :
    Tendsto (fun m => ∫⁻ z, ENNReal.ofReal
      (signedAnchorFourierError (B := B) L M K h k (ε m) e flip rank ref q z)
      ∂rootedSignedLaw b (n+3) p (rate m)) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun a ha => (not_lt_of_ge ((zero_le : 0 ≤ a)) ha).elim,?_⟩
  intro a ha
  have hr' : r < 1 := hr.trans_lt (by norm_num)
  have ht : Tendsto (fun j : ℕ => r^(2^j : ℕ)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr').comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
  have ht' : Tendsto (fun j : ℕ => 16*r^(2^j : ℕ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul ht
      (a := (16 : ℝ≥0∞)) (Or.inr (by norm_num))
  obtain ⟨J,hJ⟩ := (ht'.eventually_lt_const ha).exists
  let d := n+3
  let R := b^J
  let C : ℝ≥0∞ := (((2*R+1)^d * B^d : ℕ) : ℝ≥0∞)^2 *
    (Fintype.card (Port d) : ℝ≥0∞) * (ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ)) + 1)) ^ (1/2 : ℝ)
  let D : ℝ≥0∞ := 2 * ((anchorWindowSites B (signedCellName e flip q) R).card : ℝ≥0∞) * d
  have hC : C ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (ENNReal.natCast_ne_top _)) ?_
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)) (ENNReal.natCast_ne_top _)
  have hp : Tendsto (fun m => ENNReal.ofReal (ε m)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim
  have hq : Tendsto (fun m => ENNReal.ofReal ((ε m)^2)) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0),ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hlim.pow 2)
  have h₁ : Tendsto (fun m => 2 * ENNReal.ofReal (ε m) * C) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      ENNReal.Tendsto.mul_const
        (ENNReal.Tendsto.const_mul hp (a := (2 : ℝ≥0∞)) (Or.inr (by norm_num))) (Or.inr hC)
  have h₂ : Tendsto (fun m => D * ENNReal.ofReal ((ε m)^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hq (Or.inr hD)
  have htotal : Tendsto (fun m => 2 * ENNReal.ofReal (ε m) * C +
      D * ENNReal.ofReal ((ε m)^2) + 16*r^(2^J : ℕ)) atTop (𝓝 (16*r^(2^J : ℕ))) := by
    simpa only [zero_add] using (h₁.add h₂).add tendsto_const_nhds
  filter_upwards [htotal.eventually_lt_const hJ] with m hm
  exact (lintegral_signedAnchor_grounded_le hb L K M h p hcap hsize hpos
    (rate m) (ε m) (hε m) (hrate m) k e flip rank hrank ref q J r hr hw).trans_lt hm

open ClippedProbeScale in
/-- At the source hierarchy parameters the actual original-law anchor
error vanishes at every sufficiently small fixed density. -/
theorem exists_odd_sourceSignedAnchorFourierError_mean_tendsto (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 3 ≤ b ∧ ∃ s : ℝ, 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
        ∀ (rate : ℕ → I) (ε : ℕ → ℝ), (∀ m, 0 < ε m) →
        (∀ m, (rate m : ℝ) = (ε m)^2) → Tendsto ε atTop (𝓝 0) →
        ∀ (k : Space (n+3)) (e : Equiv.Perm (Fin (n+3))) (flip : Fin (n+3) → Bool)
          (rank : State (n+3) → ℕ), Function.Injective rank →
        ∀ (ref : Port (n+3)) (q : Site (n+3)),
          Tendsto (fun m => ∫⁻ z, ENNReal.ofReal
            (signedAnchorFourierError (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p)
              (expansionSliceQuota p) (s*p*(box p : ℝ)) k (ε m) e flip rank ref q z)
            ∂rootedSignedLaw b (n+3) p (rate m)) atTop (𝓝 0) := by
  obtain ⟨b,hodd,hb,_,s,hs,hW⟩ := exists_odd_momentFullBoxWitnessBound n
  have hb' : 3 ≤ b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  refine ⟨b,hodd,hb',s,hs,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num),hW,
    fullBoxJumpScale_of_cap_eventually (n+3) b (by omega) 0 (by norm_num)]
    with p hp hw hscale
  intro hBz hbz rate ε hε hrate hlim k e flip rank hrank ref q
  obtain ⟨hB,hK,_,_,_⟩ := hscale
  have hK' : 12*expansionSliceQuota p ≤ box p := by simpa using hK
  have hcap : 2*expansionSliceQuota p < box p := by omega
  have hsize : expansionSliceQuota p+1 < box p := by omega
  have hsmall : ENNReal.ofReal (p^2) ≤ 1/2 := by
    rw [← show ENNReal.ofReal (1/2 : ℝ) = 1/2 by
      rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hp.1.le hp.2.le 2).trans (by norm_num))
  exact signedAnchorFourierError_mean_tendsto (B := box p) hb' (lineMarkQuota p)
    (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p) (s*p*(box p : ℝ)) p
    (by exact_mod_cast hcap) (by exact_mod_cast hsize)
    (mul_pos (mul_pos hs hp.1) (by exact_mod_cast (show 0 < box p by omega)))
    rate ε hε hrate hlim k e flip rank hrank ref q (ENNReal.ofReal (p^2)) hsmall (fun a m => hw a m)

end LorentzMirror.Homogenization
