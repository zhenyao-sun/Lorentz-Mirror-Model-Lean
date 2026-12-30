import LorentzMirror.Homogenization.PositiveSignedAnchorTail
import LorentzMirror.Homogenization.SpatialAnchorValue

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

variable {n b B : ℕ} [NeZero b] [NeZero B]

private theorem measure_inter_le_half_power {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (E H : Set α) (A C : ℝ≥0∞) (hA : μ E ≤ A) (hC : μ H ≤ C) :
    μ (E ∩ H) ≤ A^(1/2 : ℝ) * C^(1/2 : ℝ) := by
  have hl : μ (E ∩ H) ≤ A := (measure_mono inter_subset_left).trans hA
  have hr : μ (E ∩ H) ≤ C := (measure_mono inter_subset_right).trans hC
  have ht := ENNReal.rpow_le_rpow (mul_le_mul' hl hr) (by norm_num : (0 : ℝ) ≤ 1/2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)] at ht
  norm_num at ht ⊢
  exact ht

private def neighborAnchorBad (L M K h : ℝ) (q : Site (n+3)) (i : Fin (n+3)) (j : ℕ) :
    Set (AnchorGeometrySample b (n+3)) :=
  originalAnchorHeightBad (B := B) L M K h q j ∪
    originalAnchorHeightBad (B := B) L M K h (q + Port.displacement (i,true)) j

private def neighborAnchorShell (L M K h : ℝ) (q : Site (n+3)) (i : Fin (n+3)) :
    ℕ → Set (AnchorGeometrySample b (n+3))
  | 0 => (neighborAnchorBad (B := B) L M K h q i 0)ᶜ
  | j+1 => neighborAnchorBad (B := B) L M K h q i j \ neighborAnchorBad (B := B) L M K h q i (j+1)

private theorem measurableSet_neighborAnchorBad (L M K h : ℝ) (q : Site (n+3)) (i : Fin (n+3)) (j : ℕ) :
    MeasurableSet (neighborAnchorBad (B := B) (b := b) L M K h q i j) :=
  (measurableSet_originalAnchorHeightBad L M K h q j).union
    (measurableSet_originalAnchorHeightBad L M K h _ j)

private theorem measurableSet_neighborAnchorShell (L M K h : ℝ) (q : Site (n+3)) (i : Fin (n+3)) (j : ℕ) :
    MeasurableSet (neighborAnchorShell (B := B) (b := b) L M K h q i j) := by
  cases j with
  | zero => exact (measurableSet_neighborAnchorBad L M K h q i 0).compl
  | succ j =>
    exact (measurableSet_neighborAnchorBad (B := B) (b := b) L M K h q i j).diff
      (measurableSet_neighborAnchorBad (B := B) (b := b) L M K h q i (j+1))

private theorem originalLaw_neighborAnchorBad_le (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (q : Site (n+3)) (i : Fin (n+3)) (j : ℕ) (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r) :
    ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (neighborAnchorBad (B := B) L M K h q i j) ≤ 8*r^(2^j : ℕ) := by
  refine (measure_union_le _ _).trans ?_
  have h₁ := originalAnchorHeightBad_le (by omega : 1 < b) L K M h p q j r hr hw
  have h₂ := originalAnchorHeightBad_le (by omega : 1 < b) L K M h p
    (q + Port.displacement (i,true)) j r hr hw
  exact (add_le_add h₁ h₂).trans_eq (by rw [← add_mul]; norm_num)

private theorem originalLaw_ae_neighborAnchorShell (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (q : Site (n+3)) (i : Fin (n+3)) (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r) :
    ∀ᵐ z ∂(gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p),
      ∃ j, z ∈ neighborAnchorShell (B := B) L M K h q i j := by
  let μ := (gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p)
  let F (j : ℕ) := neighborAnchorBad (B := B) (b := b) L M K h q i j
  have htail : Tendsto (fun j : ℕ => 8*r^(2^j : ℕ)) atTop (𝓝 0) := by
    have h : Tendsto (fun j : ℕ => r^(2^j : ℕ)) atTop (𝓝 0) :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (hr.trans_lt (by norm_num))).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (a := (8 : ℝ≥0∞))
      (Or.inr (by norm_num))
  have hnull : μ (⋂ j, F j) = 0 := le_antisymm
    (ge_of_tendsto htail (Eventually.of_forall (fun j => (measure_mono (iInter_subset _ j)).trans
      (originalLaw_neighborAnchorBad_le hb L K M h p q i j r hr hw)))) zero_le
  have hae : ∀ᵐ z ∂μ, z ∉ ⋂ j, F j := by
    rw [ae_iff]
    simp only [not_not]
    exact hnull
  filter_upwards [hae] with z hz
  have he : ∃ j, z ∉ F j := by simpa only [mem_iInter,not_forall] using hz
  have hj := Nat.find_spec he
  cases e : Nat.find he with
  | zero =>
    refine ⟨0,?_⟩
    change z ∉ F 0
    simpa only [e] using hj
  | succ j =>
    have hn : j < Nat.find he := by omega
    refine ⟨j+1,not_not.mp (Nat.find_min he hn),?_⟩
    change z ∉ F (j+1)
    simpa only [e] using hj

private theorem originalNeighbor_anchor_route_on_shell (hb : 3 ≤ b) (L M K h p : ℝ)
    (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (rate : I) (q : Site (n+3)) (i : Fin (n+3)) :
    ∀ᵐ z ∂rootedSignedLaw b (n+3) p rate,
      let g : AnchorGeometrySample b (n+3) := (z.1.1,z.1.2.1)
      let anchor (q : Site (n+3)) := zeroCutAnchor (B := B) L M K h
        (sampleMark z.1) (sampleMatching z.1) (sampleDigits z.1) q
      ∀ j, g ∈ neighborAnchorShell (B := B) L M K h q i j →
        ∃ m m' x y w, anchor q = some (m,x) ∧ anchor (q + Port.displacement (i,true)) = some (m',y) ∧
          originalRouteEligible (B := B) L M K h g q (2*b^j) x y w := by
  let d := n+3
  let μ := rootedSignedLaw b d p rate
  let γ := gridDigitLaw b d
  let η := markedEnvironmentLaw d p
  let : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let : IsProbabilityMeasure η := by unfold η markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hG : MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d)
      μ (γ.prod (markedCutSampleLaw d p rate)) := measurePreserving_fst
  have hd : MeasurePreserving (fun z : RootedSignedSample b d => z.1.1) μ γ :=
    measurePreserving_fst.comp hG
  have hm : MeasurePreserving (fun z : RootedSignedSample b d => z.1.2.1) μ η :=
    (measurePreserving_fst (μ := η) (ν := latticeCutLaw d rate)).comp
      (measurePreserving_snd.comp hG)
  filter_upwards [hd.quasiMeasurePreserving.ae
    (digitRootBox_exhausts_ae (B := B) (d := d) (by omega : 1 < b) (NeZero.pos B)),
    hm.quasiMeasurePreserving.ae (markedEnvironment_blank_ae d p)] with z hex hblank
  intro g anchor j hj
  have hgood : g ∉ neighborAnchorBad (B := B) L M K h q i j := by
    cases j with
    | zero => exact hj
    | succ j => exact hj.2
  obtain ⟨m,hm,x,hx⟩ := originalAnchor_some_of_heightGood hb L M K h hsize hpos j z q
    (fun ha => hgood (Or.inl ha))
  obtain ⟨m',hm',y,hy⟩ := originalAnchor_some_of_heightGood hb L M K h hsize hpos j z
    (q + Port.displacement (i,true)) (fun ha => hgood (Or.inr ha))
  obtain ⟨w,ml,mr,x',y',hl,hr,hroute⟩ :=
    originalAnchorRouteWordEligible_exists hb L M K h hcap hsize hpos g q i
      hex hblank m m' x y hx hy
  have le : (ml,x') = (m,x) := Option.some.inj (hl.symm.trans hx)
  have re : (mr,y') = (m',y) := Option.some.inj (hr.symm.trans hy)
  have hml : ml ≤ j := (congrArg Prod.fst le).trans_le hm
  have hmr : mr ≤ j := (congrArg Prod.fst re).trans_le hm'
  have hR : 2*b^(max ml mr) ≤ 2*b^j :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (max_le hml hmr))
  refine ⟨ml,mr,x',y',w,hl,hr,hroute.1,hroute.2.1,fun a ha => ?_⟩
  obtain ⟨hp,hl,hr,hwin,hrest⟩ := hroute.2.2 a ha
  exact ⟨hp,hl,hr,fun k hk i => (hwin k hk i).trans (by exact_mod_cast hR),hrest⟩

theorem spatialAnchorValue_some (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (ref : Port d) (q x : Site d) (z : RootedSignedSample b d) (m : ℕ)
    (ha : zeroCutAnchor (B := B) L M K h (sampleMark z.1) (sampleMatching z.1)
      (sampleDigits z.1) q = some (m,x)) :
    spatialAnchorValue (B := B) L M K h rank f ref q z =
      chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f (.inl (x,ref)) := by
  unfold spatialAnchorValue
  change (match zeroCutAnchor (B := B) L M K h (sampleMark z.1)
      (sampleMatching z.1) (sampleDigits z.1) q with
    | none => 0
    | some (_,s) => ∫ tape, chartExitPayoff
        (reportedWalkChart (rootedGraphReport (B := B) L M K h rank z))
        (.inl (s,ref)) f tape ∂walkCoinLaw d) = _
  rw [ha,reportedWalkChart_eq_rootedInfiniteChart L M K h rank z ref]
  rfl

/-- The actual ordinary-law Fourier anchor increment has a uniform
mean bound linear in the physical mesh scale. The bound sums the true
ancestor shells before sending the cut rate to zero. -/
theorem exists_positiveNeighborAnchor_mean_le (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (rate : I) (ε : ℝ), 0 < ε → (rate : ℝ) = ε^2 →
      ∀ (k : Space (n+3)) (rank : State (n+3) → ℕ), Function.Injective rank →
      ∀ (ref : Port (n+3)) (q : Site (n+3)) (i : Fin (n+3)),
      let U := spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref
      (∫⁻ z, ENNReal.ofReal ‖U q z - U (q + Port.displacement (i,true)) z‖
        ∂rootedSignedLaw b (n+3) p rate) ≤ ENNReal.ofReal ε * C := by
  let d := n+3
  let R (j : ℕ) := 2*b^j
  let N (j : ℕ) : ℝ≥0∞ := (((2*R j+1)^d * B^d : ℕ) : ℝ≥0∞)
  let P : ℝ≥0∞ := Fintype.card (Port d)
  let G : ℝ≥0∞ := (ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ)) + 1))^(1/2 : ℝ)
  let tail : ℕ → ℝ≥0∞ := fun j => match j with | 0 => 1 | j+1 => 8*r^(2^j : ℕ)
  let budget (j : ℕ) : ℝ≥0∞ := N j ^ 2 * P * (G+1) * (tail j)^(1/2 : ℝ)
  have hG : G < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hbgt : (∑' j, budget j) < ⊤ := by
    have ht : (∑' j, N j ^ 2 * P * (G+1) * (tail j)^(1/2 : ℝ)) < ⊤ :=
      originalAncestor_scaledEnvelope_lt_top (B := B) (d := d) (by omega : 1 ≤ b)
        2 8 (G+1) r (by norm_num) (ENNReal.add_lt_top.mpr ⟨hG,by norm_num⟩) hr tail le_rfl (fun _ => le_rfl)
    exact ht
  refine ⟨2 * ∑' j, budget j, ENNReal.mul_lt_top (by norm_num) hbgt,?_⟩
  intro rate ε hε hrate k rank hrank ref q i
  intro U
  let μ := rootedSignedLaw b d p rate
  let γ := gridDigitLaw b d
  let η := markedEnvironmentLaw d p
  let g (z : RootedSignedSample b d) : AnchorGeometrySample b d := (z.1.1,z.1.2.1)
  let E (j : ℕ) := g ⁻¹' neighborAnchorShell (B := B) L M K h q i j
  let : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let : IsProbabilityMeasure η := by unfold η markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw markedCutSampleLaw; infer_instance
  have hg : MeasurePreserving g μ (γ.prod η) :=
    ((MeasurePreserving.id γ).prod
      (measurePreserving_fst (μ := η) (ν := latticeCutLaw d rate))).comp
        (measurePreserving_fst (μ := γ.prod (markedCutSampleLaw d p rate)) (ν := commonSignLaw d))
  have hE (j : ℕ) : MeasurableSet (E j) := hg.measurable (measurableSet_neighborAnchorShell L M K h q i j)
  have htail (j : ℕ) : μ (E j) ≤ tail j := by
    cases j with
    | zero => exact prob_le_one
    | succ j =>
      rw [hg.measure_preimage (measurableSet_neighborAnchorShell (B := B) L M K h q i (j+1)).nullMeasurableSet]
      exact (measure_mono Set.sdiff_subset).trans
        (originalLaw_neighborAnchorBad_le hb L K M h p q i j r hr hw)
  have hcover : (⋃ j, E j) =ᵐ[μ] univ := by
    filter_upwards [hg.quasiMeasurePreserving.ae
      (originalLaw_ae_neighborAnchorShell hb L K M h p q i r hr hw)] with z hz
    exact propext ⟨fun _ => mem_univ _,fun _ => mem_iUnion.mpr hz⟩
  let a (z : RootedSignedSample b d) (q : Site d) :=
    (zeroCutAnchor (B := B) L M K h (sampleMark z.1) (sampleMatching z.1) (sampleDigits z.1) q).getD (0,0)
  let x z := (a z q).2
  let q' := q + Port.displacement (i,true)
  let y z := (a z q').2
  let f := midpointFourierPayoff k ε
  let H j := anchorWindowInterruption (b := b) B q (R j)
  let F (z : RootedSignedSample b d) := ENNReal.ofReal ‖U q z - U q' z‖
  have hroute := originalNeighbor_anchor_route_on_shell hb L M K h p hcap hsize hpos rate q i
  have hsmall (j : ℕ) : (∫⁻ z in E j, F z ∂μ) ≤ 2 * ENNReal.ofReal ε * budget j := by
    have ha' : ∀ᵐ z ∂μ.restrict (E j), ∃ m m' x' y' w,
        zeroCutAnchor (B := B) L M K h (sampleMark z.1) (sampleMatching z.1)
          (sampleDigits z.1) q = some (m,x') ∧
        zeroCutAnchor (B := B) L M K h (sampleMark z.1) (sampleMatching z.1)
          (sampleDigits z.1) q' = some (m',y') ∧
        originalRouteEligible (B := B) L M K h (g z) q (R j) x' y' w := by
      filter_upwards [ae_restrict_of_ae hroute,ae_restrict_mem (hE j)] with z hz hj
      exact hz j hj
    have hw' : ∀ᵐ z ∂μ.restrict (E j), ∃ w,
        originalRouteEligible (B := B) L M K h (g z) q (R j) (x z) (y z) w := by
      filter_upwards [ha'] with z hz
      obtain ⟨m,m',x',y',w,hx,hy,hw⟩ := hz
      exact ⟨w,by simpa only [x,y,a,hx,hy,Option.getD_some] using hw⟩
    have hwindow := lintegral_originalRoute_grounded_window_le_interruption (B := B)
      L M K h rank hrank (by omega : 1 < b) p rate ε hε hrate k ref q (R j) (E j) x y
      id (MeasurePreserving.id μ) hw'
    have heq : (∫⁻ z in E j, F z ∂μ) =
        ∫⁻ z in E j, ENNReal.ofReal ‖chartGroundedWalkMean
          (rootedInfiniteChart (B := B) L M K h rank z) f (.inl (x z,ref)) -
          chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f (.inl (y z,ref))‖ ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ha'] with z hz
      obtain ⟨m,m',x',y',w,hx,hy,_⟩ := hz
      dsimp only [F, U]
      rw [spatialAnchorValue_some L M K h rank f ref q x' z m hx,
        spatialAnchorValue_some L M K h rank f ref q' y' z m' hy]
      simp [x,y,a,hx,hy]
    rw [heq]
    refine hwindow.trans ?_
    have hn : 1 ≤ N j := by
      have hn' : 0 < ((2*R j+1)^d * B^d : ℕ) :=
        Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (NeZero.pos B))
      change (1 : ℝ≥0∞) ≤ (((2*R j+1)^d * B^d : ℕ) : ℝ≥0∞)
      exact_mod_cast hn'
    have hd : 1 ≤ (d : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ d by dsimp [d]; omega)
    have hpd : (d : ℝ≥0∞) ≤ P := by
      simp only [P,Port,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
      exact le_mul_of_one_le_right' (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hcount : ((anchorWindowSites B q (R j)).card : ℝ≥0∞) * d ≤ N j * d :=
      mul_le_mul_left (by
        change ((anchorWindowSites B q (R j)).card : ℝ≥0∞) ≤ (((2*R j+1)^d * B^d : ℕ) : ℝ≥0∞)
        exact_mod_cast anchorWindowSites_card_le (B := B) q (R j)) _
    have hcut : μ (H j) ≤ (N j * d) * ENNReal.ofReal (ε^2) := by
      have h := rootedSignedLaw_anchorWindowInterruption_le (B := B) (b := b) q (R j) p rate
      rw [hrate] at h
      exact h.trans (mul_le_mul_left hcount _)
    have hGeom := measure_inter_le_half_power μ (E j) (H j) (tail j)
      ((N j * d) * ENNReal.ofReal (ε^2)) (htail j) hcut
    have heps : ENNReal.ofReal (ε^2) ^ (1/2 : ℝ) = ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_pow hε.le,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
      norm_num
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),heps] at hGeom
    have he₁ : (N j * (d : ℝ≥0∞))^(1/2 : ℝ) ≤ N j ^ 2 * P := by
      calc
        _ ≤ (N j * (d : ℝ≥0∞))^(1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hn hd) (by norm_num)
        _ = N j * d := ENNReal.rpow_one _
        _ ≤ _ := mul_le_mul' (by simpa only [pow_two,one_mul] using mul_le_mul_left hn (N j)) hpd
    have hmul := mul_le_mul_right (ENNReal.rpow_le_rpow (htail j) (by norm_num : (0 : ℝ) ≤ 1/2))
      (2 * ENNReal.ofReal ε * (N j ^ 2 * P * G))
    have hbad : 2 * μ (E j ∩ H j) ≤
        2 * ENNReal.ofReal ε * (N j ^ 2 * P * (tail j)^(1/2 : ℝ)) := by
      refine (mul_le_mul_right hGeom 2).trans ?_
      calc
        _ ≤ 2 * ((tail j)^(1/2 : ℝ) * ((N j ^ 2 * P) * ENNReal.ofReal ε)) := by gcongr
        _ = _ := by ac_rfl
    change 2 * ENNReal.ofReal ε * (N j ^ 2 * P * G * (μ (E j))^(1/2 : ℝ)) +
      2 * μ (E j ∩ H j) ≤ _
    calc
      _ ≤ (2 * ENNReal.ofReal ε * (N j ^ 2 * P * G * (tail j)^(1/2 : ℝ))) +
          (2 * ENNReal.ofReal ε * (N j ^ 2 * P * (tail j)^(1/2 : ℝ))) := by
        exact add_le_add (by simpa only [mul_assoc] using hmul) hbad
      _ = _ := by simp only [budget,mul_add,add_mul,mul_one]
  calc
    _ = ∫⁻ z in (⋃ j, E j), F z ∂μ := by rw [Measure.restrict_congr_set hcover,Measure.restrict_univ]
    _ ≤ ∑' j, ∫⁻ z in E j, F z ∂μ := lintegral_iUnion_le E F
    _ ≤ ∑' j, 2 * ENNReal.ofReal ε * budget j := ENNReal.tsum_le_tsum hsmall
    _ = _ := by rw [ENNReal.tsum_mul_left]; ac_rfl

end LorentzMirror.Homogenization
