import Mathlib.Analysis.Complex.Trigonometric
import LorentzMirror.Homogenization.RareRoot.RootedGroundedMeasurable
import LorentzMirror.Homogenization.RareRoot.AmbientGroundedCharge
import LorentzMirror.Homogenization.RareRoot.RootedAnnealedGroundedCharge
import LorentzMirror.Homogenization.RootedCurrentSignDisintegration

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory ProbabilityTheory Filter Filter
open scoped Classical unitInterval ENNReal Topology Topology

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero B] [NeZero b]

/-- The actual capped charge observed after centering at a specified
base cell of the large ambient cube. -/
noncomputable def centeredGroundedChargeAt (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (n : ℕ) (f : State d → ℂ)
    (r : PositiveRootSlot d) (R H : ℕ) (c : AmbientCell d (b^n))
    (z : MarkedCutSample d × (State d → Bool)) : ℝ :=
  let x := ambientCellCorner B c
  let V : CutVolume d := ⟨cube d (B*b^n),z.1.2⟩
  let U := rebaseVolume V x
  let ω := markedMatching z.1
  let core := uncenteredMarkedGridCore (B := B) (b := b) L M K h (fun y => (z.1.1 y).1) ω z.1.2 n
  finiteGroundedChargeAt U (translate x ω) (rebaseBox core x)
    (sharedPhysicalPathSigns U (translate x ω) rank hr z.2) f r R H

theorem centeredGroundedChargeAt_eq_rooted (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (n : ℕ) (f : State d → ℂ)
    (r : PositiveRootSlot d) (R H : ℕ) (digits : Fin d × ℕ → Fin b)
    (z : MarkedCutSample d × (State d → Bool)) :
    let c := digitAmbientRoot (fun i j => digits (i,j)) n
    centeredGroundedChargeAt (B := B) L M K h rank hr n f r R H c z =
      rootedFiniteGroundedChargeAt (B := B) L M K h rank hr n f r R H
        ((digits,translateMarkedCutSample (ambientCellCorner B c) z.1),z.2) := by
  intro c
  let x := ambientCellCorner B c
  let ω := markedMatching z.1
  let mark := fun y => (z.1.1 y).1
  let core := uncenteredMarkedGridCore (B := B) (b := b) L M K h mark ω z.1.2 n
  let K' := finiteMarkedGridCore (B := B) L M K h (fun y => mark (x+y)) (translate x ω)
    (fun i j => digits (i,j)) (z.1.2 ∘ shiftBond x) n
  have hcore : K' = rebaseBox core x :=
    finiteMarkedGridCore_eq_rebase_uncentered (B := B) L M K h mark ω z.1.2 (fun i j => digits (i,j)) n
  let V : CutVolume d := ⟨cube d (B*b^n),z.1.2⟩
  let U := rebaseVolume V x
  let s := sharedPhysicalPathSigns U (translate x ω) rank hr z.2
  change finiteGroundedChargeAt U (translate x ω) (rebaseBox core x) s f r R H =
    finiteGroundedChargeAt U (translate x ω) K' s f r R H
  rw [hcore]

theorem measurable_centeredGroundedChargeAt (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (n : ℕ) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (r : PositiveRootSlot d) (R H : ℕ) (c : AmbientCell d (b^n)) :
    Measurable (centeredGroundedChargeAt (B := B) L M K h rank hr n f r R H c) := by
  obtain ⟨digits,hd⟩ := digitAmbientRoot_surjective n c
  have ht : Measurable (translateMarkedCutSample (ambientCellCorner B c)) :=
    (translateMarkedCutSample_preserves 0 0 (ambientCellCorner B c)).measurable
  have hs : Measurable (fun z : MarkedCutSample d × (State d → Bool) =>
      ((digits,translateMarkedCutSample (ambientCellCorner B c) z.1),z.2)) :=
    (measurable_const.prodMk (ht.comp measurable_fst)).prodMk measurable_snd
  have hm := (measurable_rootedFiniteGroundedChargeAt (B := B) L M K h rank hr n f hf r R H).comp hs
  convert hm using 1
  funext z
  have he := centeredGroundedChargeAt_eq_rooted (B := B) L M K h rank hr n f r R H digits z
  dsimp only at he
  change digitAmbientRoot (fun i j => digits (i,j)) n = c at hd
  rw [hd] at he
  exact he

set_option maxHeartbeats 800000 in
theorem rootedFiniteGroundedChargeAt_lintegral_eq_centered (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (n : ℕ) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (r : PositiveRootSlot d) (R H : ℕ) (p : ℝ) (rate : I) :
    (∫⁻ z, ENNReal.ofReal (rootedFiniteGroundedChargeAt (B := B) (b := b)
      L M K h rank hr n f r R H z) ∂rootedSignedLaw b d p rate) =
    ∫⁻ z, ENNReal.ofReal (centeredGroundedChargeAt (B := B)
      L M K h rank hr n f r R H z.1 z.2)
      ∂((uniformOn (Set.univ : Set (AmbientCell d (b^n)))).prod
        ((markedCutSampleLaw d p rate).prod (commonSignLaw d))) := by
  let G (z : AmbientCell d (b^n) × MarkedCutSample d × (State d → Bool)) :=
    ENNReal.ofReal (centeredGroundedChargeAt (B := B) L M K h rank hr n f r R H z.1 z.2)
  have hG : Measurable G := measurable_from_prod_countable_right fun c =>
    ENNReal.measurable_ofReal.comp (measurable_centeredGroundedChargeAt (B := B)
      L M K h rank hr n f hf r R H c)
  have he := uncenterSignedSample_preserves (d := d) (B := B) (b := b) n p rate
  change _ = ∫⁻ z, G z ∂_
  rw [← he.map_eq,lintegral_map hG he.measurable]
  apply lintegral_congr
  rintro ⟨⟨digits,field⟩,bits⟩
  let c := digitAmbientRoot (fun j k => digits (j,k)) n
  let x := ambientCellCorner B c
  have hh := centeredGroundedChargeAt_eq_rooted (B := B) L M K h rank hr n f r R H
    digits (translateMarkedCutSample (-x) field,bits)
  dsimp only at hh
  change centeredGroundedChargeAt (B := B) L M K h rank hr n f r R H
      c (translateMarkedCutSample (-x) field,bits) =
    rootedFiniteGroundedChargeAt (B := B) L M K h rank hr n f r R H
      ((digits,translateMarkedCutSample x (translateMarkedCutSample (-x) field)),bits) at hh
  rw [translateMarkedCutSample_cancel] at hh
  exact congrArg ENNReal.ofReal hh.symm

set_option maxHeartbeats 900000 in
/-- Expected capped grounded energy at a uniform rooted physical
slot. Every finite comparison uses the actual original geometry,
physical cuts, and fair signs. The only boundary loss is the exact
ambient exterior terminal count. -/
theorem rootedFiniteGroundedChargeAt_expectation_le
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (f : State d → ℂ) (phase : Site d → ℂ)
    (hphase₁ : ∀ x, ‖phase x‖ = 1) (hphase : ∀ x a, f (shiftState x a) = phase x * f a)
    (hf : ∀ a, ‖f a‖ ≤ 1) (r : PositiveRootSlot d) (hrCell : r.1 ∈ CutVolume.cellSites 0 B)
    (R H : ℕ) (p : ℝ) (rate : I) :
    let sites := cube d (B*b^n)
    (∫⁻ z, ENNReal.ofReal (rootedFiniteGroundedChargeAt (B := B) (b := b)
      L M K h rank hr n f r R H z) ∂rootedSignedLaw b d p rate) ≤
    (Fintype.card (AmbientCell d (b^n)) : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal ((3 * H : ℝ) * ((LorentzMirror.Affine.exteriorPortCount sites : ℝ) +
        (rate : ℝ) * ((sites.card * (2*d) - LorentzMirror.Affine.exteriorPortCount sites : ℕ) : ℝ))) := by
  intro sites
  let A := AmbientCell d (b^n)
  let ξ := markedCutSampleLaw d p rate
  let signs := commonSignLaw d
  let ν := uniformOn (Set.univ : Set A)
  let N : ℝ≥0∞ := Fintype.card A
  let _ : IsProbabilityMeasure signs := by unfold signs commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let F (c : A) (z : MarkedCutSample d × (State d → Bool)) :=
    centeredGroundedChargeAt (B := B) L M K h rank hr n f r R H c z
  let Ψ (z : A × MarkedCutSample d × (State d → Bool)) := ENNReal.ofReal (F z.1 z.2)
  have hΨ : Measurable Ψ := measurable_from_prod_countable_right fun c =>
    ENNReal.measurable_ofReal.comp (measurable_centeredGroundedChargeAt (B := B)
      L M K h rank hr n f hf r R H c)
  let assoc := measurePreserving_prodAssoc ν ξ signs
  let Ψ' (z : (A × MarkedCutSample d) × (State d → Bool)) := Ψ (MeasurableEquiv.prodAssoc z)
  have hΨ' : Measurable Ψ' := hΨ.comp assoc.measurable
  have hν : ν = N⁻¹ • Measure.count := by
    ext s hs
    rw [show ν s = Measure.count s / Fintype.card A from uniformOn_univ,
      Measure.smul_apply,smul_eq_mul,ENNReal.div_eq_inv_mul]
  let term (c : CutSample sites) := (3 * H : ℝ) * (Fintype.card (sampleVolume sites c).Terminal : ℝ)
  have hterm (z : MarkedCutSample d) :
      (∑ c : A, ∫⁻ bits, ENNReal.ofReal (F c (z,bits)) ∂signs) ≤
        ENNReal.ofReal (term ((internalBonds sites).restrict z.2)) := by
    let V : CutVolume d := ⟨sites,z.2⟩
    let ω := markedMatching z
    let C := uncenteredMarkedGridCore (B := B) (b := b) L M K h (fun y => (z.1 y).1) ω z.2 n
    let T (s : V.PathSigns ω) :=
      ∑ a ∈ positiveRootSlots V, finiteGroundedChargeAt V ω C s f a R H
    let S := sharedPhysicalPathSigns V ω rank hr
    have hmeas (U : CutVolume d) (η : Environment d) :
        Measurable (sharedPhysicalPathSigns U η rank hr) :=
      measurable_to_countable' (measurableSet_sharedPhysicalPathSigns U η rank hr)
    have hInt {Y : Type} [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
        (G : Y → ℝ) (j : (State d → Bool) → Y) (hj : Measurable j) :
        Integrable (fun bits => G (j bits)) signs := by
      let _ : IsFiniteMeasure (signs.map j) := signs.isFiniteMeasure_map j
      exact (integrable_map_measure (measurable_of_countable G).aestronglyMeasurable
        hj.aemeasurable).mp (SimpleFunc.ofFinite G).integrable_of_isFiniteMeasure
    have hcInt (c : A) : Integrable (fun bits => F c (z,bits)) signs := by
      let x := ambientCellCorner B c
      let U := rebaseVolume V x
      exact hInt (fun s => finiteGroundedChargeAt U (translate x ω) (rebaseBox C x) s f r R H)
        (sharedPhysicalPathSigns U (translate x ω) rank hr) (hmeas U (translate x ω))
    have hCNonneg (c : A) (bits : State d → Bool) : 0 ≤ F c (z,bits) :=
      finiteGroundedChargeAt_nonneg _ _ _ _ _ _ _ _
    have hconvert (c : A) : (∫⁻ bits, ENNReal.ofReal (F c (z,bits)) ∂signs) =
        ENNReal.ofReal (∫ bits, F c (z,bits) ∂signs) :=
      (ofReal_integral_eq_lintegral_ofReal (hcInt c) (ae_of_all _ (hCNonneg c))).symm
    simp_rw [hconvert]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => integral_nonneg (hCNonneg c))]
    apply ENNReal.ofReal_le_ofReal
    refine (ambientFixedSlot_groundedCharge_integral_signs_le V (NeZero.pos B) rfl
      ω C rank hr f phase hphase₁ hphase hf r hrCell R H).trans ?_
    change (∫ bits, T (S bits) ∂signs) ≤ _
    have hmajor (bits) : T (S bits) ≤ term ((internalBonds sites).restrict z.2) := by
      let s := S bits
      let u := groundedPhysicalHarmonicWalk V ω C s f
      let G := V.directed ω C (V.orientationFromSigns ω C s)
      calc
        T s = finiteDoubleSourceEndpointCharge V ω C s 1 R H (positiveRootSlots V) (fun _ => True)
            (fun e => Complex.normSq (u (G.head e) - u (G.tail e))) := by
          simpa only [T,finiteGroundedChargeAt,true_and,and_true] using
            finiteGroundedWindow_charge_eq V ω C s f R H (positiveRootSlots V) (fun _ => True)
        _ ≤ (3 * H : ℝ) * @Fintype.card V.Terminal V.instFintypeTerminal :=
          finiteDoubleSource_grounded_harmonic_charge V ω C s 1 R H
            (positiveRootSlots V) (fun _ => True) f hf
        _ = _ := by
          unfold term
          have he := fullCutVolume_terminalCount sites z.2
          have hl : Nat.card V.Terminal = @Fintype.card V.Terminal V.instFintypeTerminal :=
            @Nat.card_eq_fintype_card V.Terminal V.instFintypeTerminal
          have he' := hl.symm.trans (he.trans (Nat.card_eq_fintype_card))
          exact congrArg (fun n : ℕ => (3 * H : ℝ) * (n : ℝ)) he'
    simpa using integral_mono (hInt T S (hmeas V ω)) (integrable_const (term ((internalBonds sites).restrict z.2)))
      (show (fun bits => T (S bits)) ≤ fun _ => term ((internalBonds sites).restrict z.2) from hmajor)
  have hpCut : MeasurePreserving (fun z : MarkedCutSample d => (internalBonds sites).restrict z.2)
      ξ (cutLaw sites rate) :=
    (show MeasurePreserving (internalBonds sites).restrict (latticeCutLaw d rate) (cutLaw sites rate) from
      ⟨(internalBonds sites).measurable_restrict,Measure.infinitePi_map_restrict _⟩).comp
      measurePreserving_snd
  have hi : Integrable term (cutLaw sites rate) := (SimpleFunc.ofFinite term).integrable_of_isFiniteMeasure
  rw [rootedFiniteGroundedChargeAt_lintegral_eq_centered L M K h rank hr n f hf r R H p rate]
  change (∫⁻ z, Ψ z ∂ν.prod (ξ.prod signs)) ≤ _
  rw [← assoc.map_eq,lintegral_map hΨ assoc.measurable]
  change (∫⁻ z, Ψ' z ∂(ν.prod ξ).prod signs) ≤ _
  rw [lintegral_prod Ψ' hΨ'.aemeasurable,
    lintegral_prod_symm _ (hΨ'.lintegral_prod_right').aemeasurable]
  calc
    _ = ∫⁻ z : MarkedCutSample d, N⁻¹ * ∑ c : A, ∫⁻ bits, ENNReal.ofReal (F c (z,bits)) ∂signs ∂ξ := by
      apply lintegral_congr
      intro z
      rw [hν,lintegral_smul_measure,lintegral_count,tsum_fintype]
      rfl
    _ ≤ ∫⁻ z : MarkedCutSample d, N⁻¹ * ENNReal.ofReal (term ((internalBonds sites).restrict z.2)) ∂ξ := by
      apply lintegral_mono
      intro z
      exact mul_le_mul_right (hterm z) _
    _ = N⁻¹ * (∫⁻ c, ENNReal.ofReal (term c) ∂cutLaw sites rate) := by
      have hm : Measurable (fun c => ENNReal.ofReal (term c)) :=
        ENNReal.measurable_ofReal.comp (measurable_of_countable _)
      have hmul := lintegral_const_mul (μ := ξ) N⁻¹ (hm.comp hpCut.measurable)
      exact hmul.trans (congrArg (N⁻¹ * ·) (hpCut.lintegral_comp hm))
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun c => by unfold term; positivity))]
      unfold term
      rw [integral_const_mul,LorentzMirror.Affine.expected_terminal_count]

/-- Fourier payoff at the physical midpoint of the terminal bond.
The parameter `ε` multiplies the original physical coordinates. -/
noncomputable def groundedFourierPayoff (k : Fin d → ℝ) (ε : ℝ) (a : State d) : ℂ :=
  Complex.exp (Complex.I * (↑(ε * ∑ j, k j * bondMidpoint a j) : ℂ))

noncomputable def groundedFourierPhase (k : Fin d → ℝ) (ε : ℝ) (x : Site d) : ℂ :=
  Complex.exp (Complex.I * (↑(ε * ∑ j, k j * realSite x j) : ℂ))

theorem groundedFourierPayoff_norm (k : Fin d → ℝ) (ε : ℝ) (a : State d) :
    ‖groundedFourierPayoff k ε a‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem groundedFourierPhase_norm (k : Fin d → ℝ) (ε : ℝ) (x : Site d) :
    ‖groundedFourierPhase k ε x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem groundedFourierPayoff_shift (k : Fin d → ℝ) (ε : ℝ) (x : Site d) (a : State d) :
    groundedFourierPayoff k ε (shiftState x a) =
      groundedFourierPhase k ε x * groundedFourierPayoff k ε a := by
  unfold groundedFourierPayoff groundedFourierPhase
  rw [bondMidpoint_shiftState]
  simp only [WithLp.ofLp_add,Pi.add_apply,mul_add,Finset.sum_add_distrib,Complex.ofReal_add,Complex.exp_add]

/-- The exterior terminal contribution disappears on the actual
uniformly rooted cubes at fixed rate. `B^d` is the exact number of
lattice sites per ambient root cell. -/
theorem rootedFiniteGroundedChargeAt_liminf_le
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (k : Fin d → ℝ) (ε p : ℝ) (rate : I)
    (r : PositiveRootSlot d) (hrCell : r.1 ∈ CutVolume.cellSites 0 B) (R H : ℕ) :
    Filter.liminf (fun n => ∫⁻ z, ENNReal.ofReal (rootedFiniteGroundedChargeAt (B := B) (b := b)
      L M K h rank hr n (groundedFourierPayoff k ε) r R H z) ∂rootedSignedLaw b d p rate) Filter.atTop ≤
      ENNReal.ofReal ((6*d*H : ℝ) * (B : ℝ)^d * (rate : ℝ)) := by
  let E (n : ℕ) :=
    (LorentzMirror.Affine.exteriorPortCount (cube d (B*b^n)) : ℝ) / (cube d (B*b^n)).card
  let c : ℝ := (3 * H : ℝ) * (B : ℝ)^d
  let D := (2*d : ℕ) * (rate : ℝ)
  have hE : Tendsto E atTop (𝓝 0) := by
    apply (LorentzMirror.Affine.cube_exteriorPort_fraction_tendsto_zero d).comp
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hn.trans ((Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb n)).trans
      (Nat.le_mul_of_pos_left _ (NeZero.pos B)))
  have hlim : Tendsto (fun n => ENNReal.ofReal (c * (E n + D))) atTop
      (𝓝 (ENNReal.ofReal ((6*d*H : ℝ) * (B : ℝ)^d * (rate : ℝ)))) := by
    have he : c * (0+D) = (6*d*H : ℝ) * (B : ℝ)^d * (rate : ℝ) := by
      dsimp [c,D]
      push_cast
      ring
    rw [← he]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hE.add_const D).const_mul c)
  rw [← hlim.liminf_eq]
  apply Filter.liminf_le_liminf (Eventually.of_forall ?_)
  intro n
  have hpw : 0 < b^n := Nat.pow_pos (NeZero.pos b)
  have hh := rootedFiniteGroundedChargeAt_expectation_le (B := B) (b := b) L M K h rank hr
    n (groundedFourierPayoff k ε) (groundedFourierPhase k ε) (groundedFourierPhase_norm k ε)
    (groundedFourierPayoff_shift k ε) (fun a => (groundedFourierPayoff_norm k ε a).le)
    r hrCell R H p rate
  dsimp only at hh
  refine hh.trans ?_
  let sites := cube d (B*b^n)
  let N := Fintype.card (AmbientCell d (b^n))
  have hN : 0 < (N : ℝ) := by
    haveI : Nonempty (AmbientCell d (b^n)) := ⟨fun _ => ⟨0,hpw⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hsites : 0 < (sites.card : ℝ) := by
    dsimp [sites]
    rw [card_cube]
    exact Nat.cast_pos.mpr (Nat.pow_pos (Nat.mul_pos (NeZero.pos B) hpw))
  let T : ℝ := (LorentzMirror.Affine.exteriorPortCount sites : ℝ) +
    (rate : ℝ) * ((sites.card * (2*d) - LorentzMirror.Affine.exteriorPortCount sites : ℕ) : ℝ)
  change (N : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((3 * H : ℝ) * T) ≤ _
  rw [show (N : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((3 * H : ℝ) * T) =
    ENNReal.ofReal (((3 * H : ℝ) * T) / (N : ℝ)) by
      rw [ENNReal.ofReal_div_of_pos hN,ENNReal.ofReal_natCast,ENNReal.div_eq_inv_mul]]
  apply ENNReal.ofReal_le_ofReal
  have ht := LorentzMirror.Affine.cube_expected_terminal_density_le d (B*b^n) rate
  rw [LorentzMirror.Affine.expected_terminal_count] at ht
  change T / (sites.card : ℝ) ≤ E n + D at ht
  have hv : (sites.card : ℝ) / N = (B : ℝ)^d := ambientCell_volume_ratio B (b^n) hpw
  calc
    _ = (3*H : ℝ) * ((sites.card : ℝ) / N) * (T / (sites.card : ℝ)) := by
      field_simp [hN.ne',hsites.ne']
    _ = c * (T / (sites.card : ℝ)) := by rw [hv]
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by dsimp [c]; positivity)

end LorentzMirror.Homogenization
