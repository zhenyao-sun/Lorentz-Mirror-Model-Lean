import LorentzMirror.Homogenization.SourceHarmonicStar
import LorentzMirror.Homogenization.SourceIncomingGradient
import LorentzMirror.Homogenization.PhysicalSlopeUniqueness
import LorentzMirror.Homogenization.PhysicalFluxObservedAffine
import LorentzMirror.Homogenization.CommonAmplitudeAlgebra

open Filter MeasureTheory
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero B] [NeZero b]

abbrev SourcePotential (b d : ℕ) := RootedZeroSignedSample b d → Site d → ℝ
abbrev SourceDepartureField (b d : ℕ) := RootedZeroSignedSample b d → State d → ℝ

private theorem sourcePair_fst_smul (c : ℝ) (P : SourcePotential b d × SourceDepartureField b d) :
    (c • P).1 = c • P.1 := rfl

private theorem sourcePair_snd_smul (c : ℝ) (P : SourcePotential b d × SourceDepartureField b d) :
    (c • P).2 = c • P.2 := rfl

private theorem sourceAnchorIncrement_add (L M K h : ℝ) (F G : SourcePotential b d) (q : Site d) :
    zeroObservedAnchorIncrement (B := B) L M K h (F+G) q =
      zeroObservedAnchorIncrement (B := B) L M K h F q + zeroObservedAnchorIncrement (B := B) L M K h G q := by
  funext z
  simp only [zeroObservedAnchorIncrement,Pi.add_apply,add_sub_add_comm]

private theorem sourceAnchorIncrement_smul (L M K h : ℝ) (c : ℝ) (F : SourcePotential b d) (q : Site d) :
    zeroObservedAnchorIncrement (B := B) L M K h (c • F) q =
      c • zeroObservedAnchorIncrement (B := B) L M K h F q := by
  funext z
  simp only [zeroObservedAnchorIncrement,Pi.smul_apply,smul_sub]

/-- The linear space of real stationary harmonic potentials and their
actual outgoing incidence fields. The potential has an arbitrary gauge. -/
noncomputable def sourceHarmonicIncidences (L M K h p : ℝ)
    (rank : State d → ℕ) : Submodule ℝ (SourcePotential b d × SourceDepartureField b d) where
  carrier := {P |
    (∀ a, Measurable (fun z => P.1 z a)) ∧
    (∀ q z x y, P.1 z (cellOffset B q+y)-P.1 z (cellOffset B q+x) =
      P.1 (shiftZeroObserved (B := B) q z) y-P.1 (shiftZeroObserved (B := B) q z) x) ∧
    (∀ q, MemLp (zeroObservedAnchorIncrement (B := B) L M K h P.1 q) 1 (zeroObservedLaw b d p rank)) ∧
    (∀ a, Measurable (fun z => P.2 z a)) ∧
    (∀ a, MemLp (fun z => P.2 z a) 2 (zeroObservedLaw b d p rank)) ∧
    (∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ q a, P.2 z (shiftState (cellOffset B q) a) =
      P.2 (shiftZeroObserved (B := B) q z) a) ∧
    ∀ᵐ z ∂zeroObservedLaw b d p rank,
      (∀ a, ¬ zeroOutgoing (B := B) L M K h a z → P.2 z a = 0) ∧
      (∀ a t, zeroOrientedJoin (B := B) L M K h a t z → P.2 z a = P.1 z t.1-P.1 z a.1) ∧
      ∀ y : AmbientCell d B, (∑ q : Port d, P.2 z (walkCellState 0 (y,q))) = 0}
  zero_mem' := by
    simp only [Set.mem_setOf_eq,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,measurable_const,
      sub_zero,implies_true,forall_const,Finset.sum_const_zero,Eventually.of_forall, true_and, and_true]
    constructor
    swap
    · intro _
      exact MemLp.zero
    intro q
    have he : zeroObservedAnchorIncrement (B := B) L M K h (0 : SourcePotential b d) q = 0 := by
      funext z
      simp [zeroObservedAnchorIncrement]
    rw [he]
    exact MemLp.zero
  add_mem' := by
    intro F G hF hG
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hF hG ⊢
    obtain ⟨hFm,hFc,hFa,hFwm,hFw₂,hFwc,hFw⟩ := hF
    obtain ⟨hGm,hGc,hGa,hGwm,hGw₂,hGwc,hGw⟩ := hG
    refine ⟨fun a => (hFm a).add (hGm a),?_,?_,fun a => (hFwm a).add (hGwm a),
      fun a => (hFw₂ a).add (hGw₂ a),?_,?_⟩
    · intro q z x y
      simpa only [Prod.fst_add,Pi.add_apply,add_sub_add_comm] using congrArg₂ (· + ·) (hFc q z x y) (hGc q z x y)
    · intro q
      simpa only [Prod.fst_add,sourceAnchorIncrement_add] using (hFa q).add (hGa q)
    · filter_upwards [hFwc,hGwc] with z hz hz'
      exact fun q a => congrArg₂ (· + ·) (hz q a) (hz' q a)
    · filter_upwards [hFw,hGw] with z hz hz'
      refine ⟨fun a ha => by simp only [Prod.snd_add,Pi.add_apply,hz.1 a ha,hz'.1 a ha,add_zero],?_,?_⟩
      · intro a t ht
        simpa only [Prod.snd_add,Prod.fst_add,Pi.add_apply,add_sub_add_comm] using
          congrArg₂ (· + ·) (hz.2.1 a t ht) (hz'.2.1 a t ht)
      · intro y
        simp only [Prod.snd_add,Pi.add_apply,Finset.sum_add_distrib,hz.2.2 y,hz'.2.2 y,add_zero]
  smul_mem' := by
    intro c F hF
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hF ⊢
    obtain ⟨hm,hc,ha,hwm,hw₂,hwc,hw⟩ := hF
    refine ⟨fun a => measurable_const.mul (hm a),?_,?_,fun a => measurable_const.mul (hwm a),
      fun a => (hw₂ a).const_smul c,?_,?_⟩
    · intro q z x y
      simpa only [sourcePair_fst_smul,Pi.smul_apply,smul_sub] using congrArg (c • ·) (hc q z x y)
    · intro q
      simpa only [sourcePair_fst_smul,sourceAnchorIncrement_smul] using (ha q).const_smul c
    · filter_upwards [hwc] with z hz
      exact fun q a => congrArg (c • ·) (hz q a)
    · filter_upwards [hw] with z hz
      refine ⟨fun a hA => by simp only [sourcePair_snd_smul,Pi.smul_apply,hz.1 a hA,smul_zero],?_,?_⟩
      · intro a t ht
        simpa only [sourcePair_snd_smul,sourcePair_fst_smul,Pi.smul_apply,smul_sub] using congrArg (c • ·) (hz.2.1 a t ht)
      · intro y
        simp only [sourcePair_snd_smul,Pi.smul_apply,← Finset.smul_sum,hz.2.2 y,smul_zero]

/-- The slope is the expected actual neighboring-anchor difference
per lattice length `B`. -/
noncomputable def sourceHarmonicSlope (L M K h p : ℝ) (rank : State d → ℕ) :
    sourceHarmonicIncidences (B := B) (b := b) L M K h p rank →ₗ[ℝ] PhysicalSlope d where
  toFun F := zeroObservedAnchorSlope (B := B) L M K h p rank F.val.1
  map_add' F G := by
    funext i
    have hF := F.property.2.2.1 (anchorCellUnit i)
    have hG := G.property.2.2.1 (anchorCellUnit i)
    unfold zeroObservedAnchorSlope
    simp only [Submodule.coe_add,Prod.fst_add,Pi.add_apply,sourceAnchorIncrement_add]
    rw [integral_add (memLp_one_iff_integrable.mp hF) (memLp_one_iff_integrable.mp hG),add_div]
  map_smul' c F := by
    funext i
    unfold zeroObservedAnchorSlope
    simp only [Submodule.coe_smul,sourcePair_fst_smul,Pi.smul_apply,sourceAnchorIncrement_smul,
      Pi.smul_apply,smul_eq_mul,RingHom.id_apply,integral_const_mul,mul_div_assoc]

/-- The physical outgoing flux from the common weak equation, per
physical cell volume, including its factor one half. -/
noncomputable def sourceHarmonicFlux (L M K h p : ℝ) (rank : State d → ℕ)
    (A : WalkCellPort d B → Fin d → RootedZeroSignedSample b d → ℝ)
    (hA : ∀ a i, MemLp (A a i) 2 (zeroObservedLaw b d p rank)) :
    sourceHarmonicIncidences (B := B) (b := b) L M K h p rank →ₗ[ℝ] PhysicalSlope d where
  toFun F i := (2*(B:ℝ)^d)⁻¹ * ∑ a : WalkCellPort d B,
    ∫ z, F.val.2 z (walkCellState 0 a) * A a i z ∂zeroObservedLaw b d p rank
  map_add' F G := by
    funext i
    have hF a := (F.property.2.2.2.2.1 (walkCellState 0 a)).integrable_mul (hA a i)
    have hG a := (G.property.2.2.2.2.1 (walkCellState 0 a)).integrable_mul (hA a i)
    have hI (a : WalkCellPort d B) :
        (∫ z, F.val.2 z (walkCellState 0 a) * A a i z + G.val.2 z (walkCellState 0 a) * A a i z
          ∂zeroObservedLaw b d p rank) =
        (∫ z, F.val.2 z (walkCellState 0 a) * A a i z ∂zeroObservedLaw b d p rank) +
        (∫ z, G.val.2 z (walkCellState 0 a) * A a i z ∂zeroObservedLaw b d p rank) :=
      integral_add (hF a) (hG a)
    simp only [Submodule.coe_add,Prod.snd_add,Pi.add_apply,add_mul,hI,Finset.sum_add_distrib,mul_add]
  map_smul' c F := by
    funext i
    simp only [Submodule.coe_smul,sourcePair_snd_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,
      integral_const_mul,← Finset.mul_sum]
    ring

/-- At zero anchored slope the original uncut walk forces the whole
outgoing incidence field to vanish. Consequently the flux functional
factors through slope, regardless of the choice of potential gauge. -/
theorem sourceHarmonicFlux_zero_of_slope_zero {n : ℕ} (hb : 3 ≤ b)
    (L M K h p : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (hmiss : ∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (hMass : 0 < zeroWalkRootMass (B := B) (b := b) L M K h p rank)
    (hblock : LatticeBlockMeanConclusions (zeroObservedLaw b (n+3) p rank) (shiftZeroObserved (B := B)))
    (C : ℝ) (hC : 0 ≤ C)
    (hdisp : ∀ j : ℕ, let μ := zeroWalkFinitePathLaw L M K h p rank hr true j
      let D (z : ZeroWalkHistory b (n+3) B j) := realSite (zeroWalkHistoryPosition L M K h j z) -
        realSite (walkCellSite B 0 (zeroWalkHistoryStart j z).2)
      Integrable (fun z => ‖D z‖^2) μ ∧ (∫ z, ‖D z‖^2 ∂μ) ≤ C*j)
    (A : WalkCellPort (n+3) B → Fin (n+3) → RootedZeroSignedSample b (n+3) → ℝ)
    (hA : ∀ a i, MemLp (A a i) 2 (zeroObservedLaw b (n+3) p rank))
    (P : sourceHarmonicIncidences (B := B) (b := b) L M K h p rank)
    (hSlope : sourceHarmonicSlope L M K h p rank P = 0) :
    sourceHarmonicFlux L M K h p rank A hA P = 0 := by
  obtain ⟨hm,hc,ha,hwm,hw₂,hwc,hw⟩ := P.property
  have hcompat : ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank,
      (∀ a, ¬ zeroOutgoing (B := B) L M K h a z → P.val.2 z a = 0) ∧
      (∀ a t, zeroOrientedJoin (B := B) L M K h a t z → P.val.2 z a = P.val.1 z t.1-P.val.1 z a.1) :=
    hw.mono fun _ hz => ⟨hz.1,hz.2.1⟩
  obtain ⟨G,hG₂,hG⟩ := exists_sourceActiveGradient L M K h p rank hr (by omega : 1 < b) hmiss
    P.val.1 P.val.2 hwm hw₂ hwc hcompat
  have hH := ae_zeroWalkPortMean_zero_of_outgoingStar L M K h p rank hr (by omega : 1 < b)
    hmiss P.val.1 P.val.2 hw
  have hz := ae_zeroObserved_zeroSlope_harmonicIncrement hb L M K h p hcap hsize hpos rank hr hmiss
    hMass hblock P.val.1 hm hc ha (congrFun hSlope) G hG₂ hG hH C hC hdisp
  have hZero (a : WalkCellPort (n+3) B) :
      ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, P.val.2 z (walkCellState 0 a) = 0 := by
    filter_upwards [hw,hz,ae_zeroObservedEnd_reciprocal (B := B) L M K h rank hr p (by omega : 1 < b)
      hmiss] with z hwz hzz hE
    by_cases ho : zeroOutgoing (B := B) L M K h (walkCellState 0 a) z
    · obtain ⟨t,_,ht,_,_⟩ := hE (walkCellState 0 a) ho.1
      have ha' : a.2 ∈ zeroWalkPorts L M K h true (z,a.1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩
      have hp := hzz a.1 a.2 ha'
      have he : zeroWalkChosenEndpoint (B := B) L M K h (z,a.1) (some a.2) = some (.inl t) := ht
      rw [zeroWalkPotentialChoice,he] at hp
      exact (hwz.2.1 _ _ ⟨ho,ht⟩).trans hp
    · exact hwz.1 _ ho
  funext i
  change (2*(B:ℝ)^(n+3))⁻¹ * (∑ a : WalkCellPort (n+3) B,
    ∫ z, P.val.2 z (walkCellState 0 a) * A a i z ∂zeroObservedLaw b (n+3) p rank) = 0
  have he (a : WalkCellPort (n+3) B) : (∫ z, P.val.2 z (walkCellState 0 a) * A a i z
      ∂zeroObservedLaw b (n+3) p rank) = 0 := by
    rw [← integral_zero (μ := zeroObservedLaw b (n+3) p rank) (G := ℝ)]
    exact integral_congr_ae ((hZero a).mono fun z hz => by simp [hz])
  simp [he]

end LorentzMirror.Homogenization
