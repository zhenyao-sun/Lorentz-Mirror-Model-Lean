import LorentzMirror.Homogenization.SpatialFluxCurrentSymmetry
import LorentzMirror.Homogenization.MassTransport

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Reversing all realized directions switches the indicated tail and
head, keeping the two actual physical port labels. -/
theorem ae_zeroOrientedJoin_global_reverse (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ a t,
      zeroOrientedJoin (B := B) L M K slope a t (reverseZeroSigns z) ↔
        zeroOrientedJoin (B := B) L M K slope t a z := by
  filter_upwards [ae_zeroOrientedJoin_reverse (B := B) L M K slope p rank hr hb hmiss] with z hz
  intro a t
  rw [hz t a]
  unfold zeroOrientedJoin zeroOutgoing zeroIncoming reverseZeroSigns observedZeroEndpoint
  simp only [Bool.not_eq_true']

/-- Current times displacement on one actual named oriented join. -/
noncomputable def zeroJoinedCurrentDisplacement (j : Fin d)
    (J : State d → RootedZeroSignedSample b d → ℝ) (a t : State d)
    (z : RootedZeroSignedSample b d) : ℝ :=
  J a z * (realSite t.1 j - realSite a.1 j)

/-- Nonnegative part of a signed current–displacement charge at each
physical cell pair. The ports are independently enumerated, preserving
parallel arrows and both incidences of loops. -/
noncomputable def zeroCurrentDisplacementCells (L M K slope : ℝ) (j : Fin d)
    (J : State d → RootedZeroSignedSample b d → ℝ) (sign : ℝ)
    (q r : Site d) (z : RootedZeroSignedSample b d) : ℝ≥0∞ :=
  ∑ a : WalkCellPort d B, ∑ t : WalkCellPort d B,
    if zeroOrientedJoin (B := B) L M K slope (walkCellState q a) (walkCellState r t) z
    then ENNReal.ofReal (sign * zeroJoinedCurrentDisplacement j J (walkCellState q a) (walkCellState r t) z)
    else 0

/-- The actual uncut head allocation and the tail allocation give
opposite current–displacement signs under reversal. As a result their
nonnegative and nonpositive magnitudes have equal total annealed mass. -/
theorem zeroCurrentDisplacement_cells_cancel (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (j : Fin d) (J : State d → RootedZeroSignedSample b d → ℝ)
    (hJ : ∀ a, Measurable (J a))
    (hcov : ∀ q a, ∀ᵐ z ∂zeroObservedLaw b d p rank,
      J a (shiftZeroObserved (B := B) q z) = J (shiftState (cellOffset B q) a) z)
    (hanti : ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ a t,
      zeroOrientedJoin (B := B) L M K slope a t z → J t z = -J a z)
    (hflip : ∀ a, ∀ᵐ z ∂zeroObservedLaw b d p rank, J a (reverseZeroSigns z) = -J a z) :
    (∫⁻ z, ∑' r : Site d, zeroCurrentDisplacementCells (B := B) L M K slope j J 1 0 r z
      ∂zeroObservedLaw b d p rank) =
    ∫⁻ z, ∑' r : Site d, zeroCurrentDisplacementCells (B := B) L M K slope j J (-1) 0 r z
      ∂zeroObservedLaw b d p rank := by
  let μ := zeroObservedLaw b d p rank
  let F := zeroCurrentDisplacementCells (B := B) L M K slope j J
  let sh := shiftZeroObserved (B := B) (b := b) (d := d)
  have hm (sign : ℝ) (q r : Site d) : Measurable (F sign q r) :=
    Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun t _ =>
      ((measurable_const.mul ((hJ (walkCellState q a)).mul measurable_const)).ennreal_ofReal).ite
        (measurableSet_zeroOrientedJoin (B := B) L M K slope _ _) measurable_const
  have hc (sign : ℝ) (q r u : Site d) : ∀ᵐ z ∂μ, F sign q r (sh u z) = F sign (q+u) (r+u) z := by
    filter_upwards [ae_zeroOrientedJoin_cellTranslate (B := B) L M K slope p rank hr hb,
      ae_all_iff.mpr (hcov u)] with z hz hc
    unfold F zeroCurrentDisplacementCells
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro t _
    have he := hz u (walkCellState q a) (walkCellState r t)
    rw [walkCellState_shift,walkCellState_shift,add_comm u q,add_comm u r] at he
    rw [he]
    split
    · unfold zeroJoinedCurrentDisplacement
      rw [show J (walkCellState q a) (sh u z) = J (shiftState (cellOffset B u) (walkCellState q a)) z
        from hc _, walkCellState_shift,add_comm u q]
      have hdisp : realSite (walkCellState (r+u) t).1 j - realSite (walkCellState (q+u) a).1 j =
          realSite (walkCellState r t).1 j - realSite (walkCellState q a).1 j := by
        rw [add_comm r u,add_comm q u,← walkCellState_shift,← walkCellState_shift]
        simp only [shiftState,realSite_add]
        change (realSite (cellOffset B u) j + realSite (walkCellState r t).1 j) -
          (realSite (cellOffset B u) j + realSite (walkCellState q a).1 j) = _
        ring
      rw [hdisp]
    · rfl
  have hswap (q r : Site d) : ∀ᵐ z ∂μ, F 1 q r (reverseZeroSigns z) = F (-1) r q z := by
    filter_upwards [ae_zeroOrientedJoin_global_reverse (B := B) L M K slope p rank hr hb hmiss,
      hanti,ae_all_iff.mpr hflip] with z hz ha hf
    unfold F zeroCurrentDisplacementCells
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro a _
    rw [hz]
    split
    · rename_i hjoin
      unfold zeroJoinedCurrentDisplacement
      rw [hf,ha _ _ hjoin]
      congr 1
      ring
    · rfl
  change (∫⁻ z, ∑' r : Site d, F 1 0 r z ∂μ) = ∫⁻ z, ∑' r : Site d, F (-1) 0 r z ∂μ
  rw [lintegral_tsum (fun r => (hm 1 0 r).aemeasurable)]
  calc
    _ = ∑' r : Site d, ∫⁻ z, F (-1) r 0 z ∂μ := by
      congr 1
      funext r
      rw [← (reverseZeroObserved_preserves (b := b) p rank hr).lintegral_comp (hm 1 0 r)]
      exact lintegral_congr_ae (hswap 0 r)
    _ = ∫⁻ z, ∑' r : Site d, F (-1) r 0 z ∂μ :=
      (lintegral_tsum (fun r => (hm (-1) r 0).aemeasurable)).symm
    _ = _ := (root_mass_transport_ae μ sh (fun q => shiftZeroObserved_preserves p q rank hr)
      (F (-1)) (hm (-1)) (hc (-1))).symm


/-- Tail-indexed physical current–displacement product in the original
uncut observed chart. The product is zero at a vacant or incoming slot. -/
noncomputable def zeroTailCurrentDisplacement (L M K slope : ℝ) (j : Fin d)
    (J : State d → RootedZeroSignedSample b d → ℝ) (a : State d) (z : RootedZeroSignedSample b d) : ℝ :=
  if zeroOutgoing (B := B) L M K slope a z then
    match observedZeroEndpoint (B := B) L M K slope a z with
    | some (.inl t) => zeroJoinedCurrentDisplacement j J a t z
    | _ => 0
  else 0

theorem measurable_zeroTailCurrentDisplacement (L M K slope : ℝ) (j : Fin d)
    (J : State d → RootedZeroSignedSample b d → ℝ) (hJ : ∀ a, Measurable (J a))
    (a : State d) :
    Measurable (zeroTailCurrentDisplacement (B := B) L M K slope j J a) := by
  let _ : MeasurableSpace (Option (PhysicalDart d)) := ⊤
  let _ : MeasurableSingletonClass (Option (PhysicalDart d)) := ⟨fun _ => trivial⟩
  have hg : MeasurableSet {z : RootedZeroSignedSample b d | zeroOutgoing (B := B) L M K slope a z} :=
    (measurableSet_zeroStarMem (B := B) L M K slope a).inter
      (measurableSet_eq_fun ((measurable_pi_apply a).comp measurable_snd) measurable_const)
  let f (e : Option (PhysicalDart d)) : ℝ := match e with
    | some (.inl t) => realSite t.1 j - realSite a.1 j
    | _ => 0
  have hf : Measurable (f ∘ observedZeroEndpoint (B := B) L M K slope a) :=
    (measurable_of_countable f).comp (measurable_observedZeroEndpoint (B := B) (b := b) L M K slope a)
  have hmeas : Measurable (fun z => if zeroOutgoing (B := B) L M K slope a z then
      J a z * f (observedZeroEndpoint (B := B) L M K slope a z) else 0) :=
    ((hJ a).mul hf).ite hg measurable_const
  convert hmeas using 1
  funext z
  by_cases h : zeroOutgoing (B := B) L M K slope a z
  · cases he : observedZeroEndpoint (B := B) L M K slope a z with
    | none => simp [zeroTailCurrentDisplacement,h,he,f]
    | some e =>
      cases e <;> simp [zeroTailCurrentDisplacement,h,he,f,zeroJoinedCurrentDisplacement]
  · simp [zeroTailCurrentDisplacement,h]

theorem zeroCurrentDisplacementCells_eq_tail (L M K slope : ℝ) (j : Fin d)
    (J : State d → RootedZeroSignedSample b d → ℝ) (sign : ℝ) (z : RootedZeroSignedSample b d) :
    (∑' r, zeroCurrentDisplacementCells (B := B) L M K slope j J sign 0 r z) =
      ∑ a : WalkCellPort d B, ENNReal.ofReal
        (sign * zeroTailCurrentDisplacement (B := B) L M K slope j J (walkCellState 0 a) z) := by
  unfold zeroCurrentDisplacementCells
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : zeroOutgoing (B := B) L M K slope (walkCellState 0 a) z
  · cases he : observedZeroEndpoint (B := B) L M K slope (walkCellState 0 a) z with
    | none => simp [zeroOrientedJoin,zeroTailCurrentDisplacement,ha,he]
    | some e =>
      cases e with
      | inr t => simp [zeroOrientedJoin,zeroTailCurrentDisplacement,ha,he]
      | inl t =>
        simp only [zeroOrientedJoin,zeroTailCurrentDisplacement,ha,true_and,he,Option.some.injEq,
          Sum.inl.injEq,if_true]
        have heq : (fun r : Site d => ∑ a' : WalkCellPort d B,
            if t = walkCellState r a' then ENNReal.ofReal
              (sign * zeroJoinedCurrentDisplacement j J (walkCellState 0 a) (walkCellState r a') z)
            else 0) =
            fun r => ∑ a' : WalkCellPort d B,
            if walkCellState r a' = t then ENNReal.ofReal
              (sign * zeroJoinedCurrentDisplacement j J (walkCellState 0 a) (walkCellState r a') z)
            else 0 := funext fun _ => Finset.sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl
        rw [heq,tsum_walkCellState_indicator]
        rw [walkCellState_reconstruct]
  · simp [zeroOrientedJoin,zeroTailCurrentDisplacement,ha]

/-- The actual current–displacement term on outgoing arrows has zero
mean per cell. The product-integrability input is the one used for (32). -/
theorem integral_zeroTailCurrentDisplacement_sum_eq_zero (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (j : Fin d) (J : State d → RootedZeroSignedSample b d → ℝ)
    (hJ : ∀ a, Measurable (J a))
    (hcov : ∀ q a, ∀ᵐ z ∂zeroObservedLaw b d p rank,
      J a (shiftZeroObserved (B := B) q z) = J (shiftState (cellOffset B q) a) z)
    (hanti : ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ a t,
      zeroOrientedJoin (B := B) L M K slope a t z → J t z = -J a z)
    (hflip : ∀ a, ∀ᵐ z ∂zeroObservedLaw b d p rank, J a (reverseZeroSigns z) = -J a z)
    (hI : ∀ a : WalkCellPort d B, Integrable
      (zeroTailCurrentDisplacement (B := B) L M K slope j J (walkCellState 0 a))
         (zeroObservedLaw b d p rank)) :
    (∫ z, ∑ a : WalkCellPort d B,
      zeroTailCurrentDisplacement (B := B) L M K slope j J (walkCellState 0 a) z
      ∂zeroObservedLaw b d p rank) = 0 := by
  let μ := zeroObservedLaw b d p rank
  let C (a : WalkCellPort d B) := zeroTailCurrentDisplacement (B := B) L M K slope j J (walkCellState 0 a)
  have hm a : Measurable (C a) := measurable_zeroTailCurrentDisplacement (B := B) L M K slope j J hJ _
  have hh := zeroCurrentDisplacement_cells_cancel (B := B) L M K slope p rank hr hb hmiss j J hJ hcov hanti hflip
  simp_rw [zeroCurrentDisplacementCells_eq_tail,one_mul,neg_one_mul] at hh
  have hep :
      (∫⁻ z, ∑ a : WalkCellPort d B, ENNReal.ofReal (C a z) ∂μ) =
        ∫⁻ z, ∑ a : WalkCellPort d B, ENNReal.ofReal (-C a z) ∂μ := hh
  rw [lintegral_finsetSum _ (fun a _ => (hm a).ennreal_ofReal),
    lintegral_finsetSum (f := fun a z => ENNReal.ofReal (-C a z)) _ (fun a _ => (hm a).neg.ennreal_ofReal)] at hep
  have hfin (a : WalkCellPort d B) : (∫⁻ z, ENNReal.ofReal (C a z) ∂μ) ≠ ∞ :=
    ((lintegral_ofReal_le_lintegral_enorm _).trans_lt (hI a).2).ne
  have hfin' (a : WalkCellPort d B) : (∫⁻ z, ENNReal.ofReal (-C a z) ∂μ) ≠ ∞ :=
    ((lintegral_ofReal_le_lintegral_enorm _).trans_lt (hI a).neg.2).ne
  change (∫ z, ∑ a, C a z ∂μ) = 0
  rw [integral_finset_sum _ (fun a _ => hI a)]
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hI _)]
  rw [Finset.sum_sub_distrib,← ENNReal.toReal_sum (fun a _ => hfin a),
      ← ENNReal.toReal_sum (fun a _ => hfin' a),hep,sub_self]

end LorentzMirror.Homogenization
