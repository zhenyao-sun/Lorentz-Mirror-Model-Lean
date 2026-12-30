import LorentzMirror.Homogenization.RareRoot.GroundedChargeCapOne
import LorentzMirror.Homogenization.RareRoot.RootedDecoratedLimit

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory ProbabilityTheory
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Fixed physical cut names in the observation box around a coarse
comparison cube. Every original slot has a distinct physical bond. -/
noncomputable def coarseChargeBondWindow (B scale : ℕ) : Finset (PhysicalBond d) :=
  (physicalRootWindow 0 (groundedComparisonRadius B (3*scale))).image PositiveRootSlot.bond

theorem groundedCoarseCutSlots_card_le_unforced (B scale : ℕ) (c : PhysicalBond d → Bool) :
    ((groundedCoarseCutSlots B scale c).card : ℝ) ≤ unforcedCutCount (coarseChargeBondWindow B scale) c := by
  unfold unforcedCutCount cutBit
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (show (groundedCoarseCutSlots B scale c).card ≤
      ((coarseChargeBondWindow B scale).filter fun a => c a = true).card by
    rw [← Finset.card_image_of_injective _ positiveRootSlot_bond_injective]
    apply Finset.card_le_card
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hx,hc,_⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hx,hc⟩)

theorem coarseChargeBondWindow_card_le (B scale : ℕ) (hB : 0 < B) (hscale : 0 < scale) :
    (coarseChargeBondWindow (d := d) B scale).card ≤ d * (27*B*scale)^d := by
  have hside : 2*groundedComparisonRadius B (3*scale)+1 ≤ 27*B*scale := by
    have h₁ : B ≤ B*scale := Nat.le_mul_of_pos_right B hscale
    have h₂ : 1 ≤ B*scale := Nat.one_le_iff_ne_zero.mpr (by positivity)
    unfold groundedComparisonRadius
    nlinarith only [h₁,h₂]
  unfold coarseChargeBondWindow physicalRootWindow
  exact Finset.card_image_le.trans ((originalPortWindow_card _ _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hside _)))

/-- The actual signed escaping Palm upper-tail estimate, for these
physical coarse charge windows at all the requested dyadic scales. -/
theorem escapingSignedPalm_dyadic_coarseCutCap
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (a : State d) (rank : State d → ℕ)
    (hθ : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (R N : ℕ) (hR : 0 < R) (hd : 0 < d) {J : ℝ}
    (hJ : 2 ≤ J) (hJC : 2 * ((d : ℝ) * (27*B : ℝ)^d) ≤ J) :
    let C := (d : ℝ) * (27*B : ℝ)^d
    (escapingSignedPalm (b := b) p rate a rank {z | ∃ j < N,
      J * (1 + ((rate : ℝ) * (R : ℝ)^d) * ((2 : ℝ)^d)^j) ≤
        (groundedCoarseCutSlots B (R*2^j) (sampleCut z.1)).card}).toReal ≤
      4*C/J + 8*C/J^2 := by
  intro C
  let W (j : ℕ) := coarseChargeBondWindow (d := d) B (R*2^j)
  let U : Set (PhysicalBond d → Bool) := {c | ∃ j < N,
    J * (1 + ((rate : ℝ) * (R : ℝ)^d) * ((2 : ℝ)^d)^j) ≤ unforcedCutCount (W j) c}
  let P := rootedDoubleSourceProjection (b := b) (d := d)
  let A := escapingDoubleSource a rank
  let F : Set (DoubleSourceSample d) := Prod.fst ⁻¹' (Prod.snd ⁻¹' U)
  have hU : MeasurableSet U := by
    dsimp only [U]
    simp only [Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro j
    by_cases hj : j < N
    · simp only [hj,true_and,unforcedCutCount]
      exact measurableSet_le measurable_const (Finset.measurable_sum _ fun c _ => measurable_cutBit c)
    · simp [hj]
  have hF : MeasurableSet F := measurable_fst (measurable_snd hU)
  have hA := measurableSet_escapingDoubleSource a rank
  have hP := rootedDoubleSourceProjection_preserves (b := b) (d := d) p rate
  haveI := escapingSignedPalm_isProbability (b := b) p rate hpos a rank hθ
  have hmap : escapingSignedPalm (b := b) p rate a rank (P ⁻¹' F) =
      (doubleSourceSampleLaw d p rate)[F | A] := by
    change cond (rootedSignedLaw b d p rate) (P ⁻¹' A) (P ⁻¹' F) = _
    rw [cond_apply (hP.measurable hA),← Set.preimage_inter,
      hP.measure_preimage hA.nullMeasurableSet,hP.measure_preimage (hA.inter hF).nullMeasurableSet,← cond_apply hA]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (t := P ⁻¹' F) ?_)).trans ?_
  · rintro z ⟨j,hj,hj'⟩
    exact ⟨j,hj,hj'.trans (groundedCoarseCutSlots_card_le_unforced B _ _)⟩
  rw [hmap,escapingDoubleSource_cond_geometry p a rate hpos rank hθ (measurable_snd hU),
    cutSampleLaw_cond_escapingCutRoot_cuts p a rate hpos hθ hU]
  have he : forceRootCut (physicalBond a) ⁻¹' U = {c | ∃ j < N,
      J * (1 + ((rate : ℝ) * (R : ℝ)^d) * ((2 : ℝ)^d)^j) ≤
        rootedCutCount (physicalBond a) (W j) c} := by
    ext c
    simp [U,unforcedCutCount_forceRootCut]
  rw [he]
  have hbase : (2 : ℝ) ≤ 2^d := by
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (Nat.one_le_of_lt hd)
  refine rooted_dyadic_cut_cap_all (physicalBond a) rate W N
    (mul_nonneg rate.property.1 (by positivity)) hbase hJ hJC (by dsimp [C]; positivity) ?_
  intro j _
  have hcard := coarseChargeBondWindow_card_le (d := d) B (R*2^j) (NeZero.pos B) (by positivity)
  have hc : ((W j).card : ℝ) ≤ (d : ℝ) * ((27*B : ℝ) * (R * (2 : ℝ)^j))^d := by
    exact_mod_cast hcard
  refine (mul_le_mul_of_nonneg_right hc rate.property.1).trans_eq ?_
  dsimp [C]
  have hpow : ((2 : ℝ)^j)^d = ((2 : ℝ)^d)^j := by rw [← pow_mul,← pow_mul,Nat.mul_comm j d]
  simp only [mul_pow,hpow]
  ring

end LorentzMirror.Homogenization
