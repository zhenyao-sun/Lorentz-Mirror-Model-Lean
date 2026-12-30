import LorentzMirror.Homogenization.PhysicalFluxHeadReadout
import LorentzMirror.Homogenization.PhysicalFluxHeadWeights

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal NNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- A physical port at a fixed offset moves the compact test by at
most that offset times the mesh scale. -/
theorem norm_fluxHeadWeight_offset_sub_le (ε : ℝ) (hε : 0 ≤ ε)
    (q : Site d) (a : State d) (ψ : Space d → ℂ) {C : ℝ≥0} (hψ : LipschitzWith C ψ) :
    ‖ψ (ε • rootedDartPosition (.inl (shiftState (cellOffset B q) a))) -
      ψ (ε • realSite (cellOffset B q))‖ ≤
      (C : ℝ) * ‖rootedDartPosition (.inl a)‖ * ε := by
  have he : rootedDartPosition (.inl (shiftState (cellOffset B q) a)) =
      realSite (cellOffset B q) + rootedDartPosition (.inl a) := by
    ext i
    exact coordinate_shiftDart (cellOffset B q) (.inl a) i
  have hl := hψ.dist_le_mul (ε • rootedDartPosition (.inl (shiftState (cellOffset B q) a)))
    (ε • realSite (cellOffset B q))
  rw [dist_eq_norm,dist_eq_norm,he,smul_add,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg hε] at hl
  rw [he,smul_add]
  exact hl.trans_eq (by ring)

private theorem norm_normalized_integral_le_lintegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ε : ℝ) (hε : 0 ≤ ε) (d : ℕ)
    (f : X → ℂ) (hf : Measurable f) :
    ‖(ε^d : ℝ) • ∫ x, f x ∂μ‖ ≤
      (∫⁻ x, (ENNReal.ofReal ε)^d * ENNReal.ofReal ‖f x‖ ∂μ).toReal := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hε _)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm f) (pow_nonneg hε _)).trans_eq ?_
  rw [lintegral_const_mul _ hf.norm.ennreal_ofReal]
  rw [integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hε]
  congr 1
  exact congrArg ENNReal.toReal (lintegral_congr (fun x => (ofReal_norm_eq_enorm (f x)).symm))

/-- Remove both the true head and the fixed spatial offset of a
single physical core slot. The input head error is the untruncated
original-law bound, and the offset uses only the original product L¹ norm. -/
theorem physicalFluxCoreHead_freezing_error_le
    (L M K h p : ℝ) (rank : State d → ℕ) (rate : I) (ε : ℝ) (hε : 0 < ε)
    (k : Space d) (ref : Port d) (a : State d) (T : Finset (Site d))
    (ψ : Space d → ℂ) (C : ℝ≥0) (hψ : LipschitzWith C ψ)
    (W V : ℝ) (hW : 0 ≤ W) (hV : 0 ≤ V) (hψb : ∀ x, ‖ψ x‖ ≤ W)
    (hT : ε^d * T.card ≤ V)
    (Z : RootedSignedSample b d → ℂ) (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (F : Site d → RootedSignedSample b d → ℝ) (hF : ∀ q, Measurable (F q))
    (K₁ : ℝ) (hK₁ : 0 ≤ K₁)
    (hi : ∀ q, Integrable (F q) (rootedSignedLaw b d p rate))
    (hK : ∀ q, (∫ z, |F q z| ∂rootedSignedLaw b d p rate) ≤ K₁) :
    let μ := rootedSignedLaw b d p rate
    let f := midpointFourierPayoff k ε
    let U := spatialAnchorValue (B := B) L M K h rank f ref
    let Y q := rootedFluxCoreHeadValue (B := B) L M K h rank f (shiftState (cellOffset B q) a)
    let ψ₁ q := ψ (ε • rootedDartPosition (.inl (shiftState (cellOffset B q) a)))
    let ψ₀ q := ψ (ε • realSite (cellOffset B q))
    let C₁ := ∫⁻ z, (ENNReal.ofReal ε)^d * ∑ q ∈ T,
      ENNReal.ofReal ‖(F q z : ℂ) * (Y q z - U q z)‖ ∂μ
    C₁ ≠ ∞ →
    ‖(ε^d : ℝ) • (∫ z, Z z * ∑ q ∈ T, ψ₁ q * (F q z : ℂ) * Y q z ∂μ) -
      (ε^d : ℝ) • (∫ z, Z z * ∑ q ∈ T, ψ₀ q * (F q z : ℂ) * U q z ∂μ)‖ ≤
      (ENNReal.ofReal W * C₁).toReal + V * ((C : ℝ) * ‖rootedDartPosition (.inl a)‖ * ε) * K₁ := by
  intro μ f U Y ψ₁ ψ₀ C₁ hC₁
  have hmU q : Measurable (U q) := measurable_spatialAnchorValue (B := B) L M K h rank f ref q
  have hmY q : Measurable (Y q) := measurable_rootedFluxCoreHeadValue (B := B) L M K h rank f _ ref
  have hUb q z : ‖U q z‖ ≤ 1 := norm_spatialAnchorValue_le (B := B) L M K h rank f ref q
    (fun t => (norm_midpointFourierPayoff k ε t).le) z
  have hYb q z : ‖Y q z‖ ≤ 1 := by
    dsimp only [Y,rootedFluxCoreHeadValue]
    cases rootedInfiniteArrowEnd (B := B) L M K h z (.inl (shiftState (cellOffset B q) a)) with
    | inl t => exact norm_chartWalkMean_le _ _ _ zero_le_one (fun t => (norm_midpointFourierPayoff k ε t).le)
    | inr t => simp [chartGroundedWalkMean]
  let P (w : Site d → ℂ) (X : Site d → RootedSignedSample b d → ℂ) (z : RootedSignedSample b d) :=
    Z z * ∑ q ∈ T, w q * (F q z : ℂ) * X q z
  have hPi (w : Site d → ℂ) (X : Site d → RootedSignedSample b d → ℂ)
      (hm : ∀ q, Measurable (X q)) (hx : ∀ q z, ‖X q z‖ ≤ 1) : Integrable (P w X) μ := by
    apply Integrable.bdd_mul
    · apply integrable_finsetSum
      intro q _
      exact (((hi q).ofReal.const_mul (w q)).mul_bdd (hm q).aestronglyMeasurable (Eventually.of_forall (hx q)))
    · exact hZ.aestronglyMeasurable
    · exact Eventually.of_forall hZb
  let R (z : RootedSignedSample b d) := Z z * ∑ q ∈ T, ψ₁ q * ((F q z : ℂ) * (Y q z-U q z))
  have hR : P ψ₁ Y - P ψ₁ U = R := by
    funext z
    simp only [Pi.sub_apply,P,R,← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hmR : Measurable R := hZ.mul (Finset.measurable_sum _ fun q _ =>
    measurable_const.mul ((Complex.continuous_ofReal.measurable.comp (hF q)).mul ((hmY q).sub (hmU q))))
  have hRbound z : ENNReal.ofReal ‖R z‖ ≤ ENNReal.ofReal W * ∑ q ∈ T,
      ENNReal.ofReal ‖(F q z : ℂ) * (Y q z-U q z)‖ := by
    have hb : ‖R z‖ ≤ W * ∑ q ∈ T, ‖(F q z : ℂ) * (Y q z-U q z)‖ := by
      unfold R
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hZb z)).trans ((norm_sum_le _ _).trans ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun q _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hψb _) (norm_nonneg _)
    exact (ENNReal.ofReal_le_ofReal hb).trans_eq
      (by rw [ENNReal.ofReal_mul hW, ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)])
  have hb₁ : ‖(ε^d : ℝ) • ∫ z, P ψ₁ Y z ∂μ - (ε^d : ℝ) • ∫ z, P ψ₁ U z ∂μ‖ ≤
      (ENNReal.ofReal W * C₁).toReal := by
    rw [← smul_sub,← integral_sub (hPi ψ₁ Y hmY hYb) (hPi ψ₁ U hmU hUb)]
    change ‖(ε^d : ℝ) • ∫ z, (P ψ₁ Y - P ψ₁ U) z ∂μ‖ ≤ _
    rw [hR]
    refine (norm_normalized_integral_le_lintegral μ ε hε.le d R hmR).trans ?_
    apply ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₁)
    let g (z : RootedSignedSample b d) := ∑ q ∈ T, ENNReal.ofReal ‖(F q z : ℂ) * (Y q z-U q z)‖
    have hgm : Measurable g := Finset.measurable_sum _ fun q _ =>
      (((Complex.continuous_ofReal.measurable.comp (hF q)).mul ((hmY q).sub (hmU q))).norm.ennreal_ofReal)
    have hgm' : Measurable (fun z => (ENNReal.ofReal ε)^d * g z) := measurable_const.mul hgm
    change _ ≤ ENNReal.ofReal W * ∫⁻ z, (ENNReal.ofReal ε)^d * g z ∂μ
    rw [← lintegral_const_mul _ hgm']
    apply lintegral_mono
    intro z
    have hz : (ENNReal.ofReal ε)^d * ENNReal.ofReal ‖R z‖ ≤
        (ENNReal.ofReal ε)^d * (ENNReal.ofReal W * g z) := mul_le_mul' le_rfl (hRbound z)
    exact hz.trans_eq (by rw [← mul_assoc, mul_comm ((ENNReal.ofReal ε)^d), mul_assoc])
  let δ q := ψ₁ q-ψ₀ q
  have hδ : P ψ₁ U - P ψ₀ U = P δ U := by
    funext z
    simp only [Pi.sub_apply,P,δ,← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hb₀ : ‖(ε^d : ℝ) • ∫ z, P ψ₁ U z ∂μ - (ε^d : ℝ) • ∫ z, P ψ₀ U z ∂μ‖ ≤
      V * ((C : ℝ) * ‖rootedDartPosition (.inl a)‖ * ε) * K₁ := by
    rw [← smul_sub,← integral_sub (hPi ψ₁ U hmU hUb) (hPi ψ₀ U hmU hUb)]
    change ‖(ε^d : ℝ) • ∫ z, (P ψ₁ U - P ψ₀ U) z ∂μ‖ ≤ _
    rw [hδ,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hε.le _)]
    have he (z : RootedSignedSample b d) : P δ U z =
        Z z * ∑ q ∈ T, δ q * U q z * (F q z : ℂ) := by
      unfold P
      congr 1
      exact Finset.sum_congr rfl fun q _ => by ring
    simp_rw [he]
    have hg := physicalFlux_block_pairing_error μ T δ Z U (fun q z => (F q z : ℂ))
      ε d hε.le hZb hUb
      (fun q _ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using (hi q).abs)
      (hZ.mul (Finset.measurable_sum _ fun q _ => (measurable_const.mul (hmU q)).mul
        (Complex.continuous_ofReal.measurable.comp (hF q)))).aestronglyMeasurable
      ((C : ℝ) * ‖rootedDartPosition (.inl a)‖ * ε) K₁
      (fun q _ => norm_fluxHeadWeight_offset_sub_le (B := B) ε hε.le q a ψ hψ)
      (fun q _ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hK q) (by positivity) hK₁
    exact hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT (by positivity)) hK₁)
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((ε^d : ℝ) • ∫ z, P ψ₁ U z ∂μ) _).trans (add_le_add hb₁ hb₀)

end LorentzMirror.Homogenization
