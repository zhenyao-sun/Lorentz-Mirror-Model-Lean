import LorentzMirror.Homogenization.SpatialCoreEnergyLimit
import LorentzMirror.Homogenization.SpatialCutSlotEnergy

open MeasureTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)

/-- Uniform per-slot energy of the actual, scaled Fourier gradient at
cut rate `ε^2`, in the fixed physical named frame for positive rates. -/
theorem rootedGroundedFourierScaledSlot_lintegral_le (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I)
    (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space d) (a : PhysicalDart d) :
    (∫⁻ z, ENNReal.ofReal (Complex.normSq
      (rootedGroundedWalkGradient (B := B) L M K slope rank (midpointFourierPayoff k ε) a z /
        (ε : ℂ))) ∂rootedSignedLaw b d p rate) ≤
        ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ)) + 1) := by
  let μ := rootedSignedLaw b d p rate
  let f := midpointFourierPayoff k ε
  let W := rootedGroundedWalkGradient (B := B) (b := b) L M K slope rank f a
  have hpos : 0 < (rate : ℝ) := by rw [hrate]; positivity
  have hN : Complex.normSq (ε : ℂ) = ε^2 := by rw [← Complex.sq_norm, Complex.norm_real, Real.norm_of_nonneg hε.le]
  change (∫⁻ z, ENNReal.ofReal (Complex.normSq (W z / (ε : ℂ))) ∂μ) ≤ _
  simp_rw [Complex.normSq_div,hN,div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg ε))]
  have hW : Measurable (fun z => ENNReal.ofReal (Complex.normSq (W z))) :=
    (Complex.continuous_normSq.measurable.comp
      (measurable_rootedGroundedWalkGradient (B := B) (b := b) L M K slope rank f a)).ennreal_ofReal
  rw [lintegral_const_mul _ hW]
  have hm : (∫⁻ z, ENNReal.ofReal (Complex.normSq (W z)) ∂μ) ≤
      ENNReal.ofReal (((B : ℝ)^d * (4 * (d : ℝ)) + 1) * ε^2) := by
    cases a with
    | inl a =>
      refine (rootedGroundedFourierCoreGradient_lintegral_le (B := B) L M K slope rank hr
        hb p rate hpos k ε a).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hrate, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg ε)
    | inr a =>
      refine (rootedGroundedWalkGradient_cut_lintegral_le (B := B) L M K slope rank f
        (fun q => (norm_midpointFourierPayoff k ε q).le) a p rate).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hrate]
      exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_left (by positivity))
  calc
    _ ≤ ENNReal.ofReal ((ε^2)⁻¹) * ENNReal.ofReal (((B : ℝ)^d * (4 * (d : ℝ)) + 1) * ε^2) :=
      mul_le_mul_of_nonneg_left hm zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg ε))]
      congr 1
      rw [mul_left_comm,inv_mul_cancel₀ (pow_ne_zero 2 hε.ne'),mul_one]

/-- Any finite named test window obeys one joint square bound under the
original signed law, with the physical base-cell normalization. -/
theorem rootedGroundedFourierScaledSlots_lintegral_le (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I)
    (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space d)
    (S : Finset (PhysicalDart d)) :
    (∫⁻ z, ((B : ℝ≥0∞)^d)⁻¹ * ∑ a ∈ S, ENNReal.ofReal (Complex.normSq
      (rootedGroundedWalkGradient (B := B) L M K slope rank (midpointFourierPayoff k ε) a z /
        (ε : ℂ))) ∂rootedSignedLaw b d p rate) ≤
      ((B : ℝ≥0∞)^d)⁻¹ * (S.card : ℝ≥0∞) * ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ)) + 1) := by
  let F (a : PhysicalDart d) (z : RootedSignedSample b d) :=
    ENNReal.ofReal (Complex.normSq
      (rootedGroundedWalkGradient (B := B) L M K slope rank (midpointFourierPayoff k ε) a z /
        (ε : ℂ)))
  have hF (a : PhysicalDart d) : Measurable (F a) :=
    (Complex.continuous_normSq.measurable.comp
      ((measurable_rootedGroundedWalkGradient (B := B) L M K slope rank _ a).div_const _)).ennreal_ofReal
  change (∫⁻ z, ((B : ℝ≥0∞)^d)⁻¹ * ∑ a ∈ S, F a z ∂_) ≤ _
  rw [lintegral_const_mul _ (Finset.measurable_sum S fun a _ => hF a),
    lintegral_finsetSum S (fun a _ => hF a),mul_assoc]
  gcongr
  calc
    _ ≤ ∑ _a ∈ S, ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ)) + 1) :=
      Finset.sum_le_sum fun a _ => rootedGroundedFourierScaledSlot_lintegral_le (B := B)
        L M K slope rank hr hb p rate ε hε hrate k a
    _ = _ := by simp [nsmul_eq_mul]

end LorentzMirror.Homogenization
