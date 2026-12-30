import LorentzMirror.Homogenization.SpatialScaledSlotEnergy
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Filter
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)

/-- The mixed bilinear pairing on a physical slot is bounded in the
original positive-rate L² law, for any common bounded multiplier. -/
theorem rootedGroundedFourierScaledSlot_pairing_le (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I)
    (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space d) (a : PhysicalDart d)
    (Z F : RootedSignedSample b d → ℂ) (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (hF : MemLp F 2 (rootedSignedLaw b d p rate)) :
    ‖∫ z, Z z * F z * (rootedGroundedWalkGradient (B := B) L M K slope rank
        (midpointFourierPayoff k ε) a z / (ε : ℂ)) ∂rootedSignedLaw b d p rate‖ ≤
      Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1) *
        Real.sqrt (∫ z, ‖F z‖^2 ∂rootedSignedLaw b d p rate) := by
  let μ := rootedSignedLaw b d p rate
  letI : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw gridDigitLaw commonSignLaw; infer_instance
  let W (z : RootedSignedSample b d) := rootedGroundedWalkGradient (B := B) L M K slope rank
    (midpointFourierPayoff k ε) a z / (ε : ℂ)
  let J (z : RootedSignedSample b d) := Z z * F z
  have hW : Measurable W :=
    (measurable_rootedGroundedWalkGradient (B := B) L M K slope rank _ a).div_const _
  have hW2 : MemLp W 2 μ := by
    apply MemLp.of_bound hW.aestronglyMeasurable (2 / ε)
    exact Eventually.of_forall fun z => by
      change ‖rootedGroundedWalkGradient (B := B) L M K slope rank (midpointFourierPayoff k ε) a z / (ε : ℂ)‖ ≤ _
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hε.le]
      exact div_le_div_of_nonneg_right
        (norm_rootedGroundedWalkGradient_le (B := B) L M K slope rank _
          (fun q => (norm_midpointFourierPayoff k ε q).le) a z) hε.le
  have hJ : MemLp J 2 μ := hF.mono (hZ.aestronglyMeasurable.mul hF.aestronglyMeasurable)
    (Eventually.of_forall fun z => by
      change ‖Z z * F z‖ ≤ _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hZb z))
  have hWb : (∫ z, ‖W z‖^2 ∂μ) ≤ (B : ℝ)^d * (4 * (d : ℝ)) + 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg ‖W z‖)
      (hW.norm.pow_const 2).aestronglyMeasurable]
    have h := rootedGroundedFourierScaledSlot_lintegral_le (B := B) L M K slope rank hr hb
      p rate ε hε hrate k a
    simp_rw [← Complex.sq_norm] at h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hJi := (memLp_two_iff_integrable_sq_norm hJ.aestronglyMeasurable).mp hJ
  have hFi := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hJb : (∫ z, ‖J z‖^2 ∂μ) ≤ ∫ z, ‖F z‖^2 ∂μ := by
    apply integral_mono hJi hFi
    intro z
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    change ‖Z z * F z‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hZb z)
  have hHolder := integral_mul_norm_le_Lp_mul_Lq
    (f := W) (g := J) Real.HolderConjugate.two_two
    (by norm_num; exact hW2) (by norm_num; exact hJ)
  simp only [Real.rpow_two, one_div] at hHolder
  change ‖∫ z, J z * W z ∂μ‖ ≤ _
  calc
    _ ≤ ∫ z, ‖J z * W z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ Real.sqrt (∫ z, ‖W z‖^2 ∂μ) * Real.sqrt (∫ z, ‖J z‖^2 ∂μ) := by
      simp only [norm_mul,Real.sqrt_eq_rpow,one_div]
      simp_rw [mul_comm (‖J _‖) (‖W _‖)]
      exact hHolder
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hWb) (Real.sqrt_le_sqrt hJb)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- A joint finite-window test uses one common multiplier and the
sum of the slot L² squares under the actual positive-rate law. -/
theorem rootedGroundedFourierScaledSlots_pairing_le (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
    (k : Space d) (S : Finset (PhysicalDart d)) (Z : RootedSignedSample b d → ℂ)
    (F : PhysicalDart d → RootedSignedSample b d → ℂ)
    (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (hF : ∀ a ∈ S, MemLp (F a) 2 (rootedSignedLaw b d p rate)) :
    ‖∑ a ∈ S, ∫ z, Z z * F a z * (rootedGroundedWalkGradient (B := B) L M K slope rank
        (midpointFourierPayoff k ε) a z / (ε : ℂ)) ∂rootedSignedLaw b d p rate‖ ≤
      Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1) * Real.sqrt (S.card : ℝ) *
        Real.sqrt (∑ a ∈ S, ∫ z, ‖F a z‖^2 ∂rootedSignedLaw b d p rate) := by
  let μ := rootedSignedLaw b d p rate
  let C := Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1)
  let E (a : PhysicalDart d) := ∫ z, ‖F a z‖^2 ∂μ
  let P (a : PhysicalDart d) := ∫ z, Z z * F a z * (rootedGroundedWalkGradient (B := B)
    L M K slope rank (midpointFourierPayoff k ε) a z / (ε : ℂ)) ∂μ
  have hE (a : PhysicalDart d) : 0 ≤ E a := integral_nonneg fun z => sq_nonneg _
  have hsum : (∑ a ∈ S, Real.sqrt (E a)) ≤ Real.sqrt (S.card : ℝ) * Real.sqrt (∑ a ∈ S, E a) := by
    simpa only [Real.sqrt_one,one_mul,Finset.sum_const,nsmul_eq_mul,mul_one] using
      (Real.sum_sqrt_mul_sqrt_le (f := fun _ => 1) (g := E) S (fun _ => zero_le_one) hE)
  change ‖∑ a ∈ S, P a‖ ≤ C * Real.sqrt (S.card : ℝ) * Real.sqrt (∑ a ∈ S, E a)
  calc
    _ ≤ ∑ a ∈ S, ‖P a‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ S, C * Real.sqrt (E a) := Finset.sum_le_sum fun a ha =>
      rootedGroundedFourierScaledSlot_pairing_le (B := B) L M K slope rank hr hb p rate
        ε hε hrate k a Z (F a) hZ hZb (hF a ha)
    _ ≤ _ := by
      rw [← Finset.mul_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)

/-- The weighted spatial sum uses the same multiplier for every
physical cell. Each local test is read at its translated named slot,
and the bound uses the finite-window L² cost in that cell. -/
theorem rootedGroundedFourierScaledSpatialPairing_le (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
    (k : Space d) (Q : Finset (Site d)) (S : Finset (PhysicalDart d))
    (Z : RootedSignedSample b d → ℂ) (F : Site d → PhysicalDart d → RootedSignedSample b d → ℂ)
    (ψ : Site d → ℂ) (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (hF : ∀ q ∈ Q, ∀ a ∈ S, MemLp (F q (shiftPhysicalDart (gridCellCorner B q) a))
      2 (rootedSignedLaw b d p rate)) :
    (ε * B)^d * ‖∑ q ∈ Q, ψ q * ∑ a ∈ S, ∫ z,
      Z z * F q (shiftPhysicalDart (gridCellCorner B q) a) z *
      (rootedGroundedWalkGradient (B := B) L M K slope rank (midpointFourierPayoff k ε)
        (shiftPhysicalDart (gridCellCorner B q) a) z / (ε : ℂ)) ∂rootedSignedLaw b d p rate‖ ≤
      (ε * B)^d * ∑ q ∈ Q, ‖ψ q‖ *
        (Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1) * Real.sqrt (S.card : ℝ) *
          Real.sqrt (∑ a ∈ S, ∫ z, ‖F q (shiftPhysicalDart (gridCellCorner B q) a) z‖^2
            ∂rootedSignedLaw b d p rate)) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun q hq => ?_
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let x := gridCellCorner B q
  let shift : PhysicalDart d ↪ PhysicalDart d :=
    ⟨shiftPhysicalDart x,Sum.map_injective.mpr ⟨shiftState_injective x,shiftState_injective x⟩⟩
  have hm (a : PhysicalDart d) (ha : a ∈ S.map shift) :
      MemLp (F q a) 2 (rootedSignedLaw b d p rate) := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
    exact hF q hq u hu
  have hs (a : PhysicalDart d) : shift a = shiftPhysicalDart (gridCellCorner B q) a := rfl
  have h := rootedGroundedFourierScaledSlots_pairing_le (B := B) L M K slope rank hr hb p rate ε hε hrate
    k (S.map shift) Z (F q) hZ hZb hm
  simp only [Finset.sum_map,Finset.card_map,hs] at h
  exact h

end LorentzMirror.Homogenization
