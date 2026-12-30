import LorentzMirror.Homogenization.PhysicalFluxTerminalLeading
import LorentzMirror.Homogenization.PhysicalFluxSlotStability

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The actual terminal coefficient on a named outgoing cut half,
with vacancy charged zero. -/
noncomputable def activeTerminalAffineCoefficient (L M K h : ℝ)
    (rank : State d → ℕ) (J : State d → RootedSignedSample b d → ℝ)
    (i : Fin d) (a : State d) (z : RootedSignedSample b d) : ℝ :=
  if rootedOutgoingCutSource rank a z then
    rootedFluxDepartureCoefficient (B := B) L M K h (fun t => J t (observePositiveSigns rank z)) i z (.inr a)
  else 0

/-- Every actual terminal contribution is controlled by the named
jump second moment and the current square transported from the
true receiving core. -/
theorem ae_activeTerminalAffineCoefficient_sq_le (L M K h p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (rate : I) (hpos : 0 < (rate : ℝ)) (J : State d → RootedSignedSample b d → ℝ)
    (i : Fin d) (a : State d) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      ENNReal.ofReal ((activeTerminalAffineCoefficient (B := B) L M K h rank J i a z)^2) ≤
      2 * ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inr a) i 2 z) +
      2 * positiveObservedTerminalCurrentSq (B := B) L M K h J a (observePositiveSigns rank z) := by
  filter_upwards [ae_rootedFluxPairing (B := B) L M K h rank hr hb p rate hpos] with z hz
  by_cases ha : rootedOutgoingCutSource rank a z
  · obtain ⟨P⟩ := hz
    let e : RootedFluxArrow (B := B) L M K h rank z :=
      ⟨⟨.inr a,ha.1⟩,ha⟩
    have he : e.val.val = .inr a := rfl
    rw [activeTerminalAffineCoefficient,if_pos ha,← he,P.departureCoefficient_at_tail]
    rw [he,← (P.edgeCurrent_sq_eq_positiveObservedTerminalCurrentSq e a he J)]
    have hd := P.departureFluxSlotMoment_at_tail e i 2
    rw [he] at hd
    rw [hd,sq_abs]
    let x := P.displacement i e
    let y := P.edgeCurrent (fun t => J t (observePositiveSigns rank z)) e
    change ENNReal.ofReal ((x+y)^2) ≤ 2 * ENNReal.ofReal (x^2) + 2 * ENNReal.ofReal (y^2)
    have h := ENNReal.ofReal_le_ofReal (show (x+y)^2 ≤ 2*x^2+2*y^2 by nlinarith only [sq_nonneg (x-y)])
    simpa only [ENNReal.ofReal_add (by positivity : 0 ≤ 2*x^2) (by positivity : 0 ≤ 2*y^2),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] using h
  · simp only [activeTerminalAffineCoefficient,if_neg ha,zero_pow (by decide : (2:ℕ) ≠ 0),
      ENNReal.ofReal_zero,zero_le]

theorem uniform_terminalAffineCoefficient_sq_le (L M K h p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (rate : I) (hpos : 0 < (rate : ℝ)) (J : State d → RootedSignedSample b d → ℝ)
    (hJ : ∀ t, Measurable (J t)) (i : Fin d) (a : State d) (A V : ℝ≥0∞)
    (hA : (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inr a) i 4 z)
      ∂rootedSignedLaw b d p rate) ≤ A)
    (hV : (∫⁻ z, positiveObservedTerminalCurrentSq (B := B) L M K h J a z
      ∂positiveObservedLaw b d p rate rank) ≤ V) :
    (∫⁻ z, ENNReal.ofReal ((activeTerminalAffineCoefficient (B := B) L M K h rank J i a z)^2)
      ∂rootedSignedLaw b d p rate) ≤ 2 * (ENNReal.ofReal (rate : ℝ))^(1/2 : ℝ) * A^(1/2 : ℝ) + 2*V := by
  let μ := rootedSignedLaw b d p rate
  let F (z : RootedSignedSample b d) := ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inr a) i 2 z)
  let G := positiveObservedTerminalCurrentSq (B := B) L M K h J a
  let obs := observePositiveSigns (b := b) rank
  have ho := observePositiveSigns_preserves (b := b) p rate rank
  have hmF : Measurable F :=
    (measurable_rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inr a) i 2).ennreal_ofReal
  have hmG : Measurable G := measurable_positiveObservedTerminalCurrentSq L M K h J hJ a
  refine (lintegral_mono_ae (ae_activeTerminalAffineCoefficient_sq_le (B := B) L M K h p
    rank hr hb rate hpos J i a)).trans ?_
  change (∫⁻ z, 2*F z + 2*G (obs z) ∂μ) ≤ _
  have hh : Measurable (fun z => 2*F z) := measurable_const.mul hmF
  rw [lintegral_add_left hh,lintegral_const_mul _ hmF]
  have hg : (∫⁻ a, 2 * G (obs a) ∂μ) = 2 * ∫⁻ a, G a ∂positiveObservedLaw b d p rate rank := by
    change (∫⁻ a, 2 * (G ∘ obs) a ∂μ) = _
    rw [lintegral_const_mul _ (hmG.comp ho.measurable)]
    exact congrArg (fun x : ℝ≥0∞ => 2*x) (ho.lintegral_comp hmG)
  rw [hg,mul_assoc]
  exact add_le_add (mul_le_mul' le_rfl
    ((rootedTerminalDeparture_secondMoment_le (B := B) L M K h p rank rate a i).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hA (by norm_num))))) (mul_le_mul' le_rfl hV)

end LorentzMirror.Homogenization
