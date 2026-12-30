import LorentzMirror.Homogenization.RareRoot.OffRootSigns

open MeasureTheory Set
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

private theorem measurableSet_terminalForward (rank : State d → ℕ) (a e : State d) :
    MeasurableSet {bits | sharedPathForward rank bits a e = true} := by
  have he : {bits | sharedPathForward rank bits a e = true} =
      (fun bits : State d → Bool => bits (outgoingBitKey rank a e)) ⁻¹'
        {outgoingBitValue rank a e} := by
    ext bits
    exact (outgoingBit_eq_iff rank bits a e).symm
  rw [he]
  exact measurable_pi_apply _ (measurableSet_singleton _)

private theorem commonSignLaw_terminalForward (rank : State d → ℕ) (a e : State d) :
    commonSignLaw d {bits | sharedPathForward rank bits a e = true} = (2:ℝ≥0∞)⁻¹ := by
  let key : Unit ↪ State d := ⟨fun _ => outgoingBitKey rank a e,fun _ _ _ => Subsingleton.elim _ _⟩
  have he : {bits | sharedPathForward rank bits a e = true} =
      {bits | ∀ i, bits (key i) = outgoingBitValue rank a e} := by
    ext bits
    constructor
    · intro h _
      exact (outgoingBit_eq_iff rank bits a e).mpr h
    · intro h
      exact (outgoingBit_eq_iff rank bits a e).mp (h ())
  rw [he,commonSignLaw_injective_pattern,Fintype.card_unit,pow_one]

/-- The exact residual of replacing the sum of losses over the
two source halves by twice its restriction to double sources. -/
noncomputable def trueExitDoubleSourceResidual (rank : State d → ℕ)
    (a c e : State d) (payoff : PhysicalBond d → ℂ) (bits : State d → Bool) : ℂ :=
  let l := {bits | sharedPathForward rank bits (reverseState a) c = true}
  let r := {bits | sharedPathForward rank bits a e = true}
  let left := payoff (physicalBond a) - payoff (physicalBond c)
  let right := payoff (physicalBond a) - payoff (physicalBond e)
  l.indicator (fun _ => left) bits + r.indicator (fun _ => right) bits -
    (l ∩ r).indicator (fun _ => 2 * (left + right)) bits

theorem trueExitDoubleSourceResidual_measurable (rank : State d → ℕ)
    (a c e : State d) (payoff : PhysicalBond d → ℂ) :
    Measurable (trueExitDoubleSourceResidual rank a c e payoff) := by
  let l : Set (State d → Bool) := {bits | sharedPathForward rank bits (reverseState a) c = true}
  let r : Set (State d → Bool) := {bits | sharedPathForward rank bits a e = true}
  have hl : MeasurableSet l := measurableSet_terminalForward rank (reverseState a) c
  have hr : MeasurableSet r := measurableSet_terminalForward rank a e
  exact ((measurable_const.indicator hl).add (measurable_const.indicator hr)).sub
    (measurable_const.indicator (hl.inter hr))

theorem trueExitDoubleSourceResidual_norm_le (rank : State d → ℕ)
    (a c e : State d) (payoff : PhysicalBond d → ℂ) (h : ∀ b, ‖payoff b‖ ≤ 1)
    (bits : State d → Bool) : ‖trueExitDoubleSourceResidual rank a c e payoff bits‖ ≤ 12 := by
  let l : Set (State d → Bool) := {bits | sharedPathForward rank bits (reverseState a) c = true}
  let r : Set (State d → Bool) := {bits | sharedPathForward rank bits a e = true}
  let z := payoff (physicalBond a) - payoff (physicalBond c)
  let w := payoff (physicalBond a) - payoff (physicalBond e)
  have hz : ‖z‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [h (physicalBond a),h (physicalBond c)])
  have hw : ‖w‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [h (physicalBond a),h (physicalBond e)])
  have hzw : ‖2 * (z + w)‖ ≤ 8 := by
    rw [norm_mul]
    have hu := (norm_add_le z w).trans (add_le_add hz hw)
    norm_num
    linarith
  let x := l.indicator (fun _ => z) bits
  let y := r.indicator (fun _ => w) bits
  let q := (l ∩ r).indicator (fun _ => 2 * (z + w)) bits
  have hx : ‖x‖ ≤ 2 := (norm_indicator_le_norm_self (s := l) (fun _ => z) bits).trans hz
  have hy : ‖y‖ ≤ 2 := (norm_indicator_le_norm_self (s := r) (fun _ => w) bits).trans hw
  have hq : ‖q‖ ≤ 8 := (norm_indicator_le_norm_self (s := l ∩ r) (fun _ => 2*(z+w)) bits).trans hzw
  change ‖x + y - q‖ ≤ 12
  exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le x y) le_rfl).trans (by linarith))

/-- The true-exit replacement in (33) is exactly centered at every
physical cut, conditional on its frozen matching and cut readouts.
A cut whose two halves belong to the same piece has zero loss. -/
theorem trueExitDoubleSourceResidual_integral
    (ω : Environment d) (cut : PhysicalBond d → Bool) (rank : State d → ℕ)
    {a c e : State d} {n m : ℕ}
    (hc : terminalReadout ω (infiniteKept cut) a = some (n,c))
    (he : terminalReadout ω (infiniteKept cut) (reverseState a) = some (m,e))
    (payoff : PhysicalBond d → ℂ) :
    ∫ bits, trueExitDoubleSourceResidual rank a c e payoff bits ∂commonSignLaw d = 0 := by
  by_cases hca : c = a
  · have hrev : terminalReadout ω (infiniteKept cut) (reverseState a) =
        some (n,reverseState a) := by
      obtain ⟨ht,hex⟩ := terminalReadout_eq_some_iff.mp hc
      have hr := terminalReadout_eq_some_iff.mpr ⟨ht.reverse,stateAt_reverse_end ω a n⟩
      simpa only [hex,hca] using hr
    have her : e = reverseState a := congrArg Prod.snd (Option.some.inj (he.symm.trans hrev))
    simp [trueExitDoubleSourceResidual,hca,her]
  · let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
    let l : Set (State d → Bool) := {bits | sharedPathForward rank bits (reverseState a) c = true}
    let r : Set (State d → Bool) := {bits | sharedPathForward rank bits a e = true}
    let left := payoff (physicalBond a) - payoff (physicalBond c)
    let right := payoff (physicalBond a) - payoff (physicalBond e)
    have hl : MeasurableSet l := measurableSet_terminalForward rank (reverseState a) c
    have hr : MeasurableSet r := measurableSet_terminalForward rank a e
    have hmL : commonSignLaw d l = (2 : ℝ≥0∞)⁻¹ :=
      commonSignLaw_terminalForward rank (reverseState a) c
    have hmR : commonSignLaw d r = (2 : ℝ≥0∞)⁻¹ :=
      commonSignLaw_terminalForward rank a e
    have hm : commonSignLaw d (l ∩ r) = ((2 : ℝ≥0∞)⁻¹)^2 :=
      separatedRoot_twoOutgoing_signLaw ω cut rank hc he hca
    change (∫ bits, l.indicator (fun _ => left) bits + r.indicator (fun _ => right) bits -
      (l ∩ r).indicator (fun _ => 2 * (left + right)) bits ∂commonSignLaw d) = 0
    have hL : Integrable (l.indicator fun _ => left) (commonSignLaw d) :=
      (integrable_const left).indicator hl
    have hR : Integrable (r.indicator fun _ => right) (commonSignLaw d) :=
      (integrable_const right).indicator hr
    have hB : Integrable ((l ∩ r).indicator fun _ => 2 * (left + right)) (commonSignLaw d) :=
      (integrable_const _).indicator (hl.inter hr)
    have hs := integral_sub (hL.add hR) hB
    have ha := integral_add hL hR
    simp only [Pi.add_apply,Pi.sub_apply] at hs ha
    rw [hs,ha,integral_indicator hl,integral_indicator hr,integral_indicator (hl.inter hr)]
    simp only [setIntegral_const,Measure.real,hmL,hmR,hm,ENNReal.toReal_pow,ENNReal.toReal_inv,
      ENNReal.toReal_ofNat,Complex.real_smul]
    push_cast
    ring

end LorentzMirror.Homogenization
