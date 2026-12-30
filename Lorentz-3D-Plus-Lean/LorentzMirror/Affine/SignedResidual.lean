import LorentzMirror.Affine.UnsignedEnergy

open MeasureTheory
open scoped BigOperators

namespace LorentzMirror.Affine

open Moments DirectedNetwork

namespace CutVolume

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))

noncomputable section

/-- The canonical full-path label of a compressed jump. -/
def fullPathLabel (e : V.Jump ω core) : V.PathRepresentative ω := by
  classical
  let a := V.pathEntry ω e.val
  exact if h : V.IsRepresentative ω a then ⟨a, h⟩
    else ⟨V.reverseJump ω ∅ a, (V.representative_reverse_iff ω a).2 h⟩

/-- Agreement of the chosen jump direction with the canonical full-path
direction, encoded as a deterministic sign before the path coin is drawn. -/
def referenceSign (e : V.Jump ω core) : ℝ := by
  classical
  exact if V.IsRepresentative ω (V.pathEntry ω e.val) then 1 else -1

theorem signedDirection_factor (e : V.Jump ω core) (coins : V.PathCoins ω) :
    Moments.CutVolume.realSign ((V.orientationFromSigns ω core (V.signsOfCoins ω coins)).forward e) =
      referenceSign V ω core e * V.coinSign ω (fullPathLabel V ω core e) coins := by
  classical
  let a := V.pathEntry ω e.val
  change Moments.CutVolume.realSign ((V.signsOfCoins ω coins).forward a) = _
  by_cases h : V.IsRepresentative ω a
  · have he : (V.signsOfCoins ω coins).forward a = coins ⟨a, h⟩ := by
      unfold Moments.CutVolume.signsOfCoins
      simp only [dite_eq_left h]
    have hl : fullPathLabel V ω core e = ⟨a, h⟩ := by
      unfold fullPathLabel
      rw [dite_eq_left h]
    rw [he, hl]
    simp [referenceSign, Moments.CutVolume.coinSign, ← show a = V.pathEntry ω e.val from rfl, h]
  · let r : V.PathRepresentative ω := ⟨V.reverseJump ω ∅ a, (V.representative_reverse_iff ω a).2 h⟩
    have he : (V.signsOfCoins ω coins).forward a = !(coins r) := by
      unfold Moments.CutVolume.signsOfCoins
      simp only [dite_eq_right h, r]
    have hl : fullPathLabel V ω core e = r := by
      unfold fullPathLabel
      rw [dite_eq_right h]
    rw [he, hl]
    have hs : referenceSign V ω core e = -1 := by unfold referenceSign; rw [ite_eq_right h]
    rw [hs]
    unfold Moments.CutVolume.coinSign Moments.CutVolume.realSign
    cases coins r <;> norm_num

/-- The first residual term on the actual random orientation can be tested
using a fixed reference orientation. Each reference arrow changes sign
exactly when its whole-path orientation changes. -/
theorem sign_linear_residual_eq (O : V.Orientation ω core) (coins : V.PathCoins ω)
    (p : ℝ) (axis : Fin d) (t : V.Interior ω core → ℝ) :
    let O' := V.orientationFromSigns ω core (V.signsOfCoins ω coins)
    (∑ e : V.Arrow ω core O',
      increment V ω core (V.signsOfCoins ω coins) axis p e *
        (zeroExtend t ((V.directed ω core O').tail e) +
          zeroExtend t ((V.directed ω core O').head e)) / 2) =
      ∑ e : V.Arrow ω core O,
        (referenceSign V ω core e.val * (p * V.displacement ω core O axis e) *
          (zeroExtend t ((V.directed ω core O).tail e) +
           zeroExtend t ((V.directed ω core O).head e)) / 2) *
        V.coinSign ω (fullPathLabel V ω core e.val) coins := by
  let O' := V.orientationFromSigns ω core (V.signsOfCoins ω coins)
  dsimp only
  symm
  apply Finset.sum_equiv (arrowEquiv V ω core O O')
  · simp
  · intro e _
    change _ = increment V ω core (V.signsOfCoins ω coins) axis p
      (changeArrow V ω core O O' e) * (zeroExtend t ((V.directed ω core O').tail
        (changeArrow V ω core O O' e)) + zeroExtend t ((V.directed ω core O').head
        (changeArrow V ω core O O' e))) / 2
    have he := signedDirection_factor V ω core e.val coins
    have hf (s a b c : ℝ) : s * a * b / 2 * c = (s * c) * (a * b / 2) := by ring
    rw [hf, ← he]
    by_cases h : O'.forward e.val = true
    · change (Moments.CutVolume.realSign (O'.forward e.val)) * _ = _
      rw [h]
      simp [increment, changeArrow, h, Moments.CutVolume.displacement,
        Moments.CutVolume.directed, gradient, Moments.CutVolume.realSign]
    · have hh : O'.forward e.val = false := Bool.eq_false_iff.mpr h
      change (Moments.CutVolume.realSign (O'.forward e.val)) * _ = _
      rw [hh]
      simp only [increment, changeArrow, dite_eq_right h, Moments.CutVolume.displacement,
        Moments.CutVolume.directed, gradient, V.reverseJump_reverseJump,
        Moments.CutVolume.realSign, Bool.false_eq_true, ite_false]
      ring

open Classical in
/-- The exact conditional second moment of the first residual term,
grouped by entire physical terminal paths in the frozen sample. -/
theorem integral_sq_sign_linear_residual (O : V.Orientation ω core)
    (p : ℝ) (axis : Fin d) (t : V.Interior ω core → ℝ) :
    let coeff (e : V.Arrow ω core O) := referenceSign V ω core e.val *
      (p * V.displacement ω core O axis e) *
      (zeroExtend t ((V.directed ω core O).tail e) +
        zeroExtend t ((V.directed ω core O).head e)) / 2
    (∫ c,
      (let O' := V.orientationFromSigns ω core (V.signsOfCoins ω c)
       ∑ e : V.Arrow ω core O', increment V ω core (V.signsOfCoins ω c) axis p e *
        (zeroExtend t ((V.directed ω core O').tail e) +
          zeroExtend t ((V.directed ω core O').head e)) / 2)^2
        ∂V.pathCoinLaw ω) =
      ∑ k, (∑ e : V.Arrow ω core O,
        if fullPathLabel V ω core e.val = k then coeff e else 0)^2 := by
  classical
  dsimp only
  have hh (c : V.PathCoins ω) := sign_linear_residual_eq V ω core O c p axis t
  simp_rw [hh]
  exact integral_sq_grouped_flux V ω (fun e : V.Arrow ω core O => fullPathLabel V ω core e.val) _


end

end CutVolume

end LorentzMirror.Affine
