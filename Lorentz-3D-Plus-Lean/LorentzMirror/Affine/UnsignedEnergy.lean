import LorentzMirror.Affine.FiniteTrial
import LorentzMirror.Affine.DualTrace

open scoped BigOperators

namespace LorentzMirror.Affine

open Moments DirectedNetwork

namespace CutVolume

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))

/-- Reorient a labelled physical arrow, reversing its representative exactly
when the new orientation requires it. -/
noncomputable def changeArrow (O O' : V.Orientation ω core) (e : V.Arrow ω core O) :
    V.Arrow ω core O' :=
  if h : O'.forward e.val = true then ⟨e.val, h⟩ else
    ⟨V.reverseJump ω core e.val, by rw [O'.reverse_forward]; cases hf : O'.forward e.val <;> simp_all⟩

/-- Reorienting a labelled jump is an equivalence, including loops and
direct terminal-to-terminal jumps. -/
noncomputable def arrowEquiv (O O' : V.Orientation ω core) :
    V.Arrow ω core O ≃ V.Arrow ω core O' where
  toFun := changeArrow V ω core O O'
  invFun := changeArrow V ω core O' O
  left_inv e := by
    unfold changeArrow
    by_cases hf : O'.forward e.val = true
    · simp [hf, e.property]
    · have ho : O.forward (V.reverseJump ω core e.val) = false := by
        rw [O.reverse_forward, e.property]
        rfl
      simp [hf, ho]
  right_inv e := by
    unfold changeArrow
    by_cases hf : O.forward e.val = true
    · simp [hf, e.property]
    · have ho : O'.forward (V.reverseJump ω core e.val) = false := by
        rw [O'.reverse_forward, e.property]
        rfl
      simp [hf, ho]

/-- The squared norm for the dual trace can be frozen before sampling the
full-path signs. It is determined by the unordered physical jumps. -/
theorem energyPair_eq_of_orientation (O O' : V.Orientation ω core)
    (u t : V.Interior ω core → ℝ) :
    (V.directed ω core O).energyPair u t = (V.directed ω core O').energyPair u t := by
  unfold energyPair
  apply Finset.sum_equiv (arrowEquiv V ω core O O')
  · simp
  · intro e _
    change (V.directed ω core O).gradient (zeroExtend u) e *
        (V.directed ω core O).gradient (zeroExtend t) e =
      (V.directed ω core O').gradient (zeroExtend u) (changeArrow V ω core O O' e) *
        (V.directed ω core O').gradient (zeroExtend t) (changeArrow V ω core O O' e)
    by_cases h : O'.forward e.val = true
    · simp [changeArrow, h, gradient, Moments.CutVolume.directed]
    · simp only [changeArrow, dite_eq_right h, gradient, Moments.CutVolume.directed,
        V.reverseJump_reverseJump]
      ring

theorem grounded_eq_of_orientation (O O' : V.Orientation ω core)
    (u : V.Interior ω core → ℝ) :
    (V.directed ω core O).grounded u = (V.directed ω core O').grounded u := by
  classical
  funext x
  let t : V.Interior ω core → ℝ := Pi.single x 1
  have h := energyPair_eq_of_orientation V ω core O O' t u
  rw [← (V.directed ω core O).grounded_green, ← (V.directed ω core O').grounded_green] at h
  simpa [t, Pi.single_apply, ite_mul] using h

theorem dualEnergy_eq_of_orientation (O O' : V.Orientation ω core)
    (r : V.Interior ω core → ℝ) :
    dualEnergy (V.directed ω core O) (V.reachesGround ω core O) r =
      dualEnergy (V.directed ω core O') (V.reachesGround ω core O') r := by
  let G := V.directed ω core O
  let G' := V.directed ω core O'
  let ug := V.reachesGround ω core O
  let ug' := V.reachesGround ω core O'
  let z := groundedInverse G ug r
  let z' := groundedInverse G' ug' r
  have h : z = z' := by
    apply G'.grounded_injective ug'
    have h₀ : G.grounded z = r := grounded_inverse_apply G ug r
    have h₁ : G'.grounded z' = r := grounded_inverse_apply G' ug' r
    rw [h₁, ← h₀]
    exact (grounded_eq_of_orientation V ω core O O' z).symm
  change G.energy z = G'.energy z'
  rw [h]
  exact energyPair_eq_of_orientation V ω core O O' z' z'

end CutVolume

end LorentzMirror.Affine
