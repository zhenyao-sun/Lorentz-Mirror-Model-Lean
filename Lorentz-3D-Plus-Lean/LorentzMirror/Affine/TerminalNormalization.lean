import LorentzMirror.Affine.AssignmentEnergy

open scoped BigOperators

namespace LorentzMirror.Affine

open Moments

namespace CutVolume

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))

/-- Source status for the two labelled ends of a true terminal path is
complementary, for any orientation by full-path signs and any retained core. -/
theorem isSource_terminalExit_iff (s : V.PathSigns ω) (t : V.Terminal) :
    V.IsSource ω core (V.orientationFromSigns ω core s) (V.terminalExit ω t) ↔
      ¬ V.IsSource ω core (V.orientationFromSigns ω core s) t := by
  have hentry (t' : V.Terminal) :
      V.pathEntry ω (V.terminalJump ω core t').val = V.terminalJump ω ∅ t' :=
    V.pathEntry_eq_of_route ω _ _ ((V.alternating ω ∅).length_pos _) (i := 0) rfl
  have hexit : V.terminalJump ω ∅ (V.terminalExit ω t) =
      V.reverseJump ω ∅ (V.terminalJump ω ∅ t) := by
    change V.terminalPathEquiv ω (V.terminalExit ω t) = _
    simp only [Moments.CutVolume.terminalExit, Equiv.apply_symm_apply]
    rfl
  change s.forward (V.pathEntry ω (V.terminalJump ω core (V.terminalExit ω t)).val) = true ↔
    ¬ s.forward (V.pathEntry ω (V.terminalJump ω core t).val) = true
  rw [hentry, hentry, hexit, s.opposite_forward]
  cases s.forward (V.terminalJump ω ∅ t) <;> decide

open Classical in
/-- Count each actual physical path by its unique oriented source, or by
halving the sum over the labelled ends. This holds for every frozen sample
and hence requires no independence or posterior assertion. -/
theorem oriented_source_energy_eq_half_terminal (s : V.PathSigns ω) (p : ℝ) (axis : Fin d) :
    (∑ a, if V.IsSource ω core (V.orientationFromSigns ω core s) a then
      (p * V.terminalDisplacement ω a axis)^2 else 0) =
      (∑ a, (p * V.terminalDisplacement ω a axis)^2) / 2 := by
  let f (a : V.Terminal) := (p * V.terminalDisplacement ω a axis)^2
  let source (a : V.Terminal) := V.IsSource ω core (V.orientationFromSigns ω core s) a
  have hf (a : V.Terminal) : f (V.terminalExit ω a) = f a := by
    unfold f
    rw [V.terminalDisplacement_reverse]
    simp [PiLp.neg_apply, mul_neg]
  let e : V.Terminal ≃ V.Terminal :=
    ⟨V.terminalExit ω, V.terminalExit ω, V.terminalExit_involutive ω, V.terminalExit_involutive ω⟩
  have hbalance :
      (∑ a, if source a then f a else 0) = ∑ a, if source a then 0 else f a := by
    apply Finset.sum_equiv e
    · simp
    · intro a _
      change (if source a then f a else 0) = if source (V.terminalExit ω a)
        then 0 else f (V.terminalExit ω a)
      rw [hf]
      have hs : source (V.terminalExit ω a) ↔ ¬ source a :=
        isSource_terminalExit_iff V ω core s a
      by_cases ha : source a <;> simp_all
  have hs : (∑ a, f a) =
      (∑ a, if source a then f a else 0) + ∑ a, if source a then 0 else f a := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : source a <;> simp [ha]
  change (∑ a, if source a then f a else 0) = (∑ a, f a) / 2
  linarith

end CutVolume

end LorentzMirror.Affine
