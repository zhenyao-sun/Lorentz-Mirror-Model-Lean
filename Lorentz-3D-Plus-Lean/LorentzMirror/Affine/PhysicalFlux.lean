import LorentzMirror.Affine.FaceFlux
import LorentzMirror.Moments.CutGraph

open scoped BigOperators

namespace LorentzMirror.Affine

open Moments

namespace CutVolume

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))

private theorem endpoint_exposedTurn (a : V.Dart) :
    V.endpoint (V.exposedTurn ω core a) = V.endpoint a := by
  classical
  cases a with
  | inr t => simp [Moments.CutVolume.exposedTurn]
  | inl x =>
    by_cases hx : x.1.val ∈ core <;>
      simp [Moments.CutVolume.exposedTurn, Moments.CutVolume.scatter,
        Moments.CutVolume.endpoint, hx]

/-- The drop of the cell test (or any vertex test) along a compressed jump
is the sum along its physical route. Repeated crossings and reversals are
retained with their actual signs. This also holds for labelled terminals. -/
theorem sum_route_drops (jump : V.Jump ω core) (test : V.Vertex → ℝ) :
    (∑ i : Fin ((V.alternating ω core).length jump),
      (test (V.endpoint (V.route ω core jump i)) -
        test (V.endpoint (V.cross (V.route ω core jump i))))) =
      test (V.tail ω core jump) - test (V.head ω core jump) := by
  let A := V.alternating ω core
  let g (n : ℕ) := test (V.endpoint ((A.step^[n] jump.val).val))
  have hc (i : Fin (A.length jump)) :
      test (V.endpoint (V.cross (V.route ω core jump i))) = g (i.val + 1) := by
    dsimp only [g]
    rw [Function.iterate_succ_apply', Alternating.step]
    change test (V.endpoint (V.cross (((A.step)^[i.val] jump.val).val))) =
      test (V.endpoint (V.exposedTurn ω core (V.cross (((A.step)^[i.val] jump.val).val))))
    rw [endpoint_exposedTurn V ω core]
  change (∑ i : Fin (A.length jump), (g i.val -
    test (V.endpoint (V.cross (V.route ω core jump i))))) = _
  simp only [hc]
  rw [Fin.sum_univ_eq_sum_range (fun j => g j - g (j + 1))]
  rw [sum_cell_drops]
  have hf : g (A.length jump) = test (V.head ω core jump) := by
    dsimp [g, Moments.CutVolume.head, Moments.CutVolume.tail, Moments.CutVolume.reverseJump]
    have hm := A.iterate_opposite (A.opposite jump)
    rw [A.length_opposite, A.opposite_opposite] at hm
    exact congrArg (fun a : V.ActiveDart ω => test (V.endpoint a.val)) hm
  rw [hf]
  rfl

end CutVolume

end LorentzMirror.Affine
