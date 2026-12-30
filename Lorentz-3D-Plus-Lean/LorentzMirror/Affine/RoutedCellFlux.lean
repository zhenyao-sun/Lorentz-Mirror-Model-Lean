import LorentzMirror.Affine.PhysicalFlux
import LorentzMirror.Moments.DirectedCutGraph

open scoped BigOperators

namespace LorentzMirror.Affine

open Moments

namespace CutVolume

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
variable (O : V.Orientation ω core)
variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The flux of an arrow weight along every ordered crossing between two
cells. The cell labelling can distinguish outer terminal faces, and an arrow
can traverse a face more than once. -/
noncomputable def directedCellFlux (cell : V.Vertex → C) (w : V.Arrow ω core O → ℝ)
    (Q R : C) : ℝ :=
  ∑ e, ∑ i : Fin ((V.alternating ω core).length e.val),
    let a := V.route ω core e.val i
    if cell (V.endpoint a) = Q ∧ cell (V.endpoint (V.cross a)) = R then w e else 0

/-- Grouping by ordered faces on the actual finite routes exactly preserves
the action on a cell test. A reverse crossing contributes the opposite
test drop. Labels with equal cells contribute zero by construction. -/
theorem pair_directedCellFlux (cell : V.Vertex → C) (w : V.Arrow ω core O → ℝ)
    (test : C → ℝ) :
    (∑ Q, ∑ R, directedCellFlux V ω core O cell w Q R * (test Q - test R)) =
      ∑ e, w e * (test (cell (V.tail ω core e.val)) - test (cell (V.head ω core e.val))) := by
  classical
  let F (Q R : C) (e : V.Arrow ω core O) (i : Fin ((V.alternating ω core).length e.val)) :=
    let a := V.route ω core e.val i
    if cell (V.endpoint a) = Q ∧ cell (V.endpoint (V.cross a)) = R then w e else 0
  change (∑ Q, ∑ R, (∑ e, ∑ i, F Q R e i) * (test Q - test R)) = _
  simp only [Finset.sum_mul]
  calc
    _ = ∑ e, ∑ i, ∑ Q, ∑ R, F Q R e i * (test Q - test R) := by
      calc
        _ = ∑ Q, ∑ e, ∑ R, ∑ i, F Q R e i * (test Q - test R) :=
          Finset.sum_congr rfl fun Q _ => Finset.sum_comm
        _ = ∑ e, ∑ Q, ∑ R, ∑ i, F Q R e i * (test Q - test R) := Finset.sum_comm
        _ = ∑ e, ∑ Q, ∑ i, ∑ R, F Q R e i * (test Q - test R) :=
          Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun Q _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      trans ∑ i : Fin ((V.alternating ω core).length e.val), w e *
        (test (cell (V.endpoint (V.route ω core e.val i))) -
         test (cell (V.endpoint (V.cross (V.route ω core e.val i)))))
      · apply Finset.sum_congr rfl
        intro i _
        let a := V.route ω core e.val i
        simp only [F, ite_mul, zero_mul, ite_and, Finset.sum_ite_eq]
        simp
      · rw [← Finset.mul_sum]
        exact congrArg (w e * ·) (sum_route_drops V ω core e.val (test ∘ cell))

end CutVolume

end LorentzMirror.Affine
