import LorentzMirror.Escape.Retention.GreedyRun
import Mathlib.Tactic.Ring
import LorentzMirror.Escape.Retention.CurrentEnergy
import Mathlib.Data.Fintype.BigOperators

namespace LorentzMirror.Retention.ArrowGraph

open scoped BigOperators Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : ArrowGraph V E)

/-- Boundary potentials are grounded at zero. -/
def grounded (u : V → ℝ) : Option V → ℝ
  | none => 0
  | some x => u x

/-- Edge energy counts each labelled directed edge once. -/
noncomputable def edgeEnergy (u : V → ℝ) : ℝ :=
  ∑ e, (grounded u (G.tail e) - grounded u (G.head e))^2

/-- Pairing a potential with the outgoing Laplacian in edge form. -/
noncomputable def outgoingQuadratic (u : V → ℝ) : ℝ :=
  ∑ e, grounded u (G.tail e) * (grounded u (G.tail e) - grounded u (G.head e))

private theorem sum_over_fibers {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (u : Y → ℝ) :
    ∑ a, u (f a) = ∑ v, ((Finset.univ.filter fun a => f a = v).card : ℝ) * u v := by
  classical
  rw [← Fintype.sum_fiberwise f]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h (a : {a // f a = v}) : u (f a.val) = u v := congrArg u a.property
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_subtype]

/-- The outgoing Laplacian on a balanced arrow graph has quadratic form equal
to half the edge energy, even if the oriented graph is nonreversible. -/
theorem edgeEnergy_eq_two_quadratic [DecidableEq E] (u : V → ℝ)
    (hb : ∀ v, (G.outgoing Finset.univ v).card = (G.incoming Finset.univ v).card) :
    G.edgeEnergy u = 2 * G.outgoingQuadratic u := by
  classical
  have hbalanced : (∑ a, grounded u (G.tail a)^2) = ∑ a, grounded u (G.head a)^2 := by
    rw [sum_over_fibers G.tail (fun x => grounded u x ^ 2),
      sum_over_fibers G.head (fun x => grounded u x ^ 2)]
    exact Finset.sum_congr rfl fun v _ =>
      congrArg (fun n : ℕ => (n : ℝ) * grounded u v ^ 2) (hb v)
  unfold edgeEnergy outgoingQuadratic
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub]
  have heq : (∑ a, 2 * grounded u (G.tail a) * grounded u (G.head a)) =
      2 * ∑ a, grounded u (G.tail a) * grounded u (G.head a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [heq, ← hbalanced]
  have hsq (x : ℝ) : x * x = x^2 := (pow_two x).symm
  simp only [hsq]
  ring

/-- Algebraic closing step of the finite path bound. Testing the equation
against the solution and using a squared dual bound controls the quadratic
form with the exact factor two. -/
theorem outgoingQuadratic_le_two_dual [DecidableEq E] (u : V → ℝ) (w : V → ℝ) (C : ℝ)
    (hb : ∀ v, (G.outgoing Finset.univ v).card = (G.incoming Finset.univ v).card)
    (hsolve : ∑ v, w v * u v = G.outgoingQuadratic u)
    (hdual : (∑ v, w v * u v)^2 ≤ C * G.edgeEnergy u) (hC : 0 ≤ C) :
    G.outgoingQuadratic u ≤ 2 * C := by
  have he := G.edgeEnergy_eq_two_quadratic u hb
  rw [hsolve, he] at hdual
  by_contra! h
  have hpos : 0 < G.outgoingQuadratic u := by linarith
  have hstrict := mul_lt_mul_of_pos_right h hpos
  nlinarith

end LorentzMirror.Retention.ArrowGraph
