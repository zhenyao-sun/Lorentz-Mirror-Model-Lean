import LorentzMirror.Moments.Dirichlet
import LorentzMirror.Moments.RouteEnergy
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} (G : DirectedNetwork I T E)

def oldVertex : I ⊕ T → (I ⊕ E) ⊕ T
  | .inl x => .inl (.inl x)
  | .inr t => .inr t

def midpointVertex (e : E) : (I ⊕ E) ⊕ T := .inl (.inr e)

/-- Replace every labelled edge by its two ordered halves. The added
vertex is labelled by the original edge, including for loops and edges
directly between terminals. -/
def subdivide : DirectedNetwork (I ⊕ E) T (E ⊕ E) where
  tail
    | .inl e => oldVertex (G.tail e)
    | .inr e => midpointVertex e
  head
    | .inl e => midpointVertex e
    | .inr e => oldVertex (G.head e)

@[simp] theorem zeroExtend_old (u : I → ℝ) (v : E → ℝ) (x : I ⊕ T) :
    zeroExtend (Sum.elim u v) (oldVertex (E := E) x) = zeroExtend u x := by
  cases x <;> rfl

@[simp] theorem zeroExtend_midpoint (u : I → ℝ) (v : E → ℝ) (e : E) :
    zeroExtend (Sum.elim u v) (midpointVertex (I := I) (T := T) e) = v e := rfl

noncomputable section

variable [Fintype E]

/-- Forgetting midpoint values increases energy by at most two, with all
parallel, loop, and direct terminal edges counted separately. -/
theorem energy_le_twice_subdivided (u : I → ℝ) (v : E → ℝ) :
    G.energy u ≤ 2 * G.subdivide.energy (Sum.elim u v) := by
  unfold energy energyPair
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  simp only [gradient, subdivide, zeroExtend_midpoint, zeroExtend_old, ← sq]
  let a := zeroExtend u (G.head e) - v e
  let b := v e - zeroExtend u (G.tail e)
  have h := sq_drop_le_two_grounded a (-b)
  have hu : a - -b = zeroExtend u (G.head e) - zeroExtend u (G.tail e) := by
    dsimp [a, b]
    ring
  rw [show (-b) ^ 2 = b ^ 2 by ring] at h
  simpa [hu, a, b, add_comm] using h

theorem subdivide_dirichlet_midpoint (u : I → ℝ) (v : E → ℝ) (e : E) :
    G.subdivide.dirichlet (Sum.elim u v) (.inr e) = v e - zeroExtend u (G.head e) := by
  classical
  unfold dirichlet outFlux
  rw [Fintype.sum_sum_type]
  have hn (a : E) : oldVertex (G.tail a) ≠ (Sum.inl (Sum.inr e) : (I ⊕ E) ⊕ T) := by
    cases G.tail a <;> simp [oldVertex, midpointVertex]
  simp [subdivide, gradient, neg_sub, hn, midpointVertex, Finset.sum_ite_eq']

theorem subdivide_dirichlet_old (u : I → ℝ) (v : E → ℝ) (x : I) :
    G.subdivide.dirichlet (Sum.elim u v) (.inl x) =
      G.outFlux (fun e => zeroExtend u (G.tail e) - v e) x := by
  classical
  unfold dirichlet outFlux
  rw [Fintype.sum_sum_type]
  simp only [subdivide, midpointVertex, Sum.inl.injEq, reduceCtorEq, ite_false,
    Finset.sum_const_zero, add_zero, gradient, zeroExtend_old, neg_sub]
  apply Finset.sum_congr rfl
  intro e _
  rcases h : G.tail e with x' | t <;> simp [oldVertex]

/-- Eliminating the degree-two midpoint variables in the directed Poisson
equation gives the original Dirichlet equation with the midpoint source
added to the outgoing flux. This is the midpoint-block identity used for
the signed split-count comparison. -/
theorem subdivide_dirichlet_elim (u : I → ℝ) (v w : E → ℝ)
    (hmid : ∀ e, G.subdivide.dirichlet (Sum.elim u v) (.inr e) = w e) :
    ∀ x, G.subdivide.dirichlet (Sum.elim u v) (.inl x) =
      G.dirichlet u x - G.outFlux w x := by
  intro x
  rw [G.subdivide_dirichlet_old, dirichlet]
  classical
  unfold outFlux
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have he := (G.subdivide_dirichlet_midpoint u v e).symm.trans (hmid e)
  by_cases h : G.tail e = .inl x
  · simp only [h, ite_true, zeroExtend_inl, gradient]
    linarith [he]
  · simp [h]

end
end LorentzMirror.Moments.DirectedNetwork
