import LorentzMirror.Moments.DirichletBoundary

open scoped BigOperators

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

def deleteArrow (e : E) : DirectedNetwork I T {a : E // a ≠ e} where
  tail a := G.tail a.val
  head a := G.head a.val

instance deleteArrowFintype (e : E) : Fintype {a : E // a ≠ e} := Fintype.ofFinite _

def residual (f : I ⊕ T → ℝ) (x : I) : ℝ :=
  G.outFlux (fun e => f (G.tail e) - f (G.head e)) x

open Classical in
/-- Removing a single outgoing summand changes only its tail's residual and
does not modify its terminal payoff. This is the rank-one residual in a
one-arrow reveal. -/
theorem residual_delete (e : E) (f : I ⊕ T → ℝ) (x : I) :
    G.residual f x =
      (G.deleteArrow e).residual f x +
        if G.tail e = .inl x then f (G.tail e) - f (G.head e) else 0 := by
  classical
  let w (a : E) : ℝ := if G.tail a = .inl x then f (G.tail a) - f (G.head a) else 0
  have he : (G.deleteArrow e).residual f x = ∑ a : {a : E // a ≠ e}, w a.val := by
    rfl
  rw [he]
  change (∑ a, w a) = _ + w e
  have hw := Fintype.sum_eq_add_sum_subtype_ne w e
  have hf : (Subtype.fintype (fun a : E => a ≠ e) : Fintype {a : E // a ≠ e}) =
      deleteArrowFintype e := Subsingleton.elim _ _
  rw [hf] at hw
  simpa only [add_comm] using hw

open Classical in
/-- If the old and exposed harmonic functions agree at terminals, the
Dirichlet operator of their difference equals the single removed residual.
The conditional probabilistic interpretation requires an independent proof
of uniformity of the residual assignment law. -/
theorem exit_reveal_residual (e : E) (u u' : I → ℝ) (g : T → ℝ)
    (h : ∀ x, G.residual (potential u g) x = 0)
    (h' : ∀ x, (G.deleteArrow e).residual (potential u' g) x = 0)
    (x : I) :
    G.dirichlet (u' - u) x =
      if G.tail e = .inl x then potential u' g (G.tail e) - potential u' g (G.head e) else 0 := by
  classical
  have hsub : zeroExtend (u' - u) = potential u' g - potential u g := by
    ext z
    cases z <;> simp [potential]
  have hd := G.residual_delete e (potential u' g) x
  rw [h' x, zero_add] at hd
  rw [← hd, ← sub_zero (G.residual (potential u' g) x), ← h x]
  unfold dirichlet residual
  simp only [hsub, gradient, Pi.sub_apply, neg_sub, outFlux, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : G.tail a = .inl x
  · simp only [ha, ite_true]
    ring
  · simp [ha]

end
end LorentzMirror.Moments.DirectedNetwork
