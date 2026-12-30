import LorentzMirror.Moments.DirichletBoundary

open scoped BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments
open LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

/-- On a balanced finite network, reversing every arrow transposes the
grounded outgoing operator. This uses the same labels for parallel arrows. -/
theorem dirichlet_adjoint (hb : G.Balanced) (u v : I → ℝ) :
    ∑ x, u x * G.dirichlet v x = ∑ x, v x * G.reverseDirichlet u x := by
  simp only [dirichlet, reverseDirichlet, G.sum_mul_outFlux, G.sum_mul_inFlux, gradient, neg_sub,
    mul_sub, Finset.sum_sub_distrib]
  have hd :
      ∑ e, zeroExtend u (G.tail e) * zeroExtend v (G.tail e) =
        ∑ e, zeroExtend v (G.head e) * zeroExtend u (G.head e) := by
    have hprod (x : I ⊕ T) : zeroExtend (fun y => u y * v y) x = zeroExtend u x * zeroExtend v x := by
      cases x <;> simp
    calc
      _ = ∑ x, (u * v) x * G.outDegree x := by
        simp [outDegree, G.sum_mul_outFlux, hprod]
      _ = ∑ x, (u * v) x * G.inDegree x := by
        exact Finset.sum_congr rfl fun x _ => by rw [hb x]
      _ = _ := by
        simp [inDegree, G.sum_mul_inFlux, hprod, mul_comm]
  rw [hd]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Transposed Green functions agree at reversed indices. The hypotheses
define the two columns by their respective unit point source equations. -/
theorem green_entries_reverse [DecidableEq I] (hb : G.Balanced)
    (u v : I → ℝ) (x z : I)
    (hu : G.dirichlet u = fun i => if i = x then 1 else 0)
    (hv : G.reverseDirichlet v = fun i => if i = z then 1 else 0) : u z = v x := by
  have h := dirichlet_adjoint G hb v u
  rw [hu, hv] at h
  simpa [mul_ite] using h.symm

/-- With a sink boundary payoff, its harmonic value at the point source is
the pairing of the forcing against the reversed unit-source Green column. -/
theorem harmonic_value_eq_reverse_forcing [DecidableEq I] (hb : G.Balanced)
    (hreach : G.ReachesSink) (u v : I → ℝ) (x : I) (f : T → ℝ)
    (hu : G.Harmonic (potential u f))
    (hv : G.reverseDirichlet v = fun i => if i = x then 1 else 0) :
    u x = ∑ i, v i * G.forcing f i := by
  have h := dirichlet_adjoint G hb v u
  rw [(G.harmonic_iff_dirichlet hreach u f).mp hu, hv] at h
  simpa [mul_ite] using h.symm

end LorentzMirror.Homogenization
