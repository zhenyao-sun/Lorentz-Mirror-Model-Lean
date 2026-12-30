import LorentzMirror.Escape.Retention.FinitePathBound
import LorentzMirror.Escape.Retention.BalancedEnergy

namespace LorentzMirror.Retention.ArrowGraph

open scoped BigOperators Classical
open Matrix

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : ArrowGraph V E)

theorem realLaplacian_mulVec (u : V → ℝ) (v : V) :
    (G.realLaplacian *ᵥ u) v = ∑ e : G.ExitArrow v, (u v - grounded u (G.head e.val)) := by
  simp only [Matrix.mulVec, dotProduct, realLaplacian, Matrix.map_apply, exitLaplacian, Finset.sum_apply,
    map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  cases h : G.head e.val with
  | none =>
    simp [exitRow,h,grounded,Int.cast_ite,ite_mul]
  | some x =>
    simp only [exitRow,h,grounded,Int.cast_sub,Int.cast_ite,Int.cast_zero,Int.cast_one,
      Option.some.injEq,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul]
    simp [sub_mul,Finset.sum_sub_distrib,ite_mul]

/-- Testing the real outgoing Laplacian against a potential yields its
edge-form quadratic expression. -/
theorem dot_realLaplacian_mulVec (u : V → ℝ) :
    (∑ v, (G.realLaplacian *ᵥ u) v * u v) = G.outgoingQuadratic u := by
  unfold outgoingQuadratic
  rw [← Fintype.sum_fiberwise G.tail]
  rw [Fintype.sum_option]
  have hz (a : {a : E // G.tail a = none}) :
      grounded u (G.tail a.val) * (grounded u (G.tail a.val) - grounded u (G.head a.val)) = 0 := by
    simp [a.property, grounded]
  simp only [hz,Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [G.realLaplacian_mulVec, Finset.sum_mul]
  exact Finset.sum_congr rfl fun (a : G.ExitArrow v) _ => by
    simp only [a.property,grounded,mul_comm]

/-- The inverse Laplacian quadratic form is bounded by twice any squared
dual-energy bound, with the exact constant from the edge-energy identity. -/
theorem greenQuadratic_le_two_dual (w : V → ℝ) (C : ℝ)
    (hL : G.realLaplacian.det ≠ 0)
    (hbal : ∀ v, (G.outgoing Finset.univ (some v)).card = (G.incoming Finset.univ (some v)).card)
    (hdual : ∀ u, (∑ v, w v * u v)^2 ≤ C * G.edgeEnergy u) (hC : 0 ≤ C) :
    (∑ v, ∑ y, w v * w y * G.realLaplacian⁻¹ v y) ≤ 2*C := by
  let u := G.realLaplacian⁻¹ *ᵥ w
  have hmul : G.realLaplacian *ᵥ u = w := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hL),
      Matrix.one_mulVec]
  have hsolve : (∑ v, w v * u v) = G.outgoingQuadratic u := by
    rw [← hmul, G.dot_realLaplacian_mulVec]
  have heq : (∑ v, ∑ y, w v * w y * G.realLaplacian⁻¹ v y) = ∑ v, w v * u v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [u,Matrix.mulVec,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [heq,hsolve]
  exact G.outgoingQuadratic_le_two_dual u w C (G.balance_boundary hbal) hsolve (hdual u) hC


/-- The finite path inequality with the factor four. A deterministic
dual-energy estimate for the selected probe weights becomes a bound on
the uniform acyclic assignment's sum of squared terminal-path masses. -/
theorem expected_path_mass_sq_le_four_dual
    [Fintype {P : G.DirectedAssignment // P.Acyclic G}]
    {I : Type*} [Fintype I] (site : I ↪ V) (arrive depart : I → E) (w : I → ℝ) (C : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, G.head (arrive i) = some (site i))
    (hd : ∀ i, G.tail (depart i) = some (site i))
    (hAu : ∀ i e, G.head e = some (site i) → e = arrive i)
    (hDu : ∀ i e, G.tail e = some (site i) → e = depart i)
    (hdegree : ∀ i, Fintype.card (G.ExitArrow (site i)) = 1)
    (hn : ∀ v, Nonempty (G.ExitArrow v))
    (hbal : ∀ v, (G.outgoing Finset.univ (some v)).card =
      (G.incoming Finset.univ (some v)).card)
    (hfeas : Nonempty {P : G.DirectedAssignment // P.Acyclic G})
    (hdual : ∀ u, (∑ i, w i * u (site i))^2 ≤ C * G.edgeEnergy u) (hC : 0 ≤ C) :
    (∑ X : {P : G.DirectedAssignment // P.Acyclic G},
      ∑ z, (G.terminalPathMass X.val X.property depart w z)^2) /
        Fintype.card {P : G.DirectedAssignment // P.Acyclic G} ≤ 4*C := by
  let w' : V → ℝ := fun v => ∑ i, if site i = v then w i else 0
  have hw' (u : V → ℝ) : (∑ v, w' v * u v) = ∑ i, w i * u (site i) := by
    simp only [w',Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp
  have h' : (∑ v, ∑ y, w' v * w' y * G.realLaplacian⁻¹ v y) ≤ 2*C :=
    G.greenQuadratic_le_two_dual w' C
      (G.realLaplacian_det_ne_zero_of_feasible hn hbal hfeas) hbal
      (fun u => hw' u ▸ hdual u) hC
  have heq : (∑ v, ∑ y, w' v * w' y * G.realLaplacian⁻¹ v y) =
      ∑ i, ∑ j, w i * w j * G.realLaplacian⁻¹ (site i) (site j) := by
    simp_rw [mul_assoc (w' _) (w' _) _, ← Finset.mul_sum, hw']
    simp only [mul_assoc, Finset.mul_sum]
  rw [heq] at h'
  exact (G.weighted_path_mass_le_green site arrive depart w hw ha hd hAu hDu hdegree hn hbal
    hfeas).trans (by linarith)

end LorentzMirror.Retention.ArrowGraph
