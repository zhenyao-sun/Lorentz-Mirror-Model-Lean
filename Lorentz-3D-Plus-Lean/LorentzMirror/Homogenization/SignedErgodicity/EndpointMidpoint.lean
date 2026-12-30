import LorentzMirror.Affine.RetainedPairCharge

namespace LorentzMirror.Moments.DirectedNetwork

open scoped Classical BigOperators

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

/-- Grounded subdivision distributes the two incidence weights across
the two half-edges. Only their squared weights enter the error for
moving from a midpoint to the specified endpoint. -/
theorem midpoint_square_of_endpoint_test (wt wh : E → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hOld : ∀ u : I → ℝ,
      (∑ e, (wt e * zeroExtend u (G.tail e) + wh e * zeroExtend u (G.head e)))^2 ≤ C * G.energy u)
    (a : I ⊕ E → ℝ) :
    (∑ e, (wt e+wh e)*a (.inr e))^2 ≤
      (2*(∑ e, ((wt e)^2+(wh e)^2))+4*C)*G.subdivide.energy a := by
  classical
  let u (x : I) := a (.inl x)
  let v (e : E) := a (.inr e)
  let error (j : E ⊕ E) := match j with
    | .inl e => v e - zeroExtend u (G.tail e)
    | .inr e => v e - zeroExtend u (G.head e)
  let weights := Sum.elim wt wh
  have ha : Sum.elim u v = a := by funext x; cases x <;> rfl
  have he : ∑ j, (error j)^2 = G.subdivide.energy a := by
    rw [← ha]
    unfold energy energyPair
    rw [Fintype.sum_sum_type]
    rw [Fintype.sum_sum_type]
    simp only [error,gradient,subdivide,zeroExtend_midpoint,zeroExtend_old]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  have hw : (∑ j, (weights j)^2) = ∑ e, ((wt e)^2+(wh e)^2) := by
    simp only [weights,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib]
  have hnew := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ weights error)
  rw [hw,he] at hnew
  have henergy : G.energy u ≤ 2*G.subdivide.energy a := by
    rw [← ha]
    exact G.energy_le_twice_subdivided u v
  have hold := (hOld u).trans (mul_le_mul_of_nonneg_left henergy hC)
  have hid : (∑ e, (wt e+wh e)*a (.inr e)) =
      (∑ j, weights j * error j) +
      ∑ e, (wt e * zeroExtend u (G.tail e) + wh e * zeroExtend u (G.head e)) := by
    simp only [weights,error,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => by dsimp [v]; ring)
  rw [hid]
  have h := sq_drop_le_two_grounded (∑ j, weights j * error j)
    (-(∑ e, (wt e * zeroExtend u (G.tail e) + wh e * zeroExtend u (G.head e))))
  rw [sub_neg_eq_add,neg_sq] at h
  exact h.trans (by nlinarith only [hnew,hold])

/-- The load induced on genuine vertices by choosing both incidences
with a site mask. Terminal endpoints carry no mask. -/
noncomputable def maskedIncidence (keep : I → Prop) (x : I) : ℝ :=
  if keep x then G.outDegree x+G.inDegree x else 0

noncomputable def endpointMask (keep : I → Prop) (x : I ⊕ T) : ℝ :=
  zeroExtend (fun y => if keep y then 1 else 0) x

theorem endpointMask_old_test (keep : I → Prop) (u : I → ℝ) :
    (∑ e : E, (endpointMask keep (G.tail e)*zeroExtend u (G.tail e) +
          endpointMask keep (G.head e)*zeroExtend u (G.head e))) =
        ∑ x, G.maskedIncidence keep x * u x := by
  classical
  have ht (a : I ⊕ T) : endpointMask keep a * zeroExtend u a =
      ∑ x : I, if a = .inl x ∧ keep x then u x else 0 := by
    cases a with
    | inr t => simp [endpointMask]
    | inl i =>
      rw [Finset.sum_eq_single i]
      · by_cases hi : keep i <;> simp [endpointMask,hi]
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
  calc
    _ = ∑ e : E, ∑ x : I, ((if G.tail e = .inl x ∧ keep x then u x else 0) +
      (if G.head e = .inl x ∧ keep x then u x else 0)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_add_distrib]
      rw [ht (G.tail e),ht (G.head e)]
    _ = ∑ x : I, ∑ e : E, ((if G.tail e = .inl x ∧ keep x then u x else 0) +
      (if G.head e = .inl x ∧ keep x then u x else 0)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hk : keep x
      · simp only [maskedIncidence,hk,ite_true,and_true,outDegree,inDegree,outFlux,inFlux,
          add_mul,Finset.sum_add_distrib,Finset.sum_mul]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro e _ <;> split <;> simp_all
      · simp [maskedIncidence,hk]

theorem endpointMask_sq (keep : I → Prop) (x : I ⊕ T) :
    (endpointMask keep x)^2 = endpointMask keep x := by
  cases x with
  | inr t => simp [endpointMask]
  | inl i => by_cases h : keep i <;> simp [endpointMask,h]

theorem endpointMask_square_sum (keep : I → Prop) :
    (∑ e : E, ((endpointMask keep (G.tail e))^2+(endpointMask keep (G.head e))^2)) =
      ∑ x, G.maskedIncidence keep x := by
  have h := G.endpointMask_old_test keep (fun _ => 1)
  convert h using 1
  · apply Finset.sum_congr rfl
    intro e _
    congr 1 <;> cases h : G.tail e <;> cases h' : G.head e <;>
      simp [endpointMask,h,h']
  · simp

end LorentzMirror.Moments.DirectedNetwork
