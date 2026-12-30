import LorentzMirror.Affine.DualTrace
import LorentzMirror.Affine.FiniteTrial
import LorentzMirror.Affine.FaceFlux

open scoped Classical BigOperators

namespace LorentzMirror.Affine

open Moments DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

theorem dualEnergy_le_of_pair_sq (hg : G.ReachesGround) (r : I → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (h : ∀ t, (∑ x, t x * r x)^2 ≤ K * G.energy t) :
    dualEnergy G hg r ≤ K := by
  let t := groundedInverse G hg r
  have hp : (∑ x, t x * r x) = G.energy t := by
    change _ = G.energyPair t t
    rw [← G.grounded_green, grounded_inverse_apply G hg]
  have ht := h t
  rw [hp] at ht
  change G.energy t ≤ K
  by_contra! hh
  have he : 0 < G.energy t := hK.trans_lt hh
  exact (not_lt_of_ge ht) (by nlinarith [mul_pos he (sub_pos.mpr hh)])

end LorentzMirror.Affine

namespace LorentzMirror.Moments.DirectedNetwork

open Affine

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

abbrev HasTerminal (e : E) : Prop :=
  (∃ t, G.tail e = .inr t) ∨ (∃ t, G.head e = .inr t)

noncomputable def boundaryEdges : Finset E := Finset.univ.filter G.HasTerminal

noncomputable def regularEdges : Finset E := Finset.univ.filter (fun e => ¬ G.HasTerminal e)

theorem boundary_regular_sum (f : E → ℝ) :
    (∑ e ∈ G.boundaryEdges, f e) + (∑ e ∈ G.regularEdges, f e) = ∑ e, f e :=
  Finset.sum_filter_add_sum_filter_not _ _ f

/-- On all edges incident to the boundary, the true grounded jump drop
controls the projected endpoint test, with an error paid by the core
deviation and the actual incidence degree. -/
theorem boundary_projected_drop_le (project : (I → ℝ) → (I → ℝ)) (A D : ℝ)
    (hD : 0 ≤ D) (degree : ∀ x, G.outDegree x + G.inDegree x ≤ D)
    (deviation : ∀ t, ∑ x, (t x - project t x)^2 ≤ A * G.energy t) (t : I → ℝ) :
    (∑ e ∈ G.boundaryEdges, (zeroExtend (project t) (G.tail e) -
      zeroExtend (project t) (G.head e))^2) ≤ (2 + 2 * D * A) * G.energy t := by
  let drop (v : I → ℝ) (e : E) := zeroExtend v (G.tail e) - zeroExtend v (G.head e)
  let diff (x : I) := (t x - project t x)^2
  have he (e : E) (he : e ∈ G.boundaryEdges) :
      (drop (project t) e)^2 ≤ 2 * (drop t e)^2 +
        2 * (zeroExtend diff (G.tail e) + zeroExtend diff (G.head e)) := by
    rcases (Finset.mem_filter.mp he).2 with ⟨z,hz⟩ | ⟨z,hz⟩
    · cases hh : G.head e with
      | inr y => norm_num [drop, hz, hh]
      | inl y =>
        simp only [drop, hz, hh, zeroExtend_inr, zeroExtend_inl, zero_sub, neg_sq, zero_add, diff]
        nlinarith [sq_nonneg (project t y - 2 * t y)]
    · cases hh : G.tail e with
      | inr y => norm_num [drop, hz, hh]
      | inl y =>
        simp only [drop, hz, hh, zeroExtend_inr, zeroExtend_inl, sub_zero, add_zero, diff]
        nlinarith [sq_nonneg (project t y - 2 * t y)]
  have hsum : (∑ e, (zeroExtend diff (G.tail e) + zeroExtend diff (G.head e))) ≤ D * (A * G.energy t) := by
    rw [Finset.sum_add_distrib]
    have ht := G.sum_mul_outFlux diff (fun _ => 1)
    have hh := G.sum_mul_inFlux diff (fun _ => 1)
    simp only [mul_one] at ht hh
    rw [← ht, ← hh, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ x, diff x * D := Finset.sum_le_sum fun x _ => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (degree x) (sq_nonneg _)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (deviation t) hD
        rw [← Finset.sum_mul]
        calc
          (∑ x, diff x) * D = D * ∑ x, diff x := mul_comm _ _
          _ ≤ D * (A * G.energy t) := hh
  have hs : ∑ e, (drop t e)^2 = G.energy t := by
    unfold energy energyPair
    exact Finset.sum_congr rfl (fun _ _ => by dsimp [drop, gradient]; ring)
  calc
    _ ≤ ∑ e ∈ G.boundaryEdges, (2 * (drop t e)^2 +
        2 * (zeroExtend diff (G.tail e) + zeroExtend diff (G.head e))) :=
      Finset.sum_le_sum he
    _ ≤ ∑ e, (2 * (drop t e)^2 +
        2 * (zeroExtend diff (G.tail e) + zeroExtend diff (G.head e))) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro e _ _
      have hp (v : I ⊕ T) : 0 ≤ zeroExtend diff v := by
        cases v <;> simp only [diff,zeroExtend_inl,zeroExtend_inr,sq_nonneg,le_refl]
      exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (by norm_num) (add_nonneg (hp _) (hp _)))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs]
      nlinarith only [hsum]

noncomputable def residualCharge (a : E → ℝ) (u : I → ℝ) : I → ℝ :=
  fun x => G.outFlux a x - G.dirichlet u x

noncomputable def fluxWeight (a : E → ℝ) (u : I → ℝ) (e : E) : ℝ :=
  a e / 2 + zeroExtend u (G.head e)

/-- Bound all four pieces of the finite residual. The boundary estimate
uses the squared weights of the actual terminal jumps. The interior
flux bound can be supplied by the centered physical cell-face sum. -/
theorem projected_residual_dual_le (hg : G.ReachesGround) (hb : G.Balanced)
    (a : E → ℝ) (u : I → ℝ) (project : (I → ℝ) → (I → ℝ))
    (A D S F : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hS : 0 ≤ S) (hF : 0 ≤ F)
    (degree : ∀ x, G.outDegree x + G.inDegree x ≤ D)
    (deviation : ∀ t, ∑ x, (t x - project t x)^2 ≤ A * G.energy t)
    (signed : ∀ t, ((∑ e, a e * (zeroExtend (project t) (G.tail e) +
      zeroExtend (project t) (G.head e))) / 2)^2 ≤ S * G.energy t)
    (flux : ∀ t, (∑ e ∈ G.regularEdges, G.fluxWeight a u e *
      (zeroExtend (project t) (G.tail e) - zeroExtend (project t) (G.head e)))^2 ≤ F * G.energy t) :
    dualEnergy G hg (G.residualCharge a u) ≤
      4 * (A * (∑ x, (G.residualCharge a u x)^2) + S +
        (2 + 2 * D * A) * (∑ e ∈ G.boundaryEdges, (G.fluxWeight a u e)^2) + F) := by
  let r := G.residualCharge a u
  apply dualEnergy_le_of_pair_sq G hg _ _ (by positivity)
  intro t
  let v := project t
  let drop (e : E) := zeroExtend v (G.tail e) - zeroExtend v (G.head e)
  let w := G.fluxWeight a u
  let bulk := ∑ x, (t x - v x) * r x
  let sign := (∑ e, a e * (zeroExtend v (G.tail e) + zeroExtend v (G.head e))) / 2
  let bdy := ∑ e ∈ G.boundaryEdges, w e * drop e
  let faces := ∑ e ∈ G.regularEdges, w e * drop e
  have hsplit : (∑ x, t x * r x) = bulk + sign + bdy + faces := by
    have hh : (∑ x, t x * r x) = bulk + ∑ x, v x * r x := by
      change (∑ x, t x * r x) = (∑ x, (t x-v x) * r x) + ∑ x, v x * r x
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hh]
    have hp : (∑ x, v x * r x) = sign + (∑ e, w e * drop e) := by
      simpa only [r,residualCharge,sign,w,fluxWeight,drop,Finset.sum_div] using pair_residual_balanced G hb a u v
    rw [hp, ← G.boundary_regular_sum (fun e => w e * drop e)]
    change bulk + (sign + (bdy + faces)) = _
    ring
  have hbulk : bulk^2 ≤ (A * ∑ x, (r x)^2) * G.energy t := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => t x - v x) r
    exact hh.trans ((mul_le_mul_of_nonneg_right (deviation t)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans_eq (by ring))
  have hbdy : bdy^2 ≤ ((2 + 2 * D * A) * ∑ e ∈ G.boundaryEdges, (w e)^2) * G.energy t := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq G.boundaryEdges w drop
    exact hh.trans ((mul_le_mul_of_nonneg_left (G.boundary_projected_drop_le project A D hD degree deviation t)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans_eq (by ring))
  have hs : sign^2 ≤ S * G.energy t := signed t
  have hf : faces^2 ≤ F * G.energy t := flux t
  rw [hsplit]
  nlinarith only [hbulk,hbdy,hs,hf,sq_nonneg (bulk-sign),sq_nonneg (bulk-bdy),
    sq_nonneg (bulk-faces),sq_nonneg (sign-bdy),sq_nonneg (sign-faces),sq_nonneg (bdy-faces)]

end LorentzMirror.Moments.DirectedNetwork
