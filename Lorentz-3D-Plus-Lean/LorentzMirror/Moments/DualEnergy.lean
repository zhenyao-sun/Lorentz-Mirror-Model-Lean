import LorentzMirror.Moments.Dirichlet

open scoped BigOperators

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

omit [Fintype I] in
private theorem energy_sub (u v : I → ℝ) :
    G.energy (u - v) = G.energy u + G.energy v - 2 * G.energyPair u v := by
  unfold energy energyPair
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  let D := G.gradientLinear.comp (extendLinear (I := I) (T := T))
  have h := congrFun (D.map_sub u v) e
  change G.gradient (zeroExtend (u - v)) e =
    G.gradient (zeroExtend u) e - G.gradient (zeroExtend v) e at h
  rw [h]
  ring

/-- Completing the square in the grounded energy bounds the dual action of a
potential by the energy of the exact grounded solution. -/
theorem grounded_dual_bound {g y z : I → ℝ} (hz : G.grounded z = g) :
    2 * (∑ x, y x * g x) - G.energy y ≤ ∑ x, z x * g x := by
  have h := G.energy_nonneg (y - z)
  have heq : G.energy z = ∑ x, z x * g x := by
    rw [energy, ← G.grounded_green, hz]
  rw [G.energy_sub, ← G.grounded_green, hz, heq] at h
  linarith

/-- The directed resolvent action is controlled by the symmetric grounded
resolvent. The hypotheses are equations on the actual potentials and degree
balance is the only orientation condition. -/
theorem dirichlet_grounded_comparison (hb : G.Balanced) {u v y z : I → ℝ}
    (hy : G.dirichlet y = v) (hz : G.grounded z = u + v) :
    2 * (∑ x, y x * u x) ≤ ∑ x, z x * (u x + v x) := by
  have h := G.grounded_dual_bound (y := y) hz
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] at h ⊢
  rw [G.energy_eq_two_dirichlet hb, hy] at h
  linarith

/-- In particular the total directed occupation-time resolvent admits the
factor-two symmetric comparison used for the second duration moment. -/
theorem dirichlet_self_comparison (hb : G.Balanced) {v y z : I → ℝ}
    (hy : G.dirichlet y = v) (hz : G.grounded z = v) :
    (∑ x, y x * v x) ≤ 2 * ∑ x, z x * v x := by
  have h : G.grounded (z + z) = v + v := by
    simpa only [G.groundedLinear_apply, hz] using G.groundedLinear.map_add z z
  have hc := G.dirichlet_grounded_comparison hb hy h
  simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib] at hc
  linarith

private theorem negativePart_drop (a b : ℝ) :
    (min a 0 - min b 0) * (min a 0 - min b 0) ≤ (min a 0 - min b 0) * (a - b) := by
  rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
  · simp [min_eq_left ha, min_eq_left hb]
  · simp only [min_eq_left ha, min_eq_right hb.le, sub_zero]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos ha (neg_nonpos.mpr hb.le)]
  · simp only [min_eq_right ha.le, min_eq_left hb, zero_sub]
    nlinarith [mul_nonneg ha.le (neg_nonneg.mpr hb)]
  · simp [min_eq_right ha.le, min_eq_right hb.le]

/-- The inverse grounded operator preserves nonnegativity. Testing with
the negative part works for the exact labelled energy, including loops,
parallel arrows, and the terminal boundary. -/
theorem grounded_solution_nonneg (hg : G.ReachesGround) {f u : I → ℝ}
    (hu : G.grounded u = f) (hf : ∀ x, 0 ≤ f x) : ∀ x, 0 ≤ u x := by
  let v (x : I) := min (u x) 0
  have hzero (x : I ⊕ T) : zeroExtend v x = min (zeroExtend u x) 0 := by
    cases x <;> simp [v]
  have henergy : G.energy v ≤ G.energyPair v u := by
    unfold energy energyPair gradient
    exact Finset.sum_le_sum fun e _ => by
      simp only [hzero]
      exact negativePart_drop _ _
  have hpair : G.energyPair v u ≤ 0 := by
    rw [← G.grounded_green, hu]
    exact Finset.sum_nonpos fun x _ => mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (hf x)
  have hv : v = 0 := G.eq_zero_of_energy_eq_zero hg
    (le_antisymm (henergy.trans hpair) (G.energy_nonneg v))
  intro x
  by_contra! hx
  have he := congrFun hv x
  change min (u x) 0 = 0 at he
  rw [min_eq_left hx.le] at he
  exact hx.ne he

/-- A bounded nonnegative forcing is controlled in the resolvent quadratic
form by the all-ones forcing. -/
theorem grounded_quadratic_le_constant (hg : G.ReachesGround)
    {f u w : I → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ C)
    (hu : G.grounded u = f) (hw : G.grounded w = fun _ => 1) :
    (∑ x, u x * f x) ≤ C ^ 2 * ∑ x, w x := by
  have hw₀ := G.grounded_solution_nonneg hg hw (fun _ => zero_le_one)
  have he : G.grounded (C • w - u) = fun x => C - f x := by
    rw [← G.groundedLinear_apply]
    rw [map_sub, map_smul]
    simp only [G.groundedLinear_apply]
    rw [hu, hw]
    ext x
    simp
  have hcomp := G.grounded_solution_nonneg hg he (fun x => sub_nonneg.mpr (hf x).2)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have hle : u x ≤ C * w x := sub_nonneg.mp (hcomp x)
  calc
    u x * f x ≤ (C * w x) * C :=
      mul_le_mul hle (hf x).2 (hf x).1 (mul_nonneg hC (hw₀ x))
    _ = C ^ 2 * w x := by ring

end LorentzMirror.Moments.DirectedNetwork
