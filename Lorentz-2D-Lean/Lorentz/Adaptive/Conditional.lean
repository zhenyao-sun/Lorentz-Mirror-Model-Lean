module

public import Lorentz.Adaptive.Pushforward
import Mathlib.Tactic.Ring

@[expose] public section

namespace Lorentz.Adaptive.FiniteLaw

open scoped BigOperators
open Classical

variable {Ω B D : Type*} [Fintype Ω] [Fintype B] [Fintype D]

/-- The law of `f` conditional on `g = d`. On a zero-mass fiber it takes the
unconditional law of `f`; such fibers have zero weight in the chain rule. -/
noncomputable def conditional (p : FiniteLaw Ω) (g : Ω → D) (f : Ω → B) (d : D) :
    FiniteLaw B := by
  let u := (p.map g).mass d
  let joint := p.map fun x => (g x, f x)
  by_cases hu : 0 < u
  · refine ⟨fun b => joint.mass (d, b) / u, fun b => div_nonneg (joint.nonneg _) hu.le, ?_⟩
    have hs : ∑ b, joint.mass (d, b) = u := by
      dsimp [joint, u]
      simp only [map_mass, Prod.mk.injEq]
      let E := Finset.univ.filter fun x => g x = d
      have hf (b : B) : E.filter (fun x => f x = b) =
          Finset.univ.filter (fun x => g x = d ∧ f x = b) := by
        ext x
        simp [E]
      simp_rw [← hf]
      exact Finset.sum_fiberwise E f p.mass
    simp only [div_eq_mul_inv, ← Finset.sum_mul, hs, mul_inv_cancel₀ hu.ne']
  · exact p.map f

theorem conditional_mass_of_pos (p : FiniteLaw Ω) (g : Ω → D) (f : Ω → B)
    (d : D) (b : B) (hd : 0 < (p.map g).mass d) :
    (p.conditional g f d).mass b =
      (p.map (fun x => (g x, f x))).mass (d, b) / (p.map g).mass d := by
  simp [conditional, hd]

theorem joint_mass_le (p : FiniteLaw Ω) (g : Ω → D) (f : Ω → B) (d : D) (b : B) :
    (p.map (fun x => (g x, f x))).mass (d, b) ≤ (p.map g).mass d := by
  simp only [map_mass, Prod.mk.injEq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)
    (fun x _ _ => p.nonneg x)

theorem joint_mass_eq (p : FiniteLaw Ω) (g : Ω → D) (f : Ω → B) (d : D) (b : B) :
    (p.map (fun x => (g x, f x))).mass (d, b) =
      (p.map g).mass d * (p.conditional g f d).mass b := by
  rcases ((p.map g).nonneg d).eq_or_lt with h | h
  · have hzero := ((p.joint_mass_le g f d b).trans_eq h.symm).antisymm
      ((p.map _).nonneg _)
    simp [← h, hzero]
  · rw [conditional_mass_of_pos _ _ _ _ _ h]
    field_simp

theorem conditional_dominated {p q : FiniteLaw Ω} (hpq : p.Dominated q) (g : Ω → D) (f : Ω → B)
    (d : D) (hd : 0 < (p.map g).mass d) :
    (p.conditional g f d).Dominated (q.conditional g f d) := by
  intro b hb
  have hdq := map_dominated hpq g hd
  have hpos : 0 < (p.map (fun x => (g x, f x))).mass (d, b) := by
    rw [joint_mass_eq]
    exact mul_pos hd hb
  by_contra! hbad
  have hzero := hbad.antisymm ((q.conditional g f d).nonneg b)
  have h := map_dominated hpq (fun x => (g x, f x)) hpos
  rw [joint_mass_eq, hzero, mul_zero] at h
  exact lt_irrefl _ h

/-- Grouping the atom sums by a first observation gives the conditional KL chain rule. -/
theorem entropy_chainRule {p q : FiniteLaw Ω} (hpq : p.Dominated q) (g : Ω → D) (f : Ω → B) :
    (p.map (fun x => (g x, f x))).entropy (q.map (fun x => (g x, f x))) =
      (p.map g).entropy (q.map g) +
      ∑ d, (p.map g).mass d * (p.conditional g f d).entropy (q.conditional g f d) := by
  have hterm (d : D) (b : B) :
      (p.map (fun x => (g x, f x))).mass (d, b) *
        (Real.log ((p.map (fun x => (g x, f x))).mass (d, b)) -
          Real.log ((q.map (fun x => (g x, f x))).mass (d, b))) =
      (p.map g).mass d * ((p.conditional g f d).mass b *
        ((Real.log ((p.map g).mass d) - Real.log ((q.map g).mass d)) +
          (Real.log ((p.conditional g f d).mass b) -
            Real.log ((q.conditional g f d).mass b)))) := by
    rw [p.joint_mass_eq, q.joint_mass_eq]
    rcases ((p.map g).nonneg d).eq_or_lt with h | h
    · simp [← h]
    rcases ((p.conditional g f d).nonneg b).eq_or_lt with hb | hb
    · simp [← hb]
    have hq := map_dominated hpq g h
    have hqb := conditional_dominated hpq g f d h hb
    rw [Real.log_mul h.ne' hb.ne', Real.log_mul hq.ne' hqb.ne']
    ring
  simp only [entropy, mean, Fintype.sum_prod_type, ← Finset.sum_add_distrib, hterm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_mass, one_mul]

/-- Integrate a conditional expectation using the original law, with weights
that depend on the conditioning value. -/
theorem mean_conditional_mean (p : FiniteLaw Ω) (g : Ω → D) (f : Ω → B)
    (w : D → ℝ) (k : D → B → ℝ) :
    p.mean (fun x => w (g x) * (p.conditional g f (g x)).mean (k (g x))) =
      p.mean (fun x => w (g x) * k (g x) (f x)) := by
  have h₁ := p.map_mean g (fun d => w d * (p.conditional g f d).mean (k d))
  have h₂ := p.map_mean (fun x => (g x, f x)) (fun d => w d.1 * k d.1 d.2)
  simp only [Function.comp_def] at h₁ h₂
  rw [← h₁, ← h₂]
  simp only [mean, Fintype.sum_prod_type, joint_mass_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- An averaged conditional relative entropy is the expected log of the realized
conditional likelihood ratio. -/
theorem mean_conditional_entropy (p : FiniteLaw Ω) (g : Ω → D) (f : Ω → B)
    (w : D → ℝ) (r : D → FiniteLaw B) :
    p.mean (fun x => w (g x) * (p.conditional g f (g x)).entropy (r (g x))) =
      p.mean (fun x => w (g x) * (Real.log ((p.conditional g f (g x)).mass (f x)) -
        Real.log ((r (g x)).mass (f x)))) :=
  p.mean_conditional_mean g f w fun d b =>
    Real.log ((p.conditional g f d).mass b) - Real.log ((r d).mass b)

theorem map_mass_pos_of_mass_pos (p : FiniteLaw Ω) (g : Ω → D) {x : Ω}
    (hx : 0 < p.mass x) : 0 < (p.map g).mass (g x) := by
  rw [map_mass]
  exact hx.trans_le (Finset.single_le_sum (fun y _ => p.nonneg y) (by simp))

theorem conditional_mass_pos_of_mass_pos (p : FiniteLaw Ω) (g : Ω → D) (f : Ω → B) {x : Ω}
    (hx : 0 < p.mass x) : 0 < (p.conditional g f (g x)).mass (f x) :=
  lt_of_le_of_ne ((p.conditional g f (g x)).nonneg (f x)) fun hzero => by
    have h := p.map_mass_pos_of_mass_pos (fun y => (g y, f y)) hx
    rw [joint_mass_eq, ← hzero, mul_zero] at h
    exact lt_irrefl _ h

theorem conditional_dominated_of_refines (p : FiniteLaw Ω) (g : Ω → D)
    {E : Type*} [Fintype E] (h : Ω → E) (k : E → D) (hg : ∀ x, g x = k (h x))
    (f : Ω → B) (e : E) (he : 0 < (p.map h).mass e) :
    (p.conditional h f e).Dominated (p.conditional g f (k e)) := by
  intro b hb
  have hJ : 0 < (p.map (fun x => (h x, f x))).mass (e, b) := by
    rw [joint_mass_eq]
    exact mul_pos he hb
  have hex : ∃ x ∈ Finset.univ.filter (fun x => (h x, f x) = (e, b)), 0 < p.mass x := by
    by_contra! h
    rw [map_mass] at hJ
    exact hJ.not_ge (Finset.sum_nonpos h)
  obtain ⟨x, hx, hpos⟩ := hex
  have hs := Prod.mk.inj (Finset.mem_filter.mp hx).2
  simpa only [hg x, hs.1, hs.2] using p.conditional_mass_pos_of_mass_pos g f hpos

end Lorentz.Adaptive.FiniteLaw
