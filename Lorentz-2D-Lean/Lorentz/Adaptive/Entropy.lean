module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Real-valued relative entropy of finite laws on their common support. -/

@[expose] public section

namespace Lorentz.Adaptive

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

/-- A probability law on a finite sample space, represented by its atom weights. -/
structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  sum_mass : ∑ x, mass x = 1

namespace FiniteLaw

/-- Absolute continuity on a finite space. -/
def Dominated (p q : FiniteLaw Ω) : Prop :=
  ∀ ⦃x⦄, 0 < p.mass x → 0 < q.mass x

def mean (p : FiniteLaw Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, p.mass x * f x

/-- Relative entropy, used with the hypothesis `p.Dominated q`. Zero masses under `p`
contribute zero, by multiplication. -/
noncomputable def entropy (p q : FiniteLaw Ω) : ℝ :=
  p.mean fun x => Real.log (p.mass x) - Real.log (q.mass x)

theorem entropy_nonneg {p q : FiniteLaw Ω} (hpq : p.Dominated q) : 0 ≤ p.entropy q := by
  unfold entropy mean
  calc
    0 = ∑ x, (p.mass x - q.mass x) := by rw [Finset.sum_sub_distrib, p.sum_mass, q.sum_mass, sub_self]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      rcases (p.nonneg x).eq_or_lt with h | hx
      · simpa [← h] using q.nonneg x
      · have hq := hpq hx
        have hlog := Real.log_le_sub_one_of_pos (div_pos hq hx)
        rw [Real.log_div hq.ne' hx.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_right hlog hx.le
        simp only [sub_mul, div_mul_cancel₀ _ hx.ne', one_mul] at hmul
        linarith

theorem nonempty (p : FiniteLaw Ω) : Nonempty Ω := by
  obtain h | h := isEmpty_or_nonempty Ω
  · simpa using p.sum_mass
  · exact h

theorem exists_mass_pos (p : FiniteLaw Ω) : ∃ x, 0 < p.mass x := by
  by_contra! h
  have hzero : ∀ x, p.mass x = 0 := fun x => (h x).antisymm (p.nonneg x)
  simpa [hzero] using p.sum_mass

theorem mean_mono (p : FiniteLaw Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    p.mean f ≤ p.mean g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

theorem mean_affine (p : FiniteLaw Ω) (a b : ℝ) (f : Ω → ℝ) :
    p.mean (fun x => a * f x + b) = a * p.mean f + b := by
  simp only [mean, mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_mul, p.sum_mass,
    one_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem exp_mean_pos (q : FiniteLaw Ω) (f : Ω → ℝ) :
    0 < q.mean (fun x => Real.exp (f x)) := by
  obtain ⟨x, hx⟩ := q.exists_mass_pos
  exact (mul_pos hx (Real.exp_pos _)).trans_le
    (Finset.single_le_sum (fun y _ => mul_nonneg (q.nonneg y) (Real.exp_pos _).le)
      (Finset.mem_univ x))

/-- Exponential tilt of the reference law. -/
noncomputable def tilt (q : FiniteLaw Ω) (f : Ω → ℝ) : FiniteLaw Ω where
  mass x := q.mass x * Real.exp (f x) / q.mean (fun y => Real.exp (f y))
  nonneg x := div_nonneg (mul_nonneg (q.nonneg x) (Real.exp_pos _).le)
    (q.exp_mean_pos f).le
  sum_mass := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (q.exp_mean_pos f).ne'

theorem dominated_tilt (q : FiniteLaw Ω) (f : Ω → ℝ) : (q.tilt f).Dominated q := by
  intro x hx
  by_contra! h
  have hzero := h.antisymm (q.nonneg x)
  simp [tilt, hzero] at hx

theorem dominated_of_tilt {p q : FiniteLaw Ω} (hpq : p.Dominated q) (f : Ω → ℝ) :
    p.Dominated (q.tilt f) :=
  fun {_} hx => div_pos (mul_pos (hpq hx) (Real.exp_pos _)) (q.exp_mean_pos f)

theorem entropy_tilt {p q : FiniteLaw Ω} (hpq : p.Dominated q) (f : Ω → ℝ) :
    p.entropy (q.tilt f) = p.entropy q - p.mean f +
      Real.log (q.mean (fun x => Real.exp (f x))) := by
  unfold entropy mean
  rw [← Finset.sum_sub_distrib]
  set logZ := Real.log (∑ x, q.mass x * Real.exp (f x)) with hlogZ
  have hZ : (∑ x, q.mass x * Real.exp (f x)) ≠ 0 := (q.exp_mean_pos f).ne'
  have hconst : (∑ x, p.mass x * logZ) = logZ := by
    rw [← Finset.sum_mul, p.sum_mass, one_mul]
  rw [← hconst, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases (p.nonneg x).eq_or_lt with h | hx
  · simp [← h]
  have hq := hpq hx
  simp only [tilt, mean, Real.log_div (mul_ne_zero hq.ne' (Real.exp_ne_zero _)) hZ,
    Real.log_mul hq.ne' (Real.exp_ne_zero _), Real.log_exp, ← hlogZ]
  ring

/-- Entropy controls the mean against a logarithmic exponential moment. -/
theorem mean_le_entropy_add_log_moment {p q : FiniteLaw Ω} (hpq : p.Dominated q)
    (f : Ω → ℝ) :
    p.mean f ≤ p.entropy q + Real.log (q.mean (fun x => Real.exp (f x))) := by
  have h := entropy_nonneg (dominated_of_tilt hpq f)
  rw [entropy_tilt hpq] at h
  linarith

/-- Exponential tilting realizes equality in the finite entropy variational bound. -/
theorem log_moment_eq_mean_sub_entropy (q : FiniteLaw Ω) (f : Ω → ℝ) :
    Real.log (q.mean (fun x => Real.exp (f x))) = (q.tilt f).mean f - (q.tilt f).entropy q := by
  have hself : (q.tilt f).entropy (q.tilt f) = 0 := by simp [entropy, mean]
  rw [entropy_tilt (q.dominated_tilt f)] at hself
  linarith

/-- The entropy variational bound for a random variable valued in the unit interval. -/
theorem scaled_mean_le_entropy_add {p q : FiniteLaw Ω} (hpq : p.Dominated q)
    (f : Ω → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1) (β : ℝ) :
    β * p.mean f ≤ p.entropy q + (Real.exp β - 1) * q.mean f := by
  have h := mean_le_entropy_add_log_moment hpq (fun x => β * f x)
  have hscale : p.mean (fun x => β * f x) = β * p.mean f := by
    simpa using p.mean_affine β 0 f
  rw [hscale] at h
  have hchord (x : Ω) : Real.exp (β * f x) ≤ (Real.exp β - 1) * f x + 1 := by
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ β)
      (show 0 ≤ 1 - f x by linarith [hf₁ x]) (hf₀ x)
      (show 1 - f x + f x = 1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    calc
      _ ≤ 1 - f x + f x * Real.exp β := by simpa only [mul_comm β] using hconv
      _ = (Real.exp β - 1) * f x + 1 := by ring
  have hm := q.mean_mono hchord
  rw [q.mean_affine] at hm
  have hlog := Real.log_le_sub_one_of_pos (q.exp_mean_pos (fun x => β * f x))
  linarith

end FiniteLaw

end Lorentz.Adaptive
