module

public import Lorentz.Adaptive.Pushforward

@[expose] public section

/-! Concentration consequences of an entropy bound for a family of stopped observations. -/

namespace Lorentz.Adaptive

open scoped BigOperators
open Classical

variable {ι σ : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [Fintype σ]
variable {p q : FiniteLaw (∀ i, A i)} {S : σ → StoppedSet A}
variable {X : σ → (∀ i, A i) → ℝ}

theorem scaled_sum_mean_le_of_observedEntropy_le (c : ℝ)
    (hpq : p.Dominated q) (hf : ∀ s, (S s).Determines (X s))
    (hf₀ : ∀ s x, 0 ≤ X s x) (hf₁ : ∀ s x, X s x ≤ 1)
    (hentropy : ∑ s, (S s).observedEntropy p q ≤ c * p.entropy q) (β : ℝ) :
    β * p.mean (fun x => ∑ s, X s x) ≤
      c * p.entropy q + (Real.exp β - 1) * q.mean (fun x => ∑ s, X s x) := by
  rw [FiniteLaw.mean_sum, Finset.mul_sum]
  calc
    _ ≤ ∑ s, ((S s).observedEntropy p q + (Real.exp β - 1) * q.mean (X s)) :=
      Finset.sum_le_sum fun s _ =>
        (S s).scaled_mean_le_observedEntropy_add hpq (X s) (hf s) (hf₀ s) (hf₁ s) β
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← FiniteLaw.mean_sum]
      gcongr

/-- The finite Poisson rate bound follows by optimizing the one-parameter variational
inequality. The endpoint convention applies when either mean is zero. -/
theorem poissonRate_le_of_forall_scaled_le {z M C : ℝ} (hz : 0 ≤ z) (hM : 0 ≤ M)
    (h : ∀ β : ℝ, β * z ≤ C + (Real.exp β - 1) * M) :
    z * Real.log (z / M) - z + M ≤ C := by
  rcases hM.eq_or_lt with hM | hM
  · have hC : 0 ≤ C := by simpa using h 0
    have hz' : z = 0 := by
      by_contra hz'
      have hzpos := lt_of_le_of_ne hz (Ne.symm hz')
      have ht := h ((C + 1) / z)
      rw [div_mul_cancel₀ _ hzpos.ne', ← hM, mul_zero, add_zero] at ht
      linarith
    simpa [hz', ← hM] using hC
  rcases hz.eq_or_lt with hz | hz
  · rw [← hz]
    simp only [zero_mul, sub_zero, zero_add]
    apply le_of_forall_pos_le_add
    intro ε hε
    have hlim := h (Real.log (ε / M))
    rw [Real.exp_log (div_pos hε hM), ← hz, mul_zero, sub_mul, one_mul,
      div_mul_cancel₀ _ hM.ne'] at hlim
    linarith
  · have hopt := h (Real.log (z / M))
    rw [Real.exp_log (div_pos hz hM), sub_mul, one_mul, div_mul_cancel₀ _ hM.ne'] at hopt
    linarith

/-- Summing the observed entropy estimates and tilting the full product law gives a
logarithmic moment bound for every real exponent. -/
theorem log_moment_sum_le_of_observedEntropy_le {c : ℝ} (hc : 0 < c)
    (hf : ∀ s, (S s).Determines (X s))
    (hf₀ : ∀ s x, 0 ≤ X s x) (hf₁ : ∀ s x, X s x ≤ 1)
    (hentropy : ∀ p : FiniteLaw (∀ i, A i), p.Dominated q →
      ∑ s, (S s).observedEntropy p q ≤ c * p.entropy q) (t : ℝ) :
    Real.log (q.mean (fun x => Real.exp (t * ∑ s, X s x))) ≤
      (Real.exp (c * t) - 1) * q.mean (fun x => ∑ s, X s x) / c := by
  let total (x : ∀ i, A i) := ∑ s, X s x
  let f (x : ∀ i, A i) := t * total x
  let ν := q.tilt f
  have hν : ν.Dominated q := q.dominated_tilt f
  have hsum := scaled_sum_mean_le_of_observedEntropy_le c hν hf hf₀ hf₁ (hentropy ν hν) (c * t)
  have hfmean : ν.mean f = t * ν.mean total := by simpa [f, total] using ν.mean_affine t 0 total
  rw [q.log_moment_eq_mean_sub_entropy f]
  change ν.mean f - ν.entropy q ≤ _
  rw [hfmean, le_div_iff₀ hc]
  dsimp [total]
  nlinarith only [hsum]

/-- Exponential Markov bound on an arbitrary finite space. It applies to lower tails
by using a negative exponent in the score. -/
theorem eventMass_score_ge_le {Ω : Type*} [Fintype Ω] (q : FiniteLaw Ω)
    (f : Ω → ℝ) (a : ℝ) :
    eventMass q.mass (Finset.univ.filter fun x => a ≤ f x) ≤
      Real.exp (Real.log (q.mean (fun x => Real.exp (f x))) - a) := by
  have hz := q.exp_mean_pos f
  rw [Real.exp_sub, Real.exp_log hz]
  apply (le_div_iff₀ (Real.exp_pos a)).mpr
  rw [eventMass, Finset.sum_mul, FiniteLaw.mean]
  calc
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x => a ≤ f x), q.mass x * Real.exp (f x) :=
      Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Finset.mem_filter.mp hx).2) (q.nonneg x)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
      mul_nonneg (q.nonneg x) (Real.exp_pos _).le

theorem tail_sum_le_of_observedEntropy_le {c : ℝ} (hc : 0 < c)
    (hf : ∀ s, (S s).Determines (X s))
    (hf₀ : ∀ s x, 0 ≤ X s x) (hf₁ : ∀ s x, X s x ≤ 1)
    (hentropy : ∀ p : FiniteLaw (∀ i, A i), p.Dominated q →
      ∑ s, (S s).observedEntropy p q ≤ c * p.entropy q) (t a : ℝ) :
    eventMass q.mass (Finset.univ.filter fun x => a ≤ t * ∑ s, X s x) ≤
      Real.exp ((Real.exp (c * t) - 1) * q.mean (fun x => ∑ s, X s x) / c - a) :=
  (eventMass_score_ge_le q (fun x => t * ∑ s, X s x) a).trans <|
    Real.exp_le_exp.mpr <| sub_le_sub_right
      (log_moment_sum_le_of_observedEntropy_le hc hf hf₀ hf₁ hentropy t) a

end Lorentz.Adaptive
