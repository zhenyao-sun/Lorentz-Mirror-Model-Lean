import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Set Polynomial
open scoped BigOperators Topology

namespace LorentzMirror.Escape.Coefficient

/-- Near zero from above, a geometric series weighted by a falling factorial
has a pole of exactly that factorial's order plus one. -/
theorem scaled_descFactorial_geometric (k j : ℕ) (hj : j ≤ k) :
    Tendsto (fun t : ℝ => t ^ (k + 1) *
      (∑' m : ℕ, (m.descFactorial j : ℝ) * ((1 - t) ^ 2) ^ m))
      (𝓝[>] 0) (𝓝 (if j = k then (k.factorial : ℝ) / 2 ^ (k + 1) else 0)) := by
  let f : ℝ → ℝ := fun t =>
    (j.factorial : ℝ) * ((1 - t) ^ 2) ^ j * t ^ (k - j) / (2 - t) ^ (j + 1)
  have hcont : ContinuousAt f 0 := by
    dsimp [f]
    apply ContinuousAt.div <;> first | fun_prop | norm_num
  have hf₀ : f 0 = (if j = k then (k.factorial : ℝ) / 2 ^ (k + 1) else 0) := by
    by_cases h : j = k
    · subst j
      simp [f]
    · have hpos : k - j ≠ 0 := by omega
      simp [f, h, hpos]
  rw [← hf₀]
  apply (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr'
  have hopen : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hopen] with t ht
  have ht₀ := ht.1
  have ht₁ := ht.2
  have hpow : ‖(1 - t) ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  simp only [tsum_descFactorial_mul_geometric_of_norm_lt_one j hpow, f]
  rw [show 1 - (1 - t) ^ 2 = t * (2 - t) by ring, mul_pow]
  have hk : k + 1 = k - j + (j + 1) := by omega
  rw [hk, pow_add]
  have ht₂ : 2 - t ≠ 0 := by linarith
  field_simp
  ring

private theorem pow_as_descFactorial (m j : ℕ) :
    (m : ℝ) ^ j = ∑ i ∈ Finset.range (j + 1),
      (Nat.stirlingSecond j i : ℝ) * (m.descFactorial i : ℝ) := by
  exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial m j

theorem scaled_pow_geometric (k j : ℕ) (hj : j ≤ k) :
    Tendsto (fun t : ℝ => t ^ (k + 1) *
      (∑' m : ℕ, (m : ℝ) ^ j * ((1 - t) ^ 2) ^ m)) (𝓝[>] 0)
      (𝓝 (if j = k then (k.factorial : ℝ) / 2 ^ (k + 1) else 0)) := by
  have hterm (i : ℕ) (hi : i ∈ Finset.range (j + 1)) :=
    (scaled_descFactorial_geometric k i (by have := Finset.mem_range.mp hi; omega)).const_mul
      (Nat.stirlingSecond j i : ℝ)
  have h := tendsto_finsetSum (Finset.range (j + 1)) hterm
  have he : (∑ i ∈ Finset.range (j + 1), (Nat.stirlingSecond j i : ℝ) *
      (if i = k then (k.factorial : ℝ) / 2 ^ (k + 1) else 0))
      = if j = k then (k.factorial : ℝ) / 2 ^ (k + 1) else 0 := by
    by_cases hh : j = k
    · subst j
      simp [Finset.sum_ite_eq', Nat.stirlingSecond_self]
    · have hkk : k ∉ Finset.range (j + 1) := by
        simpa using (show j < k by omega)
      simp [hh, Finset.sum_ite_eq', hkk]
  rw [he] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hpow : ‖(1 - t) ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [ht.1, ht.2]
  simp_rw [pow_as_descFactorial _ j, Finset.sum_mul, mul_assoc,
    Summable.tsum_finsetSum (fun i _ =>
      (summable_descFactorial_mul_geometric_of_norm_lt_one i hpow).mul_left
        (Nat.stirlingSecond j i : ℝ)), tsum_mul_left, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Under geometric weighting, only the coefficient of degree `k` survives
at the normalization for that degree. This works for polynomials of smaller
degree as well, in which case the limit is zero. -/
theorem scaled_polynomial_geometric (k : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ k) :
    Tendsto (fun t : ℝ => t ^ (k + 1) *
      (∑' m : ℕ, P.eval (m : ℝ) * ((1 - t) ^ 2) ^ m)) (𝓝[>] 0)
      (𝓝 (P.coeff k * (k.factorial : ℝ) / 2 ^ (k + 1))) := by
  have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :=
    (scaled_pow_geometric k i (by have := Finset.mem_range.mp hi; omega)).const_mul (P.coeff i)
  have h := tendsto_finsetSum (Finset.range (k + 1)) hterm
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range,
    Nat.lt_succ_self, ite_true, mul_div_assoc'] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hpow : ‖(1 - t) ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [ht.1, ht.2]
  simp_rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_mul, mul_assoc,
    Summable.tsum_finsetSum (fun i _ =>
      (summable_pow_mul_geometric_of_norm_lt_one i hpow).mul_left (P.coeff i)),
    tsum_mul_left, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Counting polynomial for an ordered pair of positive compositions of
a common total `m+1` with `a+1` and `b+1` parts respectively. -/
noncomputable def compositionPolynomial (a b : ℕ) : ℝ[X] :=
  C (1 / ((a.factorial : ℝ) * b.factorial)) *
    (descPochhammer ℝ a * descPochhammer ℝ b)

theorem compositionPolynomial_eval (a b m : ℕ) :
    (compositionPolynomial a b).eval (m : ℝ) = (m.choose a : ℝ) * (m.choose b : ℝ) := by
  have h (j : ℕ) : (descPochhammer ℝ j).eval (m : ℝ) =
      (j.factorial : ℝ) * (m.choose j : ℝ) := by
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  simp only [compositionPolynomial, eval_mul, eval_C, h]
  field_simp [show (a.factorial : ℝ) ≠ 0 by positivity, show (b.factorial : ℝ) ≠ 0 by positivity]

private theorem compositionPolynomial_monicPart (a b : ℕ) :
    (descPochhammer ℝ a * descPochhammer ℝ b).Monic :=
  Monic.mul (monic_descPochhammer ℝ a) (monic_descPochhammer ℝ b)

private theorem compositionPolynomial_degree_monicPart (a b : ℕ) :
    (descPochhammer ℝ a * descPochhammer ℝ b).natDegree = a + b := by
  rw [natDegree_mul (monic_descPochhammer ℝ a).ne_zero (monic_descPochhammer ℝ b).ne_zero,
    descPochhammer_natDegree, descPochhammer_natDegree]

theorem compositionPolynomial_degree (a b : ℕ) :
    (compositionPolynomial a b).natDegree = a + b := by
  rw [compositionPolynomial, natDegree_C_mul (by positivity), compositionPolynomial_degree_monicPart]

theorem compositionPolynomial_coeff (a b : ℕ) :
    (compositionPolynomial a b).coeff (a + b) = 1 / ((a.factorial : ℝ) * b.factorial) := by
  rw [compositionPolynomial, coeff_C_mul, ← compositionPolynomial_degree_monicPart a b,
    ← leadingCoeff, compositionPolynomial_monicPart a b, mul_one]

/-- Limit for the generating function of the two composition counts. -/
theorem scaled_composition_geometric (a b : ℕ) :
    Tendsto (fun t : ℝ => t ^ (a + b + 1) *
      (∑' m : ℕ, (m.choose a : ℝ) * m.choose b * ((1 - t)^2)^m)) (𝓝[>] 0)
      (𝓝 ((a + b).choose a / (2 : ℝ) ^ (a + b + 1))) := by
  have h := scaled_polynomial_geometric (a + b) (compositionPolynomial a b)
    (compositionPolynomial_degree a b).le
  simp only [compositionPolynomial_eval, compositionPolynomial_coeff] at h
  have hc : ((a + b).choose a : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) =
      ((a + b).factorial : ℝ) := by
    exact_mod_cast (show (a + b).choose a * a.factorial * b.factorial = (a + b).factorial by
      simpa using Nat.choose_mul_factorial_mul_factorial (show a ≤ a + b by omega))
  convert h using 2
  field_simp
  rw [← hc]

theorem scaled_composition_weighted_geometric (a b : ℕ) :
    Tendsto (fun t : ℝ => t ^ (a + b + 2) *
      (∑' m : ℕ, ((m : ℝ) + 1) * ((m.choose a : ℝ) * m.choose b) * ((1 - t)^2)^m))
      (𝓝[>] 0) (𝓝 ((a + b + 1 : ℕ) * ((a + b).choose a : ℝ) /
        2 ^ (a + b + 2))) := by
  let R : ℝ[X] := X + 1
  have hdeg : R.natDegree = 1 := by simp [R]
  have hc : R.coeff 1 = 1 := by simp [R, coeff_one]
  have hne : R ≠ 0 := by
    intro he
    simp [he] at hc
  have hp : compositionPolynomial a b ≠ 0 := by
    intro h
    have he := compositionPolynomial_coeff a b
    rw [h, coeff_zero] at he
    have : 0 < (1 : ℝ) / ((a.factorial : ℝ) * b.factorial) := by positivity
    linarith
  have hdegree : (R * compositionPolynomial a b).natDegree ≤ a + b + 1 := by
    rw [natDegree_mul hne hp, hdeg, compositionPolynomial_degree]
    omega
  have hcoef : (R * compositionPolynomial a b).coeff (a + b + 1) =
      1 / ((a.factorial : ℝ) * b.factorial) := by
    have he := coeff_mul_degree_add_degree R (compositionPolynomial a b)
    rw [← coeff_natDegree, ← coeff_natDegree, hdeg, compositionPolynomial_degree, hc, one_mul, compositionPolynomial_coeff] at he
    rwa [Nat.add_comm 1] at he
  have h := scaled_polynomial_geometric (a + b + 1) _ hdegree
  simp only [eval_mul, compositionPolynomial_eval, hcoef] at h
  change Tendsto (fun t : ℝ => t ^ (a + b + 1 + 1) * (∑' m : ℕ,
      R.eval (m : ℝ) * ((m.choose a : ℝ) * m.choose b) * ((1 - t) ^ 2) ^ m))
    (𝓝[>] 0) (𝓝 (1 / ((a.factorial : ℝ) * b.factorial) *
      ((a + b + 1).factorial : ℝ) / 2 ^ (a + b + 1 + 1))) at h
  simp only [R, eval_add, eval_X, eval_one] at h
  have hchoose : ((a + b).choose a : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) =
      ((a + b).factorial : ℝ) := by
    exact_mod_cast (show (a + b).choose a * a.factorial * b.factorial = (a + b).factorial by
      simpa using Nat.choose_mul_factorial_mul_factorial (show a ≤ a + b by omega))
  convert h using 2
  rw [Nat.factorial_succ, Nat.cast_mul, ← hchoose]
  field_simp

end LorentzMirror.Escape.Coefficient
