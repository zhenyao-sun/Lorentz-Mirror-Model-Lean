import LorentzMirror.Homogenization.FiniteCovariance

open scoped BigOperators

namespace LorentzMirror.Homogenization

/-- Replacing each of the graph-conditioned walk means by an independent
sample gives this real score, with the true exits and the test fixed. -/
def exitScore (true₁ true₂ test walk₁ walk₂ : ℂ) : ℝ :=
  2 * payoffPair (true₂ - walk₂) test - payoffPair test test +
    payoffPair true₂ true₁ - payoffPair walk₂ walk₁

private theorem weighted_pair_mean {A : Type*} [Fintype A]
    (w : A → ℝ) (a : A → ℂ) (z : ℂ) :
    (∑ x, w x * payoffPair (a x) z) = payoffPair (∑ x, (w x : ℂ) * a x) z := by
  unfold payoffPair
  simp only [Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem weighted_pair_mean_right {A : Type*} [Fintype A]
    (w : A → ℝ) (a : A → ℂ) (z : ℂ) :
    (∑ x, w x * payoffPair z (a x)) = payoffPair z (∑ x, (w x : ℂ) * a x) := by
  unfold payoffPair
  simp only [Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Independent finite tapes reproduce all of the scalar two-source
variance terms, including the product of the two walk means. -/
theorem exitScore_independent_tapes {A B : Type*} [Fintype A] [Fintype B]
    (w : A → ℝ) (v : B → ℝ) (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1)
    (a : A → ℂ) (b : B → ℂ) (true₁ true₂ test : ℂ) :
    (∑ i, ∑ j, w i * v j * exitScore true₁ true₂ test (a i) (b j)) =
      exitScore true₁ true₂ test (∑ i, (w i : ℂ) * a i) (∑ j, (v j : ℂ) * b j) := by
  have hlin (q z : ℂ) : payoffPair (true₂-q) z = payoffPair true₂ z - payoffPair q z := by
    simp [payoffPair,Complex.sub_re,Complex.sub_im]
    ring
  let k := 2 * payoffPair true₂ test - payoffPair test test + payoffPair true₂ true₁
  have he (p q : ℂ) : exitScore true₁ true₂ test p q = k - 2 * payoffPair q test - payoffPair q p := by
    rw [exitScore,hlin]
    unfold k
    ring
  simp_rw [he, mul_assoc, ← Finset.mul_sum]
  have hInner (i : A) :
      (∑ j, v j * (k - 2 * payoffPair (b j) test - payoffPair (b j) (a i))) =
          k - 2 * payoffPair (∑ j, (v j : ℂ) * b j) test -
            payoffPair (∑ j, (v j : ℂ) * b j) (a i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hv, one_mul]
    rw [show (∑ j, v j * (2 * payoffPair (b j) test)) =
        2 * ∑ j, v j * payoffPair (b j) test by rw [Finset.mul_sum]; congr 1; funext j; ring]
    rw [weighted_pair_mean,weighted_pair_mean]
  simp only [hInner]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,hw,one_mul]
  rw [weighted_pair_mean_right]

end LorentzMirror.Homogenization
