import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace LorentzMirror.Homogenization

/-- The real pairing in the complex covariance of two exit payoffs. -/
def payoffPair (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

theorem payoffPair_eq_re (a b : ℂ) : payoffPair a b = (a * star b).re := by
  simp [payoffPair, Complex.mul_re]

private theorem payoffPair_add (a b c d : ℂ) :
    payoffPair (a + b) (c + d) =
      payoffPair a c + payoffPair a d + (payoffPair b c + payoffPair b d) := by
  simp only [payoffPair, Complex.add_re, Complex.add_im]
  ring

private theorem payoffPair_symm (a b : ℂ) : payoffPair a b = payoffPair b a := by
  unfold payoffPair
  ring

private theorem payoffPair_nonneg (a : ℂ) : 0 ≤ payoffPair a a :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem payoffPair_real_mul (r : ℝ) (a b : ℂ) :
    payoffPair ((r : ℂ) * a) b = r * payoffPair a b := by
  simp only [payoffPair, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

section Finite

variable {Ω : Type*} [Fintype Ω]

/-- Expectation of the real payoff pairing on a finite weighted sample. -/
def finitePair (weight : Ω → ℝ) (a b : Ω → ℂ) : ℝ :=
  ∑ ω, weight ω * payoffPair (a ω) (b ω)

private theorem finitePair_add (weight : Ω → ℝ) (a b c d : Ω → ℂ) :
    finitePair weight (a + b) (c + d) =
      finitePair weight a c + finitePair weight a d +
        (finitePair weight b c + finitePair weight b d) := by
  simp only [finitePair, Pi.add_apply, payoffPair_add, mul_add, Finset.sum_add_distrib]

private theorem finitePair_symm (weight : Ω → ℝ) (a b : Ω → ℂ) :
    finitePair weight a b = finitePair weight b a := by
  exact Finset.sum_congr rfl fun ω _ => by rw [payoffPair_symm]

/-- The single-reveal variance gain of the second mean is bounded by the loss
of cross covariance if the mean increments are negatively proportional. -/
theorem finitePair_reveal_le (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (first second : Ω → ℂ) (ratio : Ω → ℝ)
    (hr : ∀ ω, ratio ω ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ ω, second ω = (-(ratio ω : ℂ)) * first ω) :
    finitePair weight second second + finitePair weight second first ≤ 0 := by
  rw [finitePair, finitePair, ← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro ω _
  rw [← mul_add]
  apply mul_nonpos_of_nonneg_of_nonpos (hw ω)
  have hscale : ∀ z : ℂ, payoffPair (second ω) z = -ratio ω * payoffPair (first ω) z := by
    intro z
    rw [hstep ω]
    simpa only [Complex.ofReal_neg] using payoffPair_real_mul (-ratio ω) (first ω) z
  rw [hscale, payoffPair_symm (first ω) (second ω), hscale]
  have hsign : 0 ≤ ratio ω * (1 - ratio ω) * payoffPair (first ω) (first ω) :=
    mul_nonneg (mul_nonneg (hr ω).1 (sub_nonneg.mpr (hr ω).2)) (payoffPair_nonneg _)
  linarith only [hsign, show
    -ratio ω * (-ratio ω * payoffPair (first ω) (first ω)) +
      -ratio ω * payoffPair (first ω) (first ω) =
      -(ratio ω * (1 - ratio ω) * payoffPair (first ω) (first ω)) by ring]

/-- Finite reveal telescope for (18). The three orthogonality identities are
the martingale identities with tests measurable before the reveal. Padding
a completed path with zero increments allows a deterministic horizon. -/
theorem finitePair_two_source (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (X Y : ℕ → Ω → ℂ) (N : ℕ) (ratio : ℕ → Ω → ℝ)
    (hr : ∀ j < N, ∀ ω, ratio j ω ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ j < N, ∀ ω,
      (Y (j + 1) - Y j) ω = (-(ratio j ω : ℂ)) * (X (j + 1) - X j) ω)
    (hYY : ∀ j < N, finitePair weight (Y (j + 1) - Y j) (Y j - Y 0) = 0)
    (hYX : ∀ j < N, finitePair weight (Y (j + 1) - Y j) (X j) = 0)
    (hXY : ∀ j < N, finitePair weight (Y j) (X (j + 1) - X j) = 0) :
    finitePair weight (Y N - Y 0) (Y N - Y 0) + finitePair weight (Y N) (X N) ≤
      finitePair weight (Y 0) (X 0) := by
  suffices h : ∀ n ≤ N,
      finitePair weight (Y n - Y 0) (Y n - Y 0) + finitePair weight (Y n) (X n) ≤
        finitePair weight (Y 0) (X 0) from h N le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    simp [finitePair, payoffPair]
  | succ j ih =>
    intro hj
    have hjN : j < N := hj
    have hX : X (j + 1) = X j + (X (j + 1) - X j) := by abel
    have hY : Y (j + 1) = Y j + (Y (j + 1) - Y j) := by abel
    have hc : Y (j + 1) - Y 0 = (Y j - Y 0) + (Y (j + 1) - Y j) := by abel
    have hy : finitePair weight (Y j - Y 0) (Y (j + 1) - Y j) = 0 := by
      rw [finitePair_symm]
      exact hYY j hjN
    calc
      _ = (finitePair weight (Y j - Y 0) (Y j - Y 0) + finitePair weight (Y j) (X j)) +
            (finitePair weight (Y (j + 1) - Y j) (Y (j + 1) - Y j) +
             finitePair weight (Y (j + 1) - Y j) (X (j + 1) - X j)) := by
        conv_lhs =>
          congr
          · rw [hc, finitePair_add, hy, hYY j hjN]
          · conv =>
              arg 2
              rw [hY]
            conv =>
              arg 3
              rw [hX]
            rw [finitePair_add, hXY j hjN, hYX j hjN]
        ring
      _ ≤ _ := by
        have h := finitePair_reveal_le weight hw _ _ (ratio j) (hr j hjN) (hstep j hjN)
        linarith [ih (Nat.le_of_lt hjN)]


/-- A finite conditional mean identity tested on every atom of the recorded
history. Zero-weight histories need no choice of conditional probability. -/
def HasZeroFiberMean {H : Type*} (weight : Ω → ℝ) (history : Ω → H)
    (delta : Ω → ℂ) : Prop := by
  classical
  exact ∀ h, ∑ ω ∈ Finset.univ.filter (fun ω => history ω = h),
    (weight ω : ℂ) * delta ω = 0

private theorem finitePair_eq_zero_of_fiberMean {H : Type*} [Fintype H]
    {weight : Ω → ℝ} {history : Ω → H} {delta : Ω → ℂ}
    (hzero : HasZeroFiberMean weight history delta) (test : H → ℂ) :
    finitePair weight delta (test ∘ history) = 0 := by
  classical
  unfold finitePair
  rw [← Finset.sum_fiberwise Finset.univ history]
  apply Finset.sum_eq_zero
  intro h _
  have hz := hzero h
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.zero_re,
    Complex.zero_im] at hre him
  calc
    _ = ∑ ω ∈ Finset.univ.filter (fun ω => history ω = h),
      weight ω * payoffPair (delta ω) (test h) := by
        exact Finset.sum_congr rfl fun ω hω => by simp only [Function.comp_apply, (Finset.mem_filter.mp hω).2]
    _ = _ := by
      simp only [payoffPair, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
        hre, him, zero_mul, add_zero, zero_add]


/-- A finite posterior version of the two-source inequality. The hypotheses
on fiber means express the conditional exit law after each prefix and at the
final reveal. History-indexed tests make the martingale orthogonality exact. -/
theorem finitePair_two_source_posterior
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (X Y : ℕ → Ω → ℂ) (N : ℕ) (ratio : ℕ → Ω → ℝ)
    (H : ℕ → Type*) [∀ j, Fintype (H j)] (history : ∀ j, Ω → H j)
    (oldFirst oldSecond : ∀ j, H j → ℂ) (u v : ℂ) (payoffB : Ω → ℂ)
    (hX : ∀ j, X j = oldFirst j ∘ history j)
    (hY : ∀ j, Y j = oldSecond j ∘ history j)
    (hu : X 0 = fun _ => u) (hv : Y 0 = fun _ => v)
    (hdeltaX : ∀ j < N, HasZeroFiberMean weight (history j) (X (j + 1) - X j))
    (hdeltaY : ∀ j < N, HasZeroFiberMean weight (history j) (Y (j + 1) - Y j))
    (hpayoffB : HasZeroFiberMean weight (history N) (payoffB - Y N))
    (hr : ∀ j < N, ∀ ω, ratio j ω ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ j < N, ∀ ω,
      (Y (j + 1) - Y j) ω = (-(ratio j ω : ℂ)) * (X (j + 1) - X j) ω) :
    finitePair weight (Y N - fun _ => v) (Y N - fun _ => v) +
      finitePair weight payoffB (X N) ≤ (∑ ω, weight ω) * payoffPair v u := by
  have hy : ∀ j < N, finitePair weight (Y (j + 1) - Y j) (Y j - Y 0) = 0 := by
    intro j hj
    have htest : Y j - Y 0 = (fun h => oldSecond j h - v) ∘ history j := by
      rw [hY j, hv]
      rfl
    rw [htest]
    exact finitePair_eq_zero_of_fiberMean (hdeltaY j hj) _
  have hx : ∀ j < N, finitePair weight (Y (j + 1) - Y j) (X j) = 0 := by
    intro j hj
    rw [hX j]
    exact finitePair_eq_zero_of_fiberMean (hdeltaY j hj) _
  have hxy : ∀ j < N, finitePair weight (Y j) (X (j + 1) - X j) = 0 := by
    intro j hj
    rw [finitePair_symm, hY j]
    exact finitePair_eq_zero_of_fiberMean (hdeltaX j hj) _
  have hfin := finitePair_two_source weight hw X Y N ratio hr hstep hy hx hxy
  have hwitness : finitePair weight (payoffB - Y N) (X N) = 0 := by
    rw [hX N]
    exact finitePair_eq_zero_of_fiberMean hpayoffB _
  have hfinal : finitePair weight payoffB (X N) = finitePair weight (Y N) (X N) := by
    have he : payoffB = Y N + (payoffB - Y N) := by abel
    calc
      _ = finitePair weight (Y N + (payoffB - Y N)) (X N + 0) :=
        congrArg₂ (finitePair weight) he (add_zero _).symm
      _ = _ := by
        rw [finitePair_add, hwitness]
        simp [finitePair, payoffPair]
  rw [← hfinal, hv, hu] at hfin
  simpa only [finitePair, Finset.sum_mul] using hfin

/-- The squared conditional discrepancy bounds its linear test against
every function of the observed finite history. This formulation passes
to cylinder tests without matching different posterior random variables. -/
theorem finitePair_variational_le {H : Type*} [Fintype H]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (history : Ω → H) (actual mean : Ω → ℂ)
    (hMean : HasZeroFiberMean weight history (actual - mean)) (test : H → ℂ) :
    2 * finitePair weight actual (test ∘ history) -
      finitePair weight (test ∘ history) (test ∘ history) ≤ finitePair weight mean mean := by
  let g := test ∘ history
  have hz : finitePair weight (actual - mean) g = 0 :=
    finitePair_eq_zero_of_fiberMean hMean test
  have hCross : finitePair weight actual g = finitePair weight mean g := by
    apply sub_eq_zero.mp
    unfold finitePair at hz ⊢
    rw [← Finset.sum_sub_distrib]
    convert hz using 1
    apply Finset.sum_congr rfl
    intro ω _
    simp only [payoffPair, Pi.sub_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [hCross]
  have hBound (ω : Ω) :
      2 * payoffPair (mean ω) (g ω) - payoffPair (g ω) (g ω) ≤
        payoffPair (mean ω) (mean ω) := by
    have h := payoffPair_nonneg (mean ω - g ω)
    simp only [payoffPair, Complex.sub_re, Complex.sub_im] at h ⊢
    linarith
  calc
    _ = ∑ ω, weight ω * (2 * payoffPair (mean ω) (g ω) - payoffPair (g ω) (g ω)) := by
      unfold finitePair
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ ≤ _ := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hBound ω) (hw ω)

end Finite
end LorentzMirror.Homogenization
