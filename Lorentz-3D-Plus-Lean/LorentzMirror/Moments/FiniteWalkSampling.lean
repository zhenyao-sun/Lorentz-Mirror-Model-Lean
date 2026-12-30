import LorentzMirror.Moments.FiniteMaximal
import Mathlib.Data.Fintype.Prod

open scoped BigOperators

namespace LorentzMirror.Moments

universe u

/-- A stopped prefix can be sampled with a fixed number of choices by
giving the cemetery state a deterministic, zero-reward continuation. -/
def ChoiceTape (U : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | n + 1 => U × ChoiceTape U n

instance choiceTapeFintype {U : Type u} [Fintype U] (n : ℕ) : Fintype (ChoiceTape U n) :=
  match n with
  | 0 => inferInstanceAs (Fintype PUnit.{u + 1})
  | n + 1 =>
    letI := choiceTapeFintype (U := U) n
    inferInstanceAs (Fintype (U × ChoiceTape U n))

instance choiceTapeInhabited {U : Type u} [Inhabited U] (n : ℕ) : Inhabited (ChoiceTape U n) :=
  match n with
  | 0 => inferInstanceAs (Inhabited PUnit.{u + 1})
  | n + 1 =>
    letI := choiceTapeInhabited (U := U) n
    inferInstanceAs (Inhabited (U × ChoiceTape U n))

namespace ChoiceTape

variable {A U : Type*}

def weight (step : A → U → A) (p : A → U → ℝ) :
    (n : ℕ) → A → ChoiceTape U n → ℝ
  | 0, _, _ => 1
  | n + 1, a, z => p a z.1 * weight step p n (step a z.1) z.2

def cumulative (step : A → U → A) (reward : A → U → ℝ) :
    (n : ℕ) → A → ChoiceTape U n → ℕ → ℝ
  | 0, _, _, _ => 0
  | _ + 1, _, _, 0 => 0
  | n + 1, a, z, k + 1 => reward a z.1 + cumulative step reward n (step a z.1) z.2 k

theorem cumulative_zero (step : A → U → A) (reward : A → U → ℝ) (n : ℕ)
    (a : A) (z : ChoiceTape U n) :
    cumulative step reward n a z 0 = 0 := by cases n <;> rfl

variable [Fintype U]

private theorem sum_succ {n : ℕ} (f : ChoiceTape U (n + 1) → ℝ) :
    (∑ z, f z) = ∑ u : U, ∑ z : ChoiceTape U n, f (u, z) :=
  Fintype.sum_prod_type (fun z : U × ChoiceTape U n => f z)

omit [Fintype U] in
theorem weight_nonneg (step : A → U → A) (p : A → U → ℝ)
    (hp : ∀ a u, 0 ≤ p a u) :
    ∀ n a z, 0 ≤ weight step p n a z
  | 0, _, _ => zero_le_one
  | n + 1, a, z => mul_nonneg (hp a z.1) (weight_nonneg step p hp n (step a z.1) z.2)

theorem sum_weight (step : A → U → A) (p : A → U → ℝ) (hp : ∀ a, ∑ u, p a u = 1) :
    ∀ n a, ∑ z : ChoiceTape U n, weight step p n a z = 1 := by
  intro n
  induction n with
  | zero =>
    intro a
    change (∑ _ : PUnit, (1 : ℝ)) = 1
    simp
  | succ n ih =>
    intro a
    rw [sum_succ]
    simp only [weight, ← Finset.mul_sum, ih, mul_one, hp]

/-- The next reward has zero expected product with every function of the
prefix rewards provided it is centered in each transition row. -/
theorem cumulative_centered (step : A → U → A) (p reward : A → U → ℝ)
    [Inhabited U] (hp : ∀ a, ∑ u, p a u = 1)
    (hr : ∀ a, ∑ u, p a u * reward a u = 0) (n : ℕ) (a : A) :
    ∀ k < n, ∀ g : ChoiceTape U n → ℝ,
      (∀ z z', (∀ j ≤ k, cumulative step reward n a z j =
        cumulative step reward n a z' j) → g z = g z') →
      (∑ z, weight step p n a z * (g z *
        (cumulative step reward n a z (k + 1) - cumulative step reward n a z k))) = 0 := by
  induction n generalizing a with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk g hg
    rcases k with _ | k
    · let c := g default
      have he (z : ChoiceTape U (n + 1)) : g z = c := by
        apply hg
        intro j hj
        rw [Nat.eq_zero_of_le_zero hj, cumulative_zero, cumulative_zero]
      simp_rw [he]
      rw [sum_succ]
      have hterm (u : U) (z : ChoiceTape U n) :
          weight step p (n + 1) a (u, z) * (c *
            (cumulative step reward (n + 1) a (u, z) 1 -
              cumulative step reward (n + 1) a (u, z) 0)) =
            c * (p a u * reward a u) * weight step p n (step a u) z := by
        simp only [weight, cumulative, cumulative_zero, add_zero, sub_zero]
        ring
      simp only [Nat.zero_add, hterm, ← Finset.mul_sum, sum_weight step p hp, mul_one, hr, mul_zero]
    · rw [sum_succ]
      apply Finset.sum_eq_zero
      intro u _
      have he (z : ChoiceTape U n) :
          weight step p (n + 1) a (u, z) * (g (u, z) *
            (cumulative step reward (n + 1) a (u, z) (k + 2) -
              cumulative step reward (n + 1) a (u, z) (k + 1))) =
            p a u * (weight step p n (step a u) z * (g (u, z) *
              (cumulative step reward n (step a u) z (k + 1) -
                cumulative step reward n (step a u) z k))) := by
        simp only [weight, cumulative]
        ring
      simp_rw [he, ← Finset.mul_sum]
      rw [ih (step a u) k (Nat.lt_of_succ_lt_succ hk) (fun z => g (u, z)) ?_, mul_zero]
      intro z z' h
      apply hg
      intro j hj
      rcases j with _ | j
      · simp only [cumulative]
      · simpa only [cumulative] using congrArg (fun x => reward a u + x)
          (h j (Nat.le_of_succ_le_succ hj))

end ChoiceTape

end LorentzMirror.Moments
