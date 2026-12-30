module

public import Lorentz.Adaptive.Concentration
public import Lorentz.Adaptive.Union
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Lorentz.Adaptive

open scoped BigOperators
open Classical

variable {ι σ : Type*} {A : ι → Type*} [Fintype ι] [∀ i, Fintype (A i)]
    [DecidableEq ι] [Fintype σ]

/-- The bounded-read conclusion of the union argument. The hypothesis gives the
same coordinate weights for every stopped set and is the single-observation entropy
comparison needed by the argument. -/
theorem sum_observedEntropy_le_of_queryWeight
    (S : σ → StoppedSet A) (p q : FiniteLaw (∀ i, A i)) (b : ℕ)
    (hb : ∀ x i, multiplicity S x i ≤ b) (w : (∀ i, A i) → ι → ℝ)
    (hw : ∀ T : StoppedSet A,
      T.observedEntropy p q ≤ queryWeight T w ∧ queryWeight T w ≤ 6 * p.entropy q)
    (hpq : p.Dominated q) :
    ∑ s, (S s).observedEntropy p q ≤ (6 * (b : ℝ) ^ 2) * p.entropy q := by
  calc
    _ ≤ ∑ s, queryWeight (S s) w := Finset.sum_le_sum fun s _ => (hw (S s)).1
    _ ≤ (6 * p.entropy q) * (b : ℝ) ^ 2 := by
      apply sum_queryWeight_le S w b _ hb
      intro J
      have hT := hw (StoppedSet.biUnion J S)
      exact ⟨((StoppedSet.biUnion J S).observedEntropy_nonneg hpq).trans hT.1, hT.2⟩
    _ = _ := by ring

/-- The exponential moment consequence of a single-observation entropy comparison
with common coordinate weights. -/
theorem log_moment_sum_le_of_queryWeight
    {S : σ → StoppedSet A} {q : FiniteLaw (∀ i, A i)} {b : ℕ} (hb₀ : 0 < b)
    (hb : ∀ x i, multiplicity S x i ≤ b)
    {X : σ → (∀ i, A i) → ℝ} (hf : ∀ s, (S s).Determines (X s))
    (hf₀ : ∀ s x, 0 ≤ X s x) (hf₁ : ∀ s x, X s x ≤ 1)
    (hw : ∀ p : FiniteLaw (∀ i, A i), p.Dominated q →
      ∃ w : (∀ i, A i) → ι → ℝ, ∀ T : StoppedSet A,
        T.observedEntropy p q ≤ queryWeight T w ∧ queryWeight T w ≤ 6 * p.entropy q)
    (t : ℝ) :
    Real.log (q.mean (fun x => Real.exp (t * ∑ s, X s x))) ≤
      (Real.exp ((6 * (b : ℝ) ^ 2) * t) - 1) * q.mean (fun x => ∑ s, X s x) /
        (6 * (b : ℝ) ^ 2) := by
  have hc : 0 < 6 * (b : ℝ) ^ 2 := mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr hb₀) _)
  refine log_moment_sum_le_of_observedEntropy_le hc hf hf₀ hf₁ ?_ t
  intro p hpq
  obtain ⟨w, hw⟩ := hw p hpq
  exact sum_observedEntropy_le_of_queryWeight S p q b hb w hw hpq

end Lorentz.Adaptive
