import LorentzMirror.Escape.Coefficient.BridgeSeries
import LorentzMirror.Escape.Coefficient.Compositions

open scoped BigOperators

namespace LorentzMirror.Escape.Coefficient

noncomputable section

/-- Exact bridge weight for a fixed split of the signs and a fixed common
total. The exponent is written with a denominator to match the geometric
generating function; impossible totals contribute zero. -/
theorem fixedClosingDescriptions_mass {t : ℝ} (ht : t < 1) (k l m : ℕ) :
    ∑ w ∈ closingDescriptions (k + 1) (l + 1) (m + 1),
      ((w.2.1.map (fun len => (t / 2) * (1 - t) ^ (len - 1))).prod *
        (w.2.2.map (fun len => (t / 2) * (1 - t) ^ (len - 1))).prod) =
      ((k + 1 + (l + 1)).choose (k + 1) * (m.choose k * m.choose l) : ℕ) *
        ((t / 2) ^ (k + l + 2) / (1 - t) ^ (k + l)) * ((1 - t)^2)^m := by
  rw [closingDescriptions_weight]
  by_cases hk : k ≤ m
  · by_cases hl : l ≤ m
    · have he : (1 - t) ^ (m - k) * (1 - t) ^ (m - l) * (1 - t) ^ (k + l) =
          ((1 - t)^2)^m := by
        rw [← pow_add, ← pow_add, ← pow_mul]
        congr 1
        omega
      rw [← he, show k + l + 2 = (k + 1) + (l + 1) by omega, pow_add (t / 2) (k + 1) (l + 1)]
      have h₀ : 1 - t ≠ 0 := by linarith
      field_simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < l)]
      simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k)]
    simp

/-- The total bridge mass across all sign splits and common totals. -/
def descriptionMass (t : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ∑' m : ℕ,
    ∑ w ∈ closingDescriptions (k + 1) (n - k + 1) (m + 1),
      ((w.2.1.map (fun len => (t / 2) * (1 - t) ^ (len - 1))).prod *
        (w.2.2.map (fun len => (t / 2) * (1 - t) ^ (len - 1))).prod)

theorem descriptionMass_eq (t : ℝ) (ht : t < 1) (n : ℕ) :
    descriptionMass t n = t * countedMassRatio t n := by
  unfold descriptionMass countedMassRatio
  simp only [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hs : k + (n - k) = n := by have := Finset.mem_range.mp hk; omega
  have hks : k + 1 + (n - k + 1) = n + 2 := by omega
  simp_rw [fixedClosingDescriptions_mass ht, hs, hks, Nat.cast_mul]
  have hterm (m : ℕ) :
      ((n + 2).choose (k + 1) : ℝ) * ((m.choose k : ℝ) * (m.choose (n - k) : ℝ)) *
        ((t / 2) ^ (n + 2) / (1 - t) ^ n) * ((1 - t)^2)^m =
      ((n + 2).choose (k + 1) : ℝ) * ((t / 2) ^ (n + 2) / (1 - t) ^ n) *
        ((m.choose k : ℝ) * m.choose (n - k) * ((1 - t)^2)^m) := by ring
  simp_rw [hterm, tsum_mul_left]
  rw [div_pow, pow_succ t (n + 1)]
  ring

/-- Length recorded as the mean of all the run lengths. For equal positive
and negative lengths (m+1), their sum is (2(m+1)). -/
def descriptionLengthMass (t : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ∑' m : ℕ, (2 * ((m : ℝ) + 1) / ((n : ℝ) + 2)) *
    ∑ w ∈ closingDescriptions (k + 1) (n - k + 1) (m + 1),
      ((w.2.1.map (fun len => (t / 2) * (1 - t) ^ (len - 1))).prod *
        (w.2.2.map (fun len => (t / 2) * (1 - t) ^ (len - 1))).prod)

theorem descriptionLengthMass_eq (t : ℝ) (ht : t < 1) (n : ℕ) :
    descriptionLengthMass t n = countedLengthMass t n := by
  unfold descriptionLengthMass countedLengthMass
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hs : k + (n - k) = n := by have := Finset.mem_range.mp hk; omega
  have hks : k + 1 + (n - k + 1) = n + 2 := by omega
  simp_rw [fixedClosingDescriptions_mass ht, hs, hks, Nat.cast_mul]
  have hterm (m : ℕ) :
      (2 * ((m : ℝ) + 1) / ((n : ℝ) + 2)) *
        (((n + 2).choose (k + 1) : ℝ) * ((m.choose k : ℝ) * (m.choose (n - k) : ℝ)) *
          ((t / 2) ^ (n + 2) / (1 - t) ^ n) * ((1 - t)^2)^m) =
      (2 / ((n : ℝ) + 2)) * ((n + 2).choose (k + 1) : ℝ) *
        ((t / 2) ^ (n + 2) / (1 - t) ^ n) *
        (((m : ℝ) + 1) * ((m.choose k : ℝ) * m.choose (n - k)) * ((1 - t)^2)^m) := by ring
  simp_rw [hterm, tsum_mul_left, div_pow]
  ring

end

end LorentzMirror.Escape.Coefficient
