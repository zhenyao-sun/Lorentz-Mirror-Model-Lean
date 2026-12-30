import LorentzMirror.Moments.ProjectedLowModes

namespace LorentzMirror.Moments

open scoped BigOperators

/-- Optimize the integer rectangle scale in a grounded spectral count.
A coercivity exponent at most 9/4 and an expected constraint count
of order R⁻³ give the t⁻⁴ᐟ³ exponent uniformly. -/
theorem annealedLowCount_scale (count : ℝ → ℝ) (V C D : ℝ)
    (hV : 0 ≤ V) (hC : 0 < C) (hD : 0 ≤ D)
    (hcount : ∀ a > 0, count a ≤ V)
    (hconstraint : ∀ (R : ℕ), 0 < R → ∀ a > 0,
      C * (R : ℝ) ^ (9 / 4 : ℝ) * a < 1 → count a ≤ V * D / (R : ℝ)^3) :
    ∀ a > 0, count a ≤ V * (1 + 8 * D) * (2 * C) ^ (4 / 3 : ℝ) * a ^ (4 / 3 : ℝ) := by
  intro a ha
  let y : ℝ := 2 * C * a
  let x : ℝ := y⁻¹ ^ (4 / 9 : ℝ)
  have hy : 0 < y := by dsimp [y]; positivity
  have hx : 0 < x := Real.rpow_pos_of_pos (inv_pos.mpr hy) _
  have hyx (r t : ℝ) : x ^ r = y⁻¹ ^ t ↔
      y⁻¹ ^ ((4 / 9 : ℝ) * r) = y⁻¹ ^ t := by
    rw [Real.rpow_mul (inv_nonneg.mpr hy.le)]
  have hpow : x ^ (9 / 4 : ℝ) = y⁻¹ := by
    dsimp [x]
    rw [← Real.rpow_mul (inv_nonneg.mpr hy.le)]
    norm_num
  have hcube : x^3 = (y ^ (4 / 3 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, (hyx _ _).mpr (by norm_num : _ = y⁻¹ ^ (4 / 3 : ℝ)),
      Real.inv_rpow hy.le]
  have hRHS : V * (1 + 8 * D) * (2 * C) ^ (4 / 3 : ℝ) * a ^ (4 / 3 : ℝ) =
      V * (1 + 8 * D) * y ^ (4 / 3 : ℝ) := by
    rw [mul_assoc (V * _) _ _, ← Real.mul_rpow (by positivity) ha.le]
  rw [hRHS]
  by_cases h : 1 ≤ x
  · let R := ⌊x⌋₊
    have hR : 0 < R := by exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ x by simpa only [Nat.cast_one] using h))
    have hR_le : (R : ℝ) ≤ x := Nat.floor_le hx.le
    have hfloor : x < (R : ℝ) + 1 := Nat.lt_floor_add_one _
    have hRpos : 0 < (R : ℝ) := by exact_mod_cast hR
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hhalf : x / 2 ≤ R := by linarith
    have hsmall : C * (R : ℝ) ^ (9 / 4 : ℝ) * a < 1 := by
      have hpow' := Real.rpow_le_rpow hRpos.le hR_le (by norm_num : (0 : ℝ) ≤ 9/4)
      rw [hpow] at hpow'
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow' hC.le) ha.le
      have he : C * y⁻¹ * a = 1/2 := by dsimp [y]; field_simp
      linarith
    have hden : (x/2)^3 ≤ (R : ℝ)^3 := pow_le_pow_left₀ (by positivity) hhalf _
    calc
      _ ≤ V * D / (R : ℝ)^3 := hconstraint R hR a ha hsmall
      _ ≤ V * D / (x/2)^3 := div_le_div_of_nonneg_left (mul_nonneg hV hD) (by positivity) hden
      _ = 8 * V * D * y ^ (4 / 3 : ℝ) := by
        rw [div_pow, hcube]
        field_simp
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hy.le _)
  · have hi : x^3 ≤ 1 := by simpa using pow_le_pow_left₀ hx.le (le_of_not_ge h) 3
    rw [hcube] at hi
    have hpos : 0 < y ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hy _
    have hge : 1 ≤ y ^ (4 / 3 : ℝ) := by
      rw [← one_div] at hi
      simpa using (div_le_iff₀ hpos).mp hi
    have hfirst := mul_le_mul_of_nonneg_right hge hV
    have hsecond := mul_nonneg (mul_nonneg hV hD) hpos.le
    exact (hcount a ha).trans (by nlinarith only [hfirst, hsecond])

namespace DirectedNetwork

/-- The integer constraint estimate transfers to an averaged heat trace
for the actual grounded matrices of the sampled cut volumes. -/
theorem annealed_groundedHeat_scale {Ω : Type*} [Fintype Ω]
    {J S F : Ω → Type*} [∀ ω, Fintype (J ω)] [∀ ω, DecidableEq (J ω)] [∀ ω, Fintype (F ω)]
    (G : ∀ ω, DirectedNetwork (J ω) (S ω) (F ω)) (mass : Ω → ℝ)
    (V C D : ℝ) (hV : 0 ≤ V) (hC : 0 < C) (hD : 0 ≤ D)
    (hcount : ∀ a > 0,
      ∑ ω, mass ω * (lowCount (G ω).groundedEigenvalues a : ℝ) ≤ V)
    (hconstraint : ∀ (R : ℕ), 0 < R → ∀ a > 0,
      C * (R : ℝ) ^ (9 / 4 : ℝ) * a < 1 →
      ∑ ω, mass ω * (lowCount (G ω).groundedEigenvalues a : ℝ) ≤ V * D / (R : ℝ)^3)
    {t : ℝ} (ht : 0 < t) :
    (∑ ω, mass ω * ((G ω).groundedHeat t).trace) ≤
      (V * (1 + 8*D) * (2*C) ^ (4 / 3 : ℝ)) * Real.Gamma (7 / 3 : ℝ) * (1/t) ^ (4 / 3 : ℝ) := by
  have he := weighted_groundedHeat_trace_le G mass
    (show (-1 : ℝ) < 4/3 by norm_num) ht
    (annealedLowCount_scale _ V C D hV hC hD hcount hconstraint)
  simpa only [show (4 / 3 : ℝ) + 1 = 7 / 3 by ring] using he

end DirectedNetwork

end LorentzMirror.Moments
