import LorentzMirror.Escape.RootLate.FreshDecay

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention

noncomputable def gridCoercivityConstant (d : ℕ) (α : ℝ) : ℝ :=
  2 + 4*(Fintype.card (Port d):ℝ)*(8*(d:ℝ)^2 + (2/α)*(2+8*(d:ℝ)^2))

noncomputable def rootResolventConstant (d : ℕ) (κ : ℝ) : ℝ :=
  Real.sqrt (8*gridCoercivityConstant d κ) + 80*gridCoercivityConstant d κ

/-- At an arm fraction bounded below by κ/(p B), the actual fresh
resolvent is bounded on the stated scale (p B)^3/p. -/
theorem rootResolvent_scale {d B : ℕ} {p α κ : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (hκ : 0 < κ) (hα : 0 < α) (hm : 1 ≤ p*B) (hcoverage : κ/(p*B) ≤ α) :
    let K := gridCoercivityConstant d α
    Real.sqrt (4*K*(1+(B:ℝ)^2)) + 16*K*(1+4*p^2*(B:ℝ)^2)/p ≤
      rootResolventConstant d κ * (p*B)^3/p := by
  let m := p*(B:ℝ)
  let K := gridCoercivityConstant d α
  let K₀ := gridCoercivityConstant d κ
  have hp₀ : 0 < p := hp.1
  have hm₁ : (1:ℝ) ≤ m := hm
  have hm₀ : 0 < m := zero_lt_one.trans_le hm₁
  have hB : (B:ℝ) = m/p := by dsimp [m]; field_simp
  have hB₁ : (1:ℝ) ≤ B := by
    rw [hB]
    exact (le_div_iff₀ hp₀).mpr (by linarith [hp.2])
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀,gridCoercivityConstant]; positivity
  have hK : 0 ≤ K := by dsimp [K,gridCoercivityConstant]; positivity
  have hαi : 2/α ≤ (2/κ)*m := by
    have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (div_pos hκ hm₀) hcoverage
    refine hh.trans_eq ?_
    field_simp
  have hKscale : K ≤ K₀*m := by
    have ha : 8*(d:ℝ)^2 ≤ m*(8*(d:ℝ)^2) := le_mul_of_one_le_left (by positivity) hm₁
    have hb := mul_le_mul_of_nonneg_right hαi (show 0 ≤ 2+8*(d:ℝ)^2 by positivity)
    have hc := mul_le_mul_of_nonneg_left (add_le_add ha hb)
      (show 0 ≤ 4*(Fintype.card (Port d):ℝ) by positivity)
    have hd : (2:ℝ) ≤ 2*m := by linarith
    dsimp [K,K₀,gridCoercivityConstant]
    nlinarith only [hc,hd]
  have hmSq : m ^ 2 ≤ m ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hm₁
  have hs : Real.sqrt (4*K*(1+(B:ℝ)^2)) ≤ Real.sqrt (8*K₀)*(m^3/p) := by
    have hBSq : (1:ℝ)+(B:ℝ)^2 ≤ 2*(B:ℝ)^2 := by nlinarith [mul_le_mul hB₁ hB₁ (by norm_num : (0:ℝ) ≤ 1) (Nat.cast_nonneg _)]
    have hh : 4*K*(1+(B:ℝ)^2) ≤ 8*K₀*m*(B:ℝ)^2 := by
      have h := mul_le_mul hKscale hBSq (by positivity : 0 ≤ 1+(B:ℝ)^2) (mul_nonneg hK₀ hm₀.le)
      nlinarith only [h]
    have hmB : m*(B:ℝ)^2 ≤ (m^3/p)^2 := by
      rw [hB]
      have hpow : m^3 ≤ m^6 := by
        calc
          _ ≤ m^3*m^3 := le_mul_of_one_le_right (pow_nonneg hm₀.le _) (one_le_pow₀ hm₁)
          _ = _ := by ring
      rw [div_pow,div_pow,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by ring_nf; exact hpow) (sq_nonneg _)
    have hQ : 0 ≤ Real.sqrt (8*K₀)*(m^3/p) := by positivity
    rw [← Real.sqrt_sq hQ]
    apply Real.sqrt_le_sqrt
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 8*K₀)]
    exact hh.trans (by
      have q := mul_le_mul_of_nonneg_left hmB (by positivity : 0 ≤ 8*K₀)
      simpa only [mul_assoc] using q)
  have ht : 16*K*(1+4*p^2*(B:ℝ)^2)/p ≤ (80*K₀)*(m^3/p) := by
    have he : p^2*(B:ℝ)^2 = m^2 := by dsimp [m]; ring
    rw [mul_assoc (4:ℝ) (p^2) ((B:ℝ)^2),he,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp₀.le
    have hmSq' : 1 ≤ m^2 := one_le_pow₀ hm₁
    have h := mul_le_mul hKscale (show 1+4*m^2 ≤ 5*m^2 by linarith)
      (by positivity : 0 ≤ 1+4*m^2) (mul_nonneg hK₀ hm₀.le)
    nlinarith only [h]
  change Real.sqrt (4*K*(1+(B:ℝ)^2)) + 16*K*(1+4*p^2*(B:ℝ)^2)/p ≤ _
  exact (add_le_add hs ht).trans_eq (by unfold rootResolventConstant; dsimp [K₀,m]; ring)

end LorentzMirror.Escape.RootLate
