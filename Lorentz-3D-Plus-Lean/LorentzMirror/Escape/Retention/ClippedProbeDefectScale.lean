import LorentzMirror.Escape.Retention.ClippedProbeAvailabilityScale

namespace LorentzMirror.Retention.ClippedProbeScale

/-- The exact two repeated-probe tails imply the simultaneous-defect
scale once the repeated experiment supplies its upper and lower mass
bounds. Here the same integer trial count occurs in both bounds. -/
theorem defect_mass_le {p mass defect : ℝ} {boxes : ℕ}
    (hp : 0 < p) (hH : 4 ≤ logDensity p) (hboxes : 0 < boxes)
    (hlo : defect*(p^(1/5:ℝ))^(trials p boxes) ≤ mass)
    (hhi : mass ≤ (Real.sqrt p)^(trials p boxes) +
      Real.exp (-p*(trials p boxes:ℝ)*(horizon p:ℝ))) :
    defect ≤ Real.exp (-(boxes:ℝ)*logDensity p ^ 8) := by
  let H := logDensity p
  let s := trials p boxes
  let M := horizon p
  let U := (boxes:ℝ)*H^8
  have hH1 : 1 ≤ H := by linarith
  have hs : (boxes:ℝ)*H^10 ≤ s := (trialCount_bounds hboxes hH1).1
  have hM : H^16 ≤ p*(M:ℝ) := (horizon_mul_bounds hp).1
  have hHb : 16 ≤ H^2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hH 2
    norm_num at hh
    exact hh
  have hH8 : 1 ≤ H^8 := one_le_pow₀ hH1
  have hU : 1 ≤ U := by
    change (1:ℝ) ≤ (boxes:ℝ)*H^8
    have hb : (1:ℝ) ≤ boxes := by exact_mod_cast hboxes
    simpa using (mul_le_mul hb hH8 (by norm_num : (0:ℝ) ≤ 1) (Nat.cast_nonneg boxes))
  have hU' : 2*U ≤ 3*H*(s:ℝ)/10 := by
    have h : 2*H^8 ≤ 3*H^11/10 := by
      have hel := mul_le_mul_of_nonneg_right hHb (show 0 ≤ H^8 by positivity)
      have heu : H^10 ≤ H^11 := pow_le_pow_right₀ hH1 (by decide)
      nlinarith only [hel,heu,show 0 ≤ H^8 by positivity,show H^2*H^8 = H^10 by ring]
    have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ 3*H/10 by positivity)
    have hd := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg boxes)
    dsimp only [U]
    nlinarith only [hh,hd,show H^10*H = H^11 by ring]
  have hM' : H/2 ≤ p*(M:ℝ) := by
    have he : H ≤ H^16 := by
      conv_lhs => rw [← pow_one H]
      exact pow_le_pow_right₀ hH1 (by decide)
    linarith only [hM,he,hH]
  have hU'' : 2*U ≤ p*(s:ℝ)*(M:ℝ)-H*(s:ℝ)/5 := by
    have hh := mul_le_mul_of_nonneg_right hM' (Nat.cast_nonneg s)
    nlinarith only [hh,hU']
  have hlog : Real.log p = -H := by simp [H,logDensity]
  have hlo' : defect*Real.exp (-H*(s:ℝ)/5) ≤ mass := by
    rw [show Real.exp (-H*(s:ℝ)/5) = (p^(1/5:ℝ))^s by
      rw [Real.rpow_def_of_pos hp,← Real.exp_nat_mul,hlog]
      congr 1
      ring]
    exact hlo
  have hhi' : mass ≤ Real.exp (-H*(s:ℝ)/2) + Real.exp (-p*(s:ℝ)*(M:ℝ)) := by
    rw [show Real.exp (-H*(s:ℝ)/2) = (Real.sqrt p)^s by
      rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hp,← Real.exp_nat_mul,hlog]
      congr 1
      ring]
    exact hhi
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-H*(s:ℝ)/5))
  refine hlo'.trans (hhi'.trans ?_)
  have h1 : Real.exp (-H*(s:ℝ)/2) ≤ Real.exp (-2*U)*Real.exp (-H*(s:ℝ)/5) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hU']
  have h2 : Real.exp (-p*(s:ℝ)*(M:ℝ)) ≤ Real.exp (-2*U)*Real.exp (-H*(s:ℝ)/5) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hU'']
  have h3 : 2*Real.exp (-2*U) ≤ Real.exp (-U) := by
    have hh : 2 ≤ Real.exp U := by linarith [Real.add_one_le_exp U]
    calc
      _ ≤ Real.exp U*Real.exp (-2*U) := mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  rw [show -(boxes:ℝ)*logDensity p ^ 8 = -U by dsimp [U,H]; ring]
  nlinarith only [h1,h2,mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg (-H*(s:ℝ)/5))]

end LorentzMirror.Retention.ClippedProbeScale
