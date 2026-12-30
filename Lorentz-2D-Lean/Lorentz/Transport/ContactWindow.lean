module

public import Lorentz.Transport.ContactTemplate
public import Lorentz.Transport.SmallContact

@[expose] public section

namespace Lorentz.Transport

open Filter ScaleParameterBudget

variable (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)

local notation "M" => moderate q hq n
local notation "d" => mesh q hq n
local notation "g" => proximity q hq n

/-- The good-mark separation is eventually larger than any prescribed
multiple of the actual tile radius, uniformly in time. -/
theorem chosenContact_peerSeparation_eventually
    (h : Tendsto (fun j => packing q hq n j / heightBudget (n j)) atTop atTop) (A : ℝ) :
    ∀ᶠ j in atTop, ∀ s : ℝ, A * d j ≤ g j s * M j ^ (-(1/40 : ℝ)) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7/40)).comp hM
  filter_upwards [hM.eventually_ge_atTop 1, chosenBand_cutoff_eventually q hq n h,
    hpow.eventually_ge_atTop (2*A)] with j hm hcut hbig s
  change 2 * A ≤ M j ^ (7/40 : ℝ) at hbig
  have hM₀ := zero_lt_one.trans_le hm
  have hd : 0 ≤ d j := by unfold mesh; positivity
  have hstep : M j ^ (-(1/10 : ℝ)) * M j ^ (3/40 : ℝ) = M j ^ (-(1/40 : ℝ)) := by
    rw [← Real.rpow_add hM₀]
    norm_num
  have hpowstep : M j ^ (1/10 : ℝ) * M j ^ (3/40 : ℝ) = M j ^ (7/40 : ℝ) := by
    rw [← Real.rpow_add hM₀]
    norm_num
  calc
    _ ≤ d j * (M j ^ (7/40 : ℝ) / 2) := by
      rw [mul_comm A]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num)).2
        (show A * 2 ≤ M j ^ (7/40 : ℝ) by simpa only [mul_comm] using hbig)) hd
    _ = (d j * (M j ^ (1/10 : ℝ) / 2)) * M j ^ (3/40 : ℝ) := by rw [← hpowstep]; ring
    _ ≤ (g j s * M j ^ (-(1/10 : ℝ))) * M j ^ (3/40 : ℝ) :=
      mul_le_mul_of_nonneg_right (hcut s) (Real.rpow_nonneg hM₀.le _)
    _ = _ := by rw [mul_assoc, hstep]

/-- The exact small-circuit cutoff absorbs two tile radii and the distance
from the unique shifted nominee to the contact. -/
theorem chosenContact_smallBudget_eventually
    (h : Tendsto (fun j => packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ s D : ℝ, 2 * D ≤ g j s * M j ^ (-(1/40 : ℝ)) / 10 →
      2 * d j + 2 * D ≤ (g j s * M j ^ (-(1/40 : ℝ))) / 2 := by
  filter_upwards [chosenContact_peerSeparation_eventually q hq n h 5] with j hj
  intro s D hD
  linarith only [hj s, hD]

/-- At a large circuit the active-return test radius is smaller than any
fixed fraction of the smallest eligible supporting unit, once the
moderate scale is large enough. -/
theorem chosenContact_largeRadius_eventually
    (h : Tendsto (fun j => packing q hq n j / heightBudget (n j)) atTop atTop) (A : ℝ) :
    ∀ᶠ j in atTop, ∀ (s : ℝ) (v : ℕ),
      g j s * M j ^ (-(1/10 : ℝ)) ≤ (2 : ℝ)^v →
      g j s * M j ^ (-(1/40 : ℝ)) / 20 ≤ (2 : ℝ)^v →
      ∀ k : Fin 256, A * (alpha q hq n j * g j s) ≤ (transportRouteUnit v k : ℝ) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/40)).comp hM
  filter_upwards [hM.eventually_ge_atTop 1, chosenTransportRouteUnits_eventually q hq n h 0,
    hpow.eventually_ge_atTop (20 * A * (2 : ℝ)^524)] with j hm hj hpower s v hv hg k
  have hm₀ := zero_lt_one.trans_le hm
  have hv' := (hj s v hv).1
  have hscale : (2 : ℝ)^v ≤ (transportRouteUnit v k : ℝ) * (2 : ℝ)^524 := by
    rw [transportRouteUnit_eq v k hv', Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hdecay : 20 * A * (2 : ℝ)^524 * M j ^ (-(1/40 : ℝ)) ≤ 1 := by
    calc
      _ ≤ M j ^ (1/40 : ℝ) * M j ^ (-(1/40 : ℝ)) :=
        mul_le_mul_of_nonneg_right hpower (Real.rpow_nonneg hm₀.le _)
      _ = _ := by rw [← Real.rpow_add hm₀, add_neg_cancel, Real.rpow_zero]
  have hweak : alpha q hq n j = M j ^ (-(1/40 : ℝ)) * M j ^ (-(1/40 : ℝ)) := by
    unfold alpha
    rw [← Real.rpow_add hm₀]
    norm_num
  have hmpos : 0 ≤ g j s * M j ^ (-(1/40 : ℝ)) / 20 :=
    div_nonneg (mul_nonneg (proximity_nonneg q hq n hm₀ s) (Real.rpow_nonneg hm₀.le _)) (by norm_num)
  have hmul : (A * (alpha q hq n j * g j s)) * (2 : ℝ)^524 ≤ (2 : ℝ)^v := calc
    _ = (20 * A * (2 : ℝ)^524 * M j ^ (-(1/40 : ℝ))) *
        (g j s * M j ^ (-(1/40 : ℝ)) / 20) := by rw [hweak]; ring
    _ ≤ _ := (mul_le_of_le_one_left hmpos hdecay).trans hg
  exact le_of_mul_le_mul_right (hmul.trans hscale) (pow_pos (by norm_num : (0 : ℝ) < 2) _)

end Lorentz.Transport
