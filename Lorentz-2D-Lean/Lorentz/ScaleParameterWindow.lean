module

public import Lorentz.ScaleParameterBudget

@[expose] public section

namespace Lorentz.ScaleParameterBudget

open Filter
open scoped Topology

/-- The integer offset has at most a factor-two rounding loss. -/
theorem offset_pow_ge {M : ℝ} (hM : 1 ≤ M) :
    M ^ (3/4 : ℝ) ≤ 2 * (2 : ℝ)^(offset M) := by
  let x := (3/4 : ℝ) * (Real.log M / Real.log 2)
  have hx : x ≤ (offset M : ℝ) + 1 := (Nat.lt_floor_add_one x).le
  calc
    _ = (2 : ℝ)^x := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hM),
        Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ))]
      congr 1
      dsimp [x]
      field_simp
    _ ≤ (2 : ℝ)^((offset M : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
    _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast, mul_comm]

section Sequence

variable (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
local notation "K" => packing q hq n
local notation "M" => moderate q hq n

noncomputable def selectedIndex (j : ℕ) : ℕ := lastIndex q hq (n j) (M j)

noncomputable def selectedMeshIndex (j : ℕ) : ℕ := meshIndex (selectedIndex q hq n j) (M j)

local notation "i" => selectedIndex q hq n
local notation "b" => selectedMeshIndex q hq n

noncomputable def finalSide (j : ℕ) : ℝ := (2 : ℝ)^(n j)
noncomputable def initialRadius (j : ℕ) : ℝ := (2 : ℝ)^(i j)
noncomputable def mesh (j : ℕ) : ℝ := (2 : ℝ)^(b j)

local notation "R" => finalSide n
local notation "r" => initialRadius q hq n
local notation "d" => mesh q hq n
local notation "P" => fun j => κ q hq (i j)

variable (h : Tendsto (fun j => packing q hq n j / heightBudget (n j)) atTop atTop)

include h in
theorem mesh_tendsto : Tendsto d atTop atTop := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hp := (tendsto_rpow_atTop (show (0 : ℝ) < 1/4 by norm_num)).comp hM
  let C := 1446 * (723 * κ q hq 0)
  have hC : 0 < C := by
    dsimp [C]
    have := one_le_κ q hq 0
    positivity
  apply tendsto_atTop.mpr
  intro c
  filter_upwards [hp.eventually_ge_atTop (c * C), hM.eventually_ge_atTop 1,
    lastIndex_eventually q hq n h] with j hc hj hi
  exact ((le_div_iff₀ hC).2 hc).trans (mesh_lower_of_lastIndex q hq hj hi)

include h in
theorem meshIndex_offset_eventually :
    ∀ᶠ j in atTop, b j + offset (M j) = i j := by
  filter_upwards [(mesh_tendsto q hq n h).eventually_gt_atTop 1] with j hj
  have hb : 0 < b j := by
    by_contra! z
    have hz : b j = 0 := by omega
    change (1 : ℝ) < 2 ^ (b j) at hj
    rw [hz, pow_zero] at hj
    exact (lt_irrefl _ hj)
  have hoff : offset (M j) ≤ i j := by
    change 0 < i j - offset (M j) at hb
    omega
  exact Nat.sub_add_cancel hoff

include h in
theorem initialRadius_div_finalSide_tendsto :
    Tendsto (fun j => r j / R j) atTop (𝓝 0) := by
  have hratio := (moderate_div_packing_tendsto q hq n h).const_mul 723
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun j => 723 * (M j / K j)) atTop (𝓝 0) by simpa using hratio)
  · exact Eventually.of_forall fun _ => by unfold initialRadius finalSide; positivity
  · filter_upwards [lastIndex_eventually q hq n h] with j hj
    calc
      _ ≤ 723 * M j / K j := hj.2.2.2.2
      _ = _ := by ring

noncomputable def startSpacing (j : ℕ) : ℝ := r j / Real.sqrt (P j)
noncomputable def endSpacing (j : ℕ) : ℝ := R j / Real.sqrt (M j)

noncomputable def startTime (j : ℕ) : ℝ := 2 * Real.log (startSpacing q hq n j / d j)
noncomputable def endTime (j : ℕ) : ℝ := 2 * Real.log (endSpacing q hq n j / d j)

local notation "S" => startTime q hq n
local notation "T" => endTime q hq n

noncomputable def lambda (j : ℕ) (s : ℝ) : ℝ := Exposure.scale (d j) s

noncomputable def proximity (j : ℕ) (s : ℝ) : ℝ :=
  Exposure.proximityThreshold (d j) (M j) (S j) s

noncomputable def alpha (j : ℕ) : ℝ := M j ^ (-(1/20 : ℝ))

noncomputable def blockSide (j : ℕ) (s : ℝ) : ℝ := (M j)^6 * lambda q hq n j s

noncomputable def weak (j : ℕ) : ℝ := ((M j)^2)⁻¹

private theorem scale_log_ratio {meshSize l : ℝ} (hd : 0 < meshSize) (hl : 0 < l) :
    Exposure.scale meshSize (2 * Real.log (l/meshSize)) = l := by
  unfold Exposure.scale
  rw [show 2 * Real.log (l / meshSize) / 2 = Real.log (l / meshSize) by ring,
    Real.exp_log (div_pos hl hd)]
  field_simp

theorem lambda_start (j : ℕ) : lambda q hq n j (S j) = startSpacing q hq n j := by
  apply scale_log_ratio
  · unfold mesh
    positivity
  · have hp := zero_lt_one.trans_le (one_le_κ q hq (i j))
    unfold startSpacing initialRadius
    positivity

theorem lambda_end {j : ℕ} (hm : 0 < M j) :
    lambda q hq n j (T j) = endSpacing q hq n j := by
  apply scale_log_ratio
  · unfold mesh
    positivity
  · unfold endSpacing finalSide
    positivity

private theorem exp_neg_log_ratio {meshSize l : ℝ} (hd : 0 < meshSize) (hl : 0 < l) :
    Real.exp (-(2 * Real.log (l/meshSize))) = (meshSize/l)^2 := by
  rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (div_pos hl hd)]
  field_simp

theorem exp_neg_startTime (j : ℕ) :
    Real.exp (-S j) = P j / ((2 : ℝ)^(i j - b j))^2 := by
  have hp : 0 < P j := zero_lt_one.trans_le (one_le_κ q hq _)
  have hs := Real.sqrt_pos.mpr hp
  have hls : 0 < startSpacing q hq n j := by unfold startSpacing initialRadius; positivity
  have hd : 0 < d j := by unfold mesh; positivity
  have hpow : (2 : ℝ)^(i j) = 2^(b j) * 2^(i j - b j) := by
    have hb : b j ≤ i j := meshIndex_le (i j) (M j)
    rw [← pow_add, Nat.add_sub_of_le hb]
  rw [startTime, exp_neg_log_ratio hd hls, startSpacing, initialRadius, hpow, mesh]
  rw [show (2 : ℝ)^(b j) / (2^(b j) * 2^(i j - b j) / Real.sqrt (P j)) =
    Real.sqrt (P j) / 2^(i j - b j) by
      rw [div_div_eq_mul_div, mul_div_mul_left _ _ (by positivity)]]
  rw [div_pow, Real.sq_sqrt hp.le]

theorem exp_neg_endTime {j : ℕ} (hm : 0 < M j) :
    Real.exp (-T j) = M j * (d j / R j)^2 := by
  have hel : 0 < endSpacing q hq n j := by unfold endSpacing finalSide; positivity
  have hd : 0 < d j := by unfold mesh; positivity
  rw [endTime, exp_neg_log_ratio hd hel, endSpacing, div_div_eq_mul_div]
  calc
    _ = (Real.sqrt (M j) * (d j / R j))^2 := by ring
    _ = _ := by rw [mul_pow, Real.sq_sqrt hm.le]

theorem exp_neg_startTime_spatial (j : ℕ) :
    Real.exp (-S j) = P j * (d j / r j)^2 := by
  have hp : 0 < P j := zero_lt_one.trans_le (one_le_κ q hq _)
  have hls : 0 < startSpacing q hq n j := by unfold startSpacing initialRadius; positivity
  have hd : 0 < d j := by unfold mesh; positivity
  rw [startTime, exp_neg_log_ratio hd hls, startSpacing, div_div_eq_mul_div]
  calc
    _ = (Real.sqrt (P j) * (d j / r j))^2 := by ring
    _ = _ := by rw [mul_pow, Real.sq_sqrt hp.le]

include h in
theorem start_survival_eventually :
    ∀ᶠ j in atTop, M j ^ (-(1/2 : ℝ)) / 1446 ≤ Real.exp (-S j) ∧
      Real.exp (-S j) ≤ 4 * M j ^ (-(1/2 : ℝ)) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [hM.eventually_ge_atTop 1, lastIndex_eventually q hq n h,
    meshIndex_offset_eventually q hq n h] with j hm hi hoff
  have hm' := zero_lt_one.trans_le hm
  let Q : ℝ := 2^(i j - b j)
  have hQ : 0 < Q := by unfold Q; positivity
  have hQhi : Q ≤ M j ^ (3/4 : ℝ) := BackwardMoments.moderate_offset_pow_le _ hm _
  have hindex : i j - b j = offset (M j) := by omega
  have hQlo : M j ^ (3/4 : ℝ) ≤ 2 * Q := by simpa only [Q, hindex] using offset_pow_ge hm
  have hpow : (M j ^ (3/4 : ℝ))^2 = M j ^ (3/2 : ℝ) := by
    rw [pow_two, ← Real.rpow_add hm', show (3/4 : ℝ) + 3/4 = 3/2 by norm_num]
  have hmid : M j ^ (-(1/2 : ℝ)) = M j / M j ^ (3/2 : ℝ) := by
    rw [show -(1/2 : ℝ) = 1 - 3/2 by norm_num, Real.rpow_sub hm', Real.rpow_one]
  have hhi := pow_le_pow_left₀ hQ.le hQhi 2
  have hlo := pow_le_pow_left₀ (Real.rpow_nonneg hm'.le _) hQlo 2
  rw [hpow] at hhi hlo
  rw [exp_neg_startTime, hmid]
  change M j / M j ^ (3/2 : ℝ) / 1446 ≤ P j / Q^2 ∧
    P j / Q^2 ≤ 4 * (M j / M j ^ (3/2 : ℝ))
  have hp : 0 < P j := zero_lt_one.trans_le (one_le_κ q hq _)
  constructor
  · rw [div_right_comm]
    exact (div_le_div_of_nonneg_right hi.2.1.le (Real.rpow_nonneg hm'.le _)).trans
      (div_le_div_of_nonneg_left hp.le (by positivity) hhi)
  · have hden := Real.rpow_pos_of_pos hm' (3/2 : ℝ)
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (sq_pos_of_pos hQ) hden).2
    calc
      _ ≤ M j * (2 * Q)^2 := mul_le_mul hi.2.2.1 hlo hden.le hm'.le
      _ = _ := by ring

include h in
theorem time_order_eventually : ∀ᶠ j in atTop, 0 ≤ S j ∧ S j < T j := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hdecay := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hM).const_mul 4
  have hdecay' : Tendsto (fun j => 4 * M j ^ (-(1/2 : ℝ))) atTop (𝓝 0) := by simpa using hdecay
  filter_upwards [hdecay'.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    start_survival_eventually q hq n h, hM.eventually_ge_atTop 1,
    (initialRadius_div_finalSide_tendsto q hq n h).eventually_lt_const
      (show (0 : ℝ) < 1/40 by norm_num), lastIndex_eventually q hq n h] with j hsmall hsurv hm hratio hi
  have hd : 0 < d j := by unfold mesh; positivity
  have hr : 0 < r j := by unfold initialRadius; positivity
  have hR : 0 < R j := by unfold finalSide; positivity
  constructor
  · have hexp := hsurv.2.trans_lt hsmall
    have hs := Real.exp_lt_exp.mp (hexp.trans_eq Real.exp_zero.symm)
    linarith
  · apply neg_lt_neg_iff.mp
    apply Real.exp_lt_exp.mp
    rw [exp_neg_endTime q hq n (zero_lt_one.trans_le hm), exp_neg_startTime_spatial]
    have hrq : (r j / R j)^2 ≤ (1 / 40 : ℝ)^2 :=
      pow_le_pow_left₀ (div_nonneg hr.le hR.le) hratio.le 2
    have hcoef : M j * (r j / R j)^2 < P j :=
      (mul_le_mul_of_nonneg_left hrq (zero_le_one.trans hm)).trans_lt (by
        have hpos : 0 < P j := zero_lt_one.trans_le (one_le_κ q hq _)
        have hlow : M j / 1446 < P j := hi.2.1
        linarith only [hlow, hm])
    calc
      _ = (M j * (r j / R j)^2) * (d j / r j)^2 := by field_simp
      _ < _ := mul_lt_mul_of_pos_right hcoef (by positivity)

include h in
theorem height_div_moderate_tendsto : Tendsto (fun j => (n j : ℝ) / M j) atTop (𝓝 0) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (height_logModerate_div_tendsto q hq n h)
  · filter_upwards [hM.eventually_ge_atTop 1] with j hj
    exact div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hj)
  · filter_upwards [hM.eventually_ge_atTop 1,
      (Real.tendsto_log_atTop.comp hM).eventually_ge_atTop 1] with j hj hl
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) hl)
      (zero_le_one.trans hj)

include h in
theorem endTime_div_moderate_tendsto : Tendsto (fun j => T j / M j) atTop (𝓝 0) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have htop := (height_div_moderate_tendsto q hq n h).const_mul (2 * Real.log 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun j => (2 * Real.log 2) * ((n j : ℝ) / M j)) atTop (𝓝 0) by
      simpa using htop)
  · filter_upwards [time_order_eventually q hq n h, hM.eventually_ge_atTop 1] with j hj hm
    exact div_nonneg (hj.1.trans hj.2.le) (zero_le_one.trans hm)
  · filter_upwards [hM.eventually_ge_atTop 1] with j hm
    have hd : 1 ≤ d j := one_le_pow₀ (by norm_num)
    have hR : 0 < R j := by unfold finalSide; positivity
    have hsqrt := Real.one_le_sqrt.mpr hm
    have hpos : 0 < endSpacing q hq n j / d j :=
      div_pos (div_pos hR (zero_lt_one.trans_le hsqrt)) (zero_lt_one.trans_le hd)
    have hle : endSpacing q hq n j / d j ≤ R j := by
      unfold endSpacing
      exact (div_le_self (div_nonneg hR.le (zero_le_one.trans hsqrt)) hd).trans
        (div_le_self hR.le hsqrt)
    have hl := Real.log_le_log hpos hle
    rw [finalSide, Real.log_pow] at hl
    unfold endTime
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hl]) (zero_le_one.trans hm)

include h in
theorem logSide_div_mesh_div_moderate_tendsto :
    Tendsto (fun j => Real.log (R j / d j) / M j) atTop (𝓝 0) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have htop := (height_div_moderate_tendsto q hq n h).const_mul (Real.log 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun j => Real.log 2 * ((n j : ℝ) / M j)) atTop (𝓝 0) by simpa using htop)
  · filter_upwards [lastIndex_eventually q hq n h, hM.eventually_ge_atTop 1] with j hi hm
    have hb : b j ≤ n j := (meshIndex_le (i j) (M j)).trans hi.1.le
    have hd : 0 < d j := by unfold mesh; positivity
    have hle : d j ≤ R j := pow_le_pow_right₀ (by norm_num) hb
    exact div_nonneg (Real.log_nonneg ((one_le_div hd).2 hle)) (zero_le_one.trans hm)
  · filter_upwards [hM.eventually_ge_atTop 1] with j hm
    have hd : 1 ≤ d j := one_le_pow₀ (by norm_num)
    have hR : 0 < R j := by unfold finalSide; positivity
    have hl := Real.log_le_log (div_pos hR (zero_lt_one.trans_le hd)) (div_le_self hR.le hd)
    rw [show R j = (2 : ℝ)^(n j) from rfl, Real.log_pow] at hl
    rw [← mul_div_assoc, mul_comm (Real.log 2)]
    exact div_le_div_of_nonneg_right hl (zero_le_one.trans hm)

include h in
theorem packing_div_moderate_tendsto : Tendsto (fun j => K j / M j) atTop atTop := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hratio := moderate_div_packing_tendsto q hq n h
  apply tendsto_atTop.mpr
  intro c
  let a := max 1 c
  have ha : 0 < a := zero_lt_one.trans_le (le_max_left 1 c)
  filter_upwards [hM.eventually_ge_atTop 1,
    hratio.eventually_le_const (inv_pos.mpr ha)] with j hm hj
  have hm₀ := zero_lt_one.trans_le hm
  have hk : 0 < K j := zero_lt_one.trans_le (one_le_κ q hq _)
  calc
    c ≤ a := le_max_right _ _
    _ ≤ K j / M j := by
      apply (le_div_iff₀ hm₀).2
      have hh := (div_le_iff₀ hk).mp hj
      exact (le_inv_mul_iff₀ ha).mp hh

include h in
theorem endTime_mul_weak_tendsto :
    Tendsto (fun j => T j * weak q hq n j) atTop (𝓝 0) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hh := (endTime_div_moderate_tendsto q hq n h).div_atTop hM
  refine hh.congr' (Eventually.of_forall fun j => ?_)
  change T j / M j / M j = T j * ((M j)^2)⁻¹
  rw [div_div, pow_two, div_eq_mul_inv]

include h in
theorem reciprocal_eventually {B : ℝ} (hB : 0 ≤ B)
    (hback : ArmCollisionSums.BackwardPackingBound q hq B) :
    ∀ᶠ j in atTop, (∑ v ∈ Finset.Icc (b j) (n j + 10), (κ q hq v)⁻¹) ≤
      1446 * 1446 * M j ^ (-(1/4 : ℝ)) + (n j : ℝ) / M j + (10240 * B) / M j := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [lastIndex_eventually q hq n h, hM.eventually_ge_atTop 1] with j hj hm
  have hw := BackwardMoments.reciprocal_budget_at_moderate_offset q hq hj.1 hm
    (show (0 : ℝ) < 1446 by norm_num) hB hback hj.2.1.le
    (fun l hl hk => (hj.2.2.2.1 l hl hk).le)
  change (∑ v ∈ Finset.Icc (b j) (n j + 10), (κ q hq v)⁻¹) ≤ _ at hw
  have hsub : ((n j - lastIndex q hq (n j) (M j) : ℕ) : ℝ) ≤ n j := by exact_mod_cast Nat.sub_le (n j) (i j)
  exact hw.trans (by
    have hd := div_le_div_of_nonneg_right hsub (zero_le_one.trans hm)
    linarith only [hd])

include h in
theorem reciprocal_mul_log_tendsto {B : ℝ} (hB : 0 ≤ B)
    (hback : ArmCollisionSums.BackwardPackingBound q hq B) :
    Tendsto (fun j => Real.log (M j) * ∑ v ∈ Finset.Icc (b j) (n j + 10), (κ q hq v)⁻¹)
      atTop (𝓝 0) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hquarter := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).tendsto_div_nhds_zero
  have hone := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have hterm₁ := (hquarter.comp hM).const_mul (1446 * 1446)
  have hterm₂ := height_logModerate_div_tendsto q hq n h
  have hterm₃ := (hone.comp hM).const_mul (10240 * B)
  have hzero : Tendsto (fun j => 1446 * 1446 * (Real.log (M j) / M j ^ (1/4 : ℝ)) +
      (n j : ℝ) * Real.log (M j) / M j + 10240 * B * (Real.log (M j) / M j)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.rpow_one] using (hterm₁.add hterm₂).add hterm₃
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
  · filter_upwards [hM.eventually_ge_atTop 1] with j hj
    exact mul_nonneg (Real.log_nonneg hj) (Finset.sum_nonneg fun v _ =>
      inv_nonneg.mpr (zero_le_one.trans (one_le_κ q hq v)))
  · filter_upwards [reciprocal_eventually q hq n h hB hback, hM.eventually_ge_atTop 1] with j hj hm
    refine (mul_le_mul_of_nonneg_left hj (Real.log_nonneg hm)).trans_eq ?_
    rw [Real.rpow_neg (zero_le_one.trans hm)]
    ring

end Sequence

end Lorentz.ScaleParameterBudget
