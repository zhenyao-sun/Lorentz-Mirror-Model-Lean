module

public import Lorentz.ScaleParameterEnergy
public import Lorentz.ExposureScale

@[expose] public section

namespace Lorentz.ScaleParameterBudget

open Filter
open scoped Topology

theorem packing_range_of_lastModerate (q : ℝ) (hq : 0 < q ∧ q < 1) {n i : ℕ} {M B : ℝ}
    (hm : 1 ≤ M) (hi : LastModerate q hq n M i) (hK : κ q hq n ≤ M^2)
    (hbest : ∀ v ≤ n, κ q hq v ≤ κ q hq n) (hB : 0 ≤ B)
    (hback : ArmCollisionSums.BackwardPackingBound q hq B)
    {v : ℕ} (hbv : meshIndex i M ≤ v) (hvn : v ≤ n + 10) :
    M ^ (1/4 : ℝ) ≤ (723 * 1446 + 1024 * B + 1) * κ q hq v ∧
      κ q hq v ≤ (B + 740353) * M^2 := by
  have hm₀ := zero_lt_one.trans_le hm
  have hκv := zero_lt_one.trans_le (one_le_κ q hq v)
  have hM₁ : M ^ (1/4 : ℝ) ≤ M := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm
      (show (1/4 : ℝ) ≤ 1 by norm_num)
  have hM₂ : M ^ (3/4 : ℝ) ≤ M := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm
      (show (3/4 : ℝ) ≤ 1 by norm_num)
  have hKn : M < κ q hq n := hi.2.2.2.1 n hi.1 le_rfl
  by_cases hv : v ≤ i
  · have hp : (2 : ℝ)^(i - v) ≤ M ^ (3/4 : ℝ) :=
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_left hbv i)).trans
        (BackwardMoments.moderate_offset_pow_le M hm i)
    have hforward := ForwardPacking.kappa_le_forward q hq hv
    have hMle : M ≤ (723 * 1446 * κ q hq v) * M ^ (3/4 : ℝ) := calc
      M ≤ 1446 * κ q hq i := by linarith [hi.2.1]
      _ ≤ 1446 * (723 * (2 : ℝ)^(i - v) * κ q hq v) :=
        mul_le_mul_of_nonneg_left hforward (by norm_num)
      _ = (723 * 1446 * κ q hq v) * 2^(i - v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    constructor
    · have hl : M ^ (1/4 : ℝ) ≤ 723 * 1446 * κ q hq v := by
        apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hm₀ (3/4 : ℝ))).mp
        rw [← Real.rpow_add hm₀, show (3/4 : ℝ) + 1/4 = 1 by norm_num, Real.rpow_one]
        simpa only [mul_comm (M ^ (3/4 : ℝ))] using hMle
      exact hl.trans (mul_le_mul_of_nonneg_right (by linarith) hκv.le)
    · calc
        _ ≤ B * (2 : ℝ)^(i - v) * κ q hq i := hback v i hv
        _ ≤ B * M * M := mul_le_mul (mul_le_mul_of_nonneg_left (hp.trans hM₂) hB)
          hi.2.2.1 (zero_le_one.trans (one_le_κ q hq i)) (by positivity)
        _ ≤ _ := by nlinarith only [sq_nonneg M]
  · by_cases hmid : v ≤ n
    · have hmκ := (hi.2.2.2.1 v (by omega) hmid).le
      exact ⟨hM₁.trans (hmκ.trans (le_mul_of_one_le_left hκv.le (by linarith))),
        ((hbest v hmid).trans hK).trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith))⟩
    · have hnv : n ≤ v := by omega
      have hp : (2 : ℝ)^(v - n) ≤ 1024 :=
        (pow_le_pow_right₀ (by norm_num) (show v - n ≤ 10 by omega)).trans (by norm_num)
      constructor
      · calc
          _ ≤ κ q hq n := hM₁.trans hKn.le
          _ ≤ B * (2 : ℝ)^(v - n) * κ q hq v := hback n v hnv
          _ ≤ _ := mul_le_mul_of_nonneg_right (by
            have hh := mul_le_mul_of_nonneg_left hp hB
            linarith only [hh]) hκv.le
      · calc
          κ q hq v ≤ 723 * (2 : ℝ)^(v - n) * κ q hq n := ForwardPacking.kappa_le_forward q hq hnv
          _ ≤ (723 * 1024) * M^2 := mul_le_mul
            (mul_le_mul_of_nonneg_left hp (by norm_num)) hK
            (zero_le_one.trans (one_le_κ q hq n)) (by norm_num)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

section Sequence

variable (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
local notation "K" => packing q hq n
local notation "M" => moderate q hq n
local notation "i" => selectedIndex q hq n
local notation "b" => selectedMeshIndex q hq n
local notation "R" => finalSide n
local notation "d" => mesh q hq n
local notation "S" => startTime q hq n
local notation "T" => endTime q hq n

variable (h : Tendsto (fun j => packing q hq n j / heightBudget (n j)) atTop atTop)

include h in
theorem packing_range_eventually (hbest : ∀ j v, v ≤ n j → κ q hq v ≤ K j)
    {B : ℝ} (hB : 0 ≤ B) (hback : ArmCollisionSums.BackwardPackingBound q hq B) :
    ∀ᶠ j in atTop, ∀ v, b j ≤ v → v ≤ n j + 10 →
      M j ^ (1/4 : ℝ) ≤ (723 * 1446 + 1024 * B + 1) * κ q hq v ∧
      κ q hq v ≤ (B + 740353) * (M j)^2 := by
  filter_upwards [lastIndex_eventually q hq n h,
    moderate_sq_eventually q hq n (packing_tendsto q hq n h)] with j hi hj v hv₁ hv₂
  exact packing_range_of_lastModerate q hq hj.2 hi hj.1 (hbest j) hB hback hv₁ hv₂

theorem lambda_mono (j : ℕ) : Monotone (lambda q hq n j) := by
  intro s t hst
  have hd : 0 ≤ d j := by unfold mesh; positivity
  unfold lambda Exposure.scale
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hd

theorem alpha_proximity_le {j a : ℕ} (hm : 1 ≤ M j) {s : ℝ} (hs : S j ≤ s)
    (hmatch : lambda q hq n j s * Real.sqrt (κ q hq a) ≤ (2 : ℝ)^a) :
    alpha q hq n j * proximity q hq n j s ≤ (2 : ℝ)^a * M j ^ (-(1/10 : ℝ)) := by
  have hm₀ := zero_lt_one.trans_le hm
  have hl : 0 ≤ lambda q hq n j s := by unfold lambda Exposure.scale mesh; positivity
  have ha := alpha_nonneg q hq n j
  have hgs : proximity q hq n j s ≤ lambda q hq n j s * alpha q hq n j := by
    change max (lambda q hq n j (S j) * alpha q hq n j) (lambda q hq n j s / M j) ≤ _
    apply max_le
    · exact mul_le_mul_of_nonneg_right (lambda_mono q hq n j hs) ha
    · have hinv : (M j)⁻¹ ≤ alpha q hq n j := by
        rw [← Real.rpow_neg_one, alpha]
        exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv hl
  have hLambda := (le_mul_of_one_le_right hl (Real.one_le_sqrt.mpr (one_le_κ q hq a))).trans hmatch
  calc
    _ ≤ alpha q hq n j * (lambda q hq n j s * alpha q hq n j) :=
      mul_le_mul_of_nonneg_left hgs ha
    _ = lambda q hq n j s * M j ^ (-(1/10 : ℝ)) := by
      unfold alpha
      rw [mul_left_comm, ← Real.rpow_add hm₀,
        show -(1/20 : ℝ) + -(1/20) = -(1/10) by norm_num]
    _ ≤ _ := mul_le_mul_of_nonneg_right hLambda (Real.rpow_nonneg hm₀.le _)

include h in
theorem matchedScale_eventually (hbest : ∀ j v, v ≤ n j → κ q hq v ≤ K j)
    {B : ℝ} (hB : 0 ≤ B) (hback : ArmCollisionSums.BackwardPackingBound q hq B) :
    ∀ᶠ j in atTop, ∀ s, S j ≤ s → blockSide q hq n j s / M j ≤ R j →
      ∃ a, i j ≤ a ∧ a ≤ n j ∧
        lambda q hq n j s * Real.sqrt (κ q hq a) ≤ (2 : ℝ)^a ∧
        (2 : ℝ)^a ≤ (max 1 (2 * Real.sqrt (2 * B))) * (M j * lambda q hq n j s) ∧
        alpha q hq n j * proximity q hq n j s ≤ (2 : ℝ)^a * M j ^ (-(1/10 : ℝ)) := by
  filter_upwards [lastIndex_eventually q hq n h,
    moderate_sq_eventually q hq n (packing_tendsto q hq n h)] with j hi hj s hs hwire
  have hm := zero_lt_one.trans_le hj.2
  have hlam : 0 ≤ lambda q hq n j s := by unfold lambda Exposure.scale mesh; positivity
  have hblock : lambda q hq n j s * (M j)^5 ≤ R j := by
    unfold blockSide at hwire
    have he : (M j)^6 * lambda q hq n j s / M j = lambda q hq n j s * (M j)^5 := by
      field_simp
    exact he ▸ hwire
  obtain ⟨a, hia, han, ha, hmin⟩ :=
    Exposure.exists_minimal_matchedScale q hq hi.1.le hj.2 hlam hj.1 hblock
  have hbase : (2 : ℝ)^(i j) ≤ 1 * (lambda q hq n j s * Real.sqrt (κ q hq (i j))) := by
    have hp : 0 < Real.sqrt (κ q hq (i j)) := Real.sqrt_pos.mpr
      (zero_lt_one.trans_le (one_le_κ q hq _))
    have hinit := lambda_mono q hq n j hs
    rw [lambda_start, startSpacing, initialRadius] at hinit
    simpa only [one_mul] using (div_le_iff₀ hp).mp hinit
  have hnext (v : ℕ) : κ q hq v ≤ (2 * B) * κ q hq (v + 1) := by
    have hh := hback v (v+1) (Nat.le_succ _)
    simp only [Nat.add_sub_cancel_left, pow_one] at hh
    simpa only [mul_comm B 2] using hh
  obtain ⟨hl, hu⟩ := Exposure.matchedScale_bounds q hq hlam (by positivity : 0 ≤ 2 * B)
    hia ha hmin hbase hnext
  have hroot : Real.sqrt (κ q hq a) ≤ M j := by
    have hh := Real.sqrt_le_sqrt ((hbest j a han).trans hj.1)
    rwa [Real.sqrt_sq hm.le] at hh
  refine ⟨a, hia, han, hl, hu.trans ?_, alpha_proximity_le q hq n hj.2 hs hl⟩
  rw [mul_comm (M j)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot hlam)
    (zero_le_one.trans (le_max_left _ _))

include h in
theorem exposureCrowdingTerm_tendsto :
    Tendsto (fun j => M j ^ (-(1/10 : ℝ)) + T j * weak q hq n j) atTop (𝓝 0) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hpow := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/10 by norm_num)).comp hM
  simpa only [Function.comp_def, add_zero] using hpow.add (endTime_mul_weak_tendsto q hq n h)

include h in
theorem wireScale_floor_eventually {C : ℝ} (hC : 0 < C) :
    ∀ᶠ j in atTop, ∀ s t, 0 < t → t ≤ C * M j * lambda q hq n j s →
      let N := ⌊blockSide q hq n j s / (20 * M j * t)⌋₊
      4 ≤ N ∧ (M j)^4 / (40 * C) ≤ (N : ℝ) ∧
        20 * (N : ℝ) * t ≤ blockSide q hq n j s / M j := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hpow : Tendsto (fun j => (M j)^4) atTop atTop := by
    have hp := (tendsto_rpow_atTop (show (0 : ℝ) < 4 by norm_num)).comp hM
    refine hp.congr' (Eventually.of_forall fun j => ?_)
    change (M j)^(4 : ℝ) = (M j)^(4 : ℕ)
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  filter_upwards [hM.eventually_ge_atTop 1, hpow.eventually_ge_atTop (8 * (20 * C))]
    with j hm hp s t ht htop
  have hlam : 0 < lambda q hq n j s := by unfold lambda Exposure.scale mesh; positivity
  exact Exposure.wireScale_floor_bounds (zero_lt_one.trans_le hm) hlam ht hC htop
    ((le_div_iff₀ (by positivity : 0 < 20 * C)).2 hp)

end Sequence

end Lorentz.ScaleParameterBudget
