module

public import Lorentz.ExposureWireTail
public import Lorentz.ScaleParameterExposure

@[expose] public section

namespace Lorentz.ScaleParameterBudget

open Filter
open scoped Topology

section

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
/-- The two-sided matching comparison holds throughout the nontrivial
wire-diameter range, including a fixed multiple of the final radius. -/
theorem matchedScale_wire_eventually {B W : ℝ} (hB : 0 ≤ B) (_hW : 0 ≤ W)
    (hback : ArmCollisionSums.BackwardPackingBound q hq B) :
    ∀ᶠ j in atTop, ∀ s, S j ≤ s → blockSide q hq n j s / M j ≤ W * R j →
      ∃ a, i j ≤ a ∧ a ≤ n j ∧
        lambda q hq n j s * Real.sqrt (κ q hq a) ≤ (2 : ℝ)^a ∧
        (2 : ℝ)^a ≤ max 1 (2 * Real.sqrt (2*B)) * (lambda q hq n j s * Real.sqrt (κ q hq a)) := by
  have htM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hpM : Tendsto (fun j ↦ (M j)^4) atTop atTop := by
    have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 4 by norm_num)).comp htM
    refine ht.congr' (Eventually.of_forall fun j ↦ ?_)
    change (M j) ^ (4 : ℝ) = (M j) ^ (4 : ℕ)
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  filter_upwards [lastIndex_eventually q hq n h,
    moderate_sq_eventually q hq n (packing_tendsto q hq n h), hpM.eventually_ge_atTop W] with j hi hj hWlarge s hs hw
  have hm := zero_lt_one.trans_le hj.2
  have hl : 0 ≤ lambda q hq n j s := by unfold lambda Exposure.scale mesh; positivity
  have hblock : lambda q hq n j s * (M j)^5 ≤ W * R j := by
    unfold blockSide at hw
    have he : (M j)^6 * lambda q hq n j s / M j = lambda q hq n j s * (M j)^5 := by
      field_simp
    exact he ▸ hw
  have hlast : lambda q hq n j s ≤ (2 : ℝ)^(n j) / Real.sqrt (κ q hq (n j)) := by
    have hroot : Real.sqrt (κ q hq (n j)) ≤ M j := by
      have hh := Real.sqrt_le_sqrt hj.1
      rwa [Real.sqrt_sq hm.le] at hh
    apply (le_div_iff₀ (Real.sqrt_pos_of_pos (zero_lt_one.trans_le (one_le_κ q hq (n j))))).mpr
    change _ ≤ R j
    refine (mul_le_mul_of_nonneg_left hroot hl).trans ?_
    have hscaled : (lambda q hq n j s * M j) * (M j)^4 ≤ R j * (M j)^4 := calc
      _ = lambda q hq n j s * (M j)^5 := by ring
      _ ≤ W * R j := hblock
      _ = R j * W := mul_comm _ _
      _ ≤ R j * (M j)^4 := mul_le_mul_of_nonneg_left hWlarge (by dsimp [finalSide]; positivity)
    exact (mul_le_mul_iff_left₀ (pow_pos hm 4)).mp hscaled
  obtain ⟨a, hia, han, ha, hmin⟩ :=
    Exposure.exists_minimal_matchedScale_of_terminal q hq hi.1.le (lambda q hq n j s) hlast
  have hbase : (2 : ℝ)^(i j) ≤ 1 * (lambda q hq n j s * Real.sqrt (κ q hq (i j))) := by
    have hp : 0 < Real.sqrt (κ q hq (i j)) :=
      Real.sqrt_pos_of_pos (zero_lt_one.trans_le (one_le_κ q hq _))
    have hinit := lambda_mono q hq n j hs
    rw [lambda_start, startSpacing, initialRadius] at hinit
    simpa only [one_mul] using (div_le_iff₀ hp).mp hinit
  have hnext (v : ℕ) : κ q hq v ≤ (2*B) * κ q hq (v+1) := by
    simpa only [Nat.add_sub_cancel_left, pow_one, mul_comm B 2] using hback v (v+1) (Nat.le_succ v)
  exact ⟨a,hia,han,Exposure.matchedScale_bounds q hq hl (by positivity) hia ha hmin hbase hnext⟩

include h in
/-- The endpoint-cover size is subexponential even on the quadratic
moderate-scale exponent used by the wire tail. -/
theorem wireCover_mesh_bound_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ j in atTop, ∀ r : ℕ, 8*2^(b j) ≤ r →
      (((2 * (((2^(n j) : ℕ) + 1) / (r / 8 + 1) + 1) + 1)^2 : ℕ) : ℝ) ≤
        Real.exp (c * (M j)^2) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hlog := logSide_div_mesh_div_moderate_tendsto q hq n h
  have hlarge := hM.eventually_ge_atTop (max 1 ((2 + 2 * Real.log 7) / c))
  filter_upwards [hlarge, lastIndex_eventually q hq n h,
    (tendsto_order.mp hlog).2 1 (by norm_num)] with j hMj hi hLog r hr
  have hm : 1 ≤ M j := (le_max_left _ _).trans hMj
  have hbm : b j ≤ n j := (meshIndex_le (i j) (M j)).trans hi.1.le
  have hR : 1 ≤ R j / d j := by
    apply (le_div_iff₀ (by dsimp [mesh]; positivity)).mpr
    rw [one_mul]
    exact pow_le_pow_right₀ (by norm_num) hbm
  have hsmall := Exposure.wireCover_count_le_side_mesh (2^(n j)) r (2^(b j)) (by positivity) hr
  have hsmall' : _ ≤ (2 * (R j / d j) + 5)^2 := hsmall.trans_eq (by
    simp only [finalSide, mesh, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc])
  have hlogM : Real.log (R j / d j) ≤ M j := by
    have hp := (div_lt_iff₀ (zero_lt_one.trans_le hm)).mp hLog
    simpa using hp.le
  have hpoly : (2 * (R j / d j) + 5)^2 ≤ (7 * (R j / d j))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hR]) _
  refine (hsmall'.trans hpoly).trans ?_
  have hex : (7 * (R j / d j))^2 = Real.exp ((2 : ℝ) * Real.log (7 * (R j / d j))) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [hex]
  apply Real.exp_le_exp.mpr
  rw [Real.log_mul (by norm_num : (7 : ℝ) ≠ 0) (by positivity : R j / d j ≠ 0)]
  have hlarge' := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hMj)
  have hlog7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have hprod := mul_le_mul_of_nonneg_right hlarge' (zero_le_one.trans hm)
  nlinarith only [hlogM, hprod, mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlog7)]

/-- The local count and thinning budgets for the physical wire estimate
at the corresponding exposure scale. -/
structure WireScalarBudget (j : ℕ) (s : ℝ) (a N : ℕ)
    (Cpack U β Kseed Kcell δ τ : ℝ) (Nmin : ℕ) : Prop where
  meshIndex : 10 ≤ b j
  meshPacking : Kseed ≤ κ q hq (b j)
  moderate_pos : 0 < M j
  start_nonneg : 0 ≤ S j
  time_order : S j ≤ s
  scale_sep : 200 ≤ (2 : ℕ)^(a - b j)
  index_sep : b j + 5 ≤ a
  cellPacking : Kcell ≤ κ q hq a
  cellPacking_upper : κ q hq a ≤ Cpack * (M j)^2
  coverDepth : Nmin ≤ N
  coverDepth_lower : β^2 * (M j)^4 ≤ (N : ℝ)
  span : 20 * ((N * (2 : ℕ)^a : ℕ) : ℝ) ≤ blockSide q hq n j s / M j
  alpha_bounds : 0 ≤ alpha q hq n j ∧ alpha q hq n j ≤ 1/4
  proximity_le : proximity q hq n j s ≤ (2 : ℝ)^a
  anchor_margin : 3 * d j + 2 + alpha q hq n j * proximity q hq n j s <
    (((8 * (2 : ℕ)^a : ℕ) : ℝ) + 1/2) / 2
  short_le : alpha q hq n j * proximity q hq n j s ≤ (2 : ℝ)^(a+5)
  intensity_lower : κ q hq a ≤ Real.exp (-s) * ((2 : ℝ)^a / d j)^2
  intensity_upper : Real.exp (-s) * ((2 : ℝ)^a / d j)^2 ≤ U * κ q hq a
  reciprocal : (∑ v ∈ Finset.Ico (b j+10) (a+5), (κ q hq v)⁻¹) ≤ δ
  crowding : 9 * alpha q hq n j ^ 2 + 9 * Real.exp 1 * (⌈s-S j⌉₊ + 1 : ℕ) / (M j)^2 ≤ τ
  cover_size : (((2 * (((2^(n j) : ℕ) + 1) / (N * 2^a / 8 + 1) + 1) + 1)^2 : ℕ) : ℝ) ≤
    Real.exp ((Real.log 2 / 32) * β * (M j)^2 / 4)

include h in
theorem wireScalarBudget_eventually (hbest : ∀ j v, v ≤ n j → κ q hq v ≤ K j)
    {B W : ℝ} (hB : 0 ≤ B) (hW : 0 ≤ W) (hback : ArmCollisionSums.BackwardPackingBound q hq B)
    {Kseed Kcell δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (Nmin : ℕ) :
    let C := max 1 (2 * Real.sqrt (2*B))
    let β := (Real.sqrt (40 * C))⁻¹
    ∀ᶠ j in atTop, ∀ s, S j ≤ s → s ≤ T j → blockSide q hq n j s / M j ≤ W * R j →
      ∃ a ≤ n j, ∃ N, WireScalarBudget q hq n j s a N (B + 740353) (C^2) β Kseed Kcell δ τ Nmin := by
  dsimp only
  let C := max 1 (2 * Real.sqrt (2*B))
  let β := (Real.sqrt (40*C))⁻¹
  let P := 723 * 1446 + 1024 * B + 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hβ : 0 < β := inv_pos.mpr (Real.sqrt_pos_of_pos (by positivity))
  have hβsq : β^2 = (40*C)⁻¹ := by
    dsimp [β]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hcCover : 0 < (Real.log 2 / 32) * β / 4 := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    positivity
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hPow (p : ℝ) (hp : 0 < p) : Tendsto (fun j ↦ M j ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).comp hM
  have hPow4 : Tendsto (fun j ↦ (M j)^4) atTop atTop := by
    refine (hPow 4 (by norm_num)).congr' (Eventually.of_forall fun j ↦ ?_)
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hAlpha : Tendsto (alpha q hq n) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/20 by norm_num)).comp hM
  have hCrowd : Tendsto (fun j ↦ 9 * (alpha q hq n j)^2 +
      9 * Real.exp 1 * ((T j) * weak q hq n j + 2 * weak q hq n j)) atTop (𝓝 0) := by
    have hweak : Tendsto (weak q hq n) atTop (𝓝 0) := by
      have hh := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (hPow 2 (by norm_num))
      refine hh.congr' (Eventually.of_forall fun j ↦ ?_)
      change 1 / ((M j) ^ (2 : ℝ)) = ((M j)^2)⁻¹
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    simpa only [zero_pow (show (2 : ℕ) ≠ 0 by decide), mul_zero, add_zero] using
      ((hAlpha.pow 2).const_mul 9).add
        (((endTime_mul_weak_tendsto q hq n h).add (hweak.const_mul 2)).const_mul (9 * Real.exp 1))
  have hRec := reciprocal_mul_log_tendsto q hq n h hB hback
  filter_upwards [matchedScale_wire_eventually q hq n h hB hW hback,
    wireScale_floor_eventually q hq n h hC, wireCover_mesh_bound_eventually q hq n h hcCover,
    meshIndex_offset_eventually q hq n h,
    (mesh_tendsto q hq n h).eventually_ge_atTop ((2 : ℝ)^10),
    packing_range_eventually q hq n h hbest hB hback,
    time_order_eventually q hq n h,
    moderate_sq_eventually q hq n (packing_tendsto q hq n h),
    (hPow (1/4) (by norm_num)).eventually_ge_atTop (P * max Kseed Kcell + 1),
    (hPow (3/4) (by norm_num)).eventually_ge_atTop 400,
    hPow4.eventually_ge_atTop ((Nmin : ℝ) * (40*C)),
    hM.eventually_ge_atTop (Real.exp 1),
    (tendsto_order.mp hAlpha).2 (1/4) (by norm_num),
    (tendsto_order.mp hCrowd).2 τ hτ, (tendsto_order.mp hRec).2 δ hδ]
    with j hMatch hFloor hCover hOffset hMesh hPacking hTimes hModerate hLow hSep hNmin hLog hα hCrowdJ hRecJ
      s hs hst hspan
  obtain ⟨a, hia, han, hlo, hup⟩ := hMatch s hs hspan
  have hba : b j ≤ a := (meshIndex_le (i j) (M j)).trans hia
  have hb : 10 ≤ b j := by
    by_contra! hf
    exact (not_lt_of_ge hMesh) (pow_lt_pow_right₀ (by norm_num) hf)
  have hMpos := zero_lt_one.trans_le hModerate.2
  have hαnon := alpha_nonneg q hq n j
  have hlad : 0 ≤ lambda q hq n j s := by unfold lambda Exposure.scale mesh; positivity
  have hroot : Real.sqrt (κ q hq a) ≤ M j := by
    simpa only [Real.sqrt_sq hMpos.le] using Real.sqrt_le_sqrt ((hbest j a han).trans hModerate.1)
  have htop : (2 : ℝ)^a ≤ C * (M j * lambda q hq n j s) := by
    refine hup.trans ?_
    rw [mul_comm (M j)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot hlad) hC.le
  let N := ⌊blockSide q hq n j s / (20 * M j * (2 : ℝ)^a)⌋₊
  obtain ⟨hN, hNM, hspanN⟩ := hFloor s ((2 : ℝ)^a) (by positivity) (by
    simpa only [mul_assoc] using htop)
  change 4 ≤ N at hN
  change (M j)^4 / (40 * C) ≤ (N : ℝ) at hNM
  change 20 * (N : ℝ) * (2 : ℝ)^a ≤ _ at hspanN
  have hN' : Nmin ≤ N := by
    have hn : (Nmin : ℝ) ≤ (N : ℝ) :=
      ((le_div_iff₀ (by positivity : 0 < 40*C)).mpr hNmin).trans hNM
    exact_mod_cast hn
  have hNβ : β^2 * (M j)^4 ≤ (N : ℝ) := by
    rwa [hβsq, mul_comm, ← div_eq_mul_inv]
  have hsepR : (200 : ℝ) ≤ (2 : ℝ)^(a-b j) := by
    have hh := hSep.trans (offset_pow_ge hModerate.2)
    have ho : offset (M j) ≤ a-b j := by omega
    have hp : (2 : ℝ)^offset (M j) ≤ (2 : ℝ)^(a-b j) :=
      pow_le_pow_right₀ (by norm_num) ho
    linarith only [hh, hp]
  have hsepN : 200 ≤ (2 : ℕ)^(a-b j) := by exact_mod_cast hsepR
  have hIndex : b j+5 ≤ a := by
    by_contra! hf
    have hp : (2 : ℕ)^(a-b j) ≤ 2^4 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hPackingLow (v : ℕ) (hvb : b j ≤ v) (hvn : v ≤ n j+10) :
      max Kseed Kcell ≤ κ q hq v := by
    have hl := hLow.trans (hPacking v hvb hvn).1
    by_contra! hf
    have hp := mul_le_mul_of_nonneg_left hf.le hP
    linarith only [hl, hp]
  have hG : proximity q hq n j s ≤ (2 : ℝ)^a := by
    have hL := (le_mul_of_one_le_right hlad (Real.one_le_sqrt.mpr (one_le_κ q hq a))).trans hlo
    change max (lambda q hq n j (S j) * alpha q hq n j) (lambda q hq n j s / M j) ≤ _
    apply max_le
    · exact ((mul_le_of_le_one_right (by unfold lambda Exposure.scale mesh; positivity)
        (hα.le.trans (by norm_num))).trans (lambda_mono q hq n j hs)).trans hL
    · exact (div_le_self hlad hModerate.2).trans hL
  have hShort := (mul_le_mul_of_nonneg_left hG hαnon).trans
    (mul_le_of_le_one_left (by positivity : 0 ≤ (2 : ℝ)^a) (hα.le.trans (by norm_num)))
  have hI := Exposure.lifetimeIntensity_of_matchedScale
    (zero_le_one.trans (one_le_κ q hq a)) (by unfold mesh; positivity : 0 < d j) hlo hup
  have hMeshA : 2 * d j ≤ (2 : ℝ)^a := by
    have hh : (2 : ℝ)^(b j + 1) ≤ (2 : ℝ)^a :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    simpa only [mesh, pow_succ, mul_comm ((2 : ℝ)^(b j)) 2] using hh
  have hLog' : 1 ≤ Real.log (M j) := by
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos 1) hLog
  have hRec' : (∑ v ∈ Finset.Ico (b j+10) (a+5), (κ q hq v)⁻¹) ≤ δ := by
    let f := fun v ↦ (κ q hq v)⁻¹
    have hf (v : ℕ) : 0 ≤ f v := inv_nonneg.mpr (zero_le_one.trans (one_le_κ q hq v))
    have hsum : (Finset.Ico (b j+10) (a+5)) ⊆ Finset.Icc (b j) (n j+10) := by
      intro v hv
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hv ⊢
      omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsum (fun x _ _ ↦ hf x)).trans ?_
    exact (le_mul_of_one_le_left (Finset.sum_nonneg fun v _ ↦ hf v) hLog').trans hRecJ.le
  have hSpan' : 20 * ((N * (2 : ℕ)^a : ℕ) : ℝ) ≤ blockSide q hq n j s / M j := by
    push_cast
    exact hspanN.trans_eq' (by ring)
  refine ⟨a, han, N, hb, (le_max_left _ _).trans (hPackingLow _ le_rfl (by omega)), hMpos,
    hTimes.1, hs, hsepN, hIndex, (le_max_right _ _).trans (hPackingLow _ hba (by omega)),
    (hPacking a hba (by omega)).2, hN', hNβ, hSpan', ⟨hαnon, hα.le⟩, hG, ?_, ?_, hI.1, hI.2, hRec', ?_, ?_⟩
  · push_cast
    have hsmall : 2 ≤ (2 : ℝ)^a / 2 := by
      have hh : (2 : ℝ)^2 ≤ (2 : ℝ)^a := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hh
      linarith only [hh]
    linarith only [hShort, hMeshA, hsmall]
  · exact hShort.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · have hceil := Nat.ceil_lt_add_one (sub_nonneg.mpr hs)
    have hceil' : ((⌈s-S j⌉₊ + 1 : ℕ) : ℝ) ≤ T j + 2 := by
      push_cast
      linarith only [hceil, hTimes.1, hst]
    refine (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hceil'
      (by positivity : 0 ≤ 9 * Real.exp 1)) (by positivity : 0 ≤ (M j)^2)) _).trans ?_
    refine le_trans ?_ hCrowdJ.le
    unfold weak
    rw [div_eq_mul_inv]
    ring_nf
    exact le_rfl
  · have hEnough : 8 * 2^(b j) ≤ N * 2^a := by
      have hpow : (2 : ℕ)^(b j+1) ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at hpow
      simpa only [mul_assoc, ← Nat.mul_assoc 4, show 4*2 = 8 by decide,
        mul_comm (2^(b j)) 2] using (Nat.mul_le_mul hN hpow)
    refine (hCover _ hEnough).trans_eq ?_
    congr 1
    ring

end

end Lorentz.ScaleParameterBudget
