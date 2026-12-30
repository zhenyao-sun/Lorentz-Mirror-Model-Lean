module

public import Lorentz.Transport.InitialWireTransfer

@[expose] public section

namespace Lorentz.Transport

open Classical Exposure ScaleParameterBudget ArmCollisionSums Filter MeasureTheory
open scoped Topology

/-- The endpoint-cover prefactor in the dimensions of the physical
energy cut and the specified diameter threshold. -/
theorem wireCover_card_le_diameterRatio (origin : Vertex) (R r : ℕ) (hr : 0 < r) :
    ((wireCoverCenters origin R r).card : ℝ) ≤
      102400 * (1 + (2 * (R : ℝ) + 1) / (20 * (r : ℝ)))^2 := by
  let p := r/8+1
  let J := (R+1)/p
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hp : (r : ℝ) ≤ 8*(p : ℝ) := by
    exact_mod_cast (show r ≤ 8*p by dsimp [p]; omega)
  have hd := Nat.div_mul_le_self (R+1) p
  have hJ : (J : ℝ)*(p : ℝ) ≤ (R : ℝ)+1 := by exact_mod_cast hd
  have hJ' : (J : ℝ) ≤ (8*((R : ℝ)+1))/(r : ℝ) := by
    apply (le_div_iff₀ hr').mpr
    have hh := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
    linarith only [hJ, hh]
  have he : 2*(J : ℝ)+3 ≤ 320*(1+(2*(R : ℝ)+1)/(20*(r : ℝ))) := by
    have hR : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
    have hh : (R : ℝ)+1 ≤ 2*(R : ℝ)+1 := by linarith only [hR]
    have hi := div_le_div_of_nonneg_right hh hr'.le
    rw [mul_div_assoc] at hJ'
    have heq : 320 * (1 + (2 * (R : ℝ) + 1) / (20 * (r : ℝ))) =
        320 + 16 * ((2 * (R : ℝ)+1)/(r : ℝ)) := by field_simp <;> ring
    rw [heq]
    linarith only [hJ', hi]
  calc
    _ ≤ (((2*(J+1)+1)^2 : ℕ) : ℝ) := by exact_mod_cast card_wireCoverCenters_le origin R r
    _ = (2*(J : ℝ)+3)^2 := by push_cast; ring
    _ ≤ (320*(1+(2*(R : ℝ)+1)/(20*(r : ℝ))))^2 := pow_le_pow_left₀ (by positivity) he 2
    _ = _ := by ring

/-- At depth `N*t/2` the packing windows at half the matched scale have
only quadratically many entries in `N`, independent of the mesh. -/
theorem boundedDepth_packingCover_card (origin : Vertex) (N u : ℕ) :
    (wireCoverCenters origin (N * 2^(u+1)) (8*(2^u-1))).card ≤ (4*N+5)^2 := by
  have hp : 0 < (2 : ℕ)^u := by positivity
  refine (card_wireCoverCenters_le _ _ _).trans ?_
  rw [show 8 * (2^u-1) / 8 + 1 = (2 : ℕ)^u by omega]
  have hdiv : (N*2^(u+1)+1) / 2^u ≤ 2*N+1 := by
    have htop : (N*2^(u+1)+1) / 2^u < 2*N+2 := by
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      rw [pow_succ]
      nlinarith only [hp]
    omega
  exact Nat.pow_le_pow_left (by omega) _

/-- Converting the entrance iteration exponent at depth `4*2^l`
preserves an exponential in the square root of the dyadic bin. -/
theorem dyadicEntrance_decay (l : ℕ) :
    ((4 * (2 : ℕ)^l : ℕ) : ℝ)^3 *
      (1/2 : ℝ)^((Nat.sqrt (4 * (2 : ℕ)^l) + 1)/16) ≤
      (1440 / (Real.log 2 / 32)^6) *
        (((2 : ℝ)^l)^3 * Real.exp (-(Real.log 2/16) * Real.sqrt ((2 : ℝ)^l))) := by
  let N := 4 * (2 : ℕ)^l
  have hEq : Real.sqrt (N : ℝ) = 2 * Real.sqrt ((2 : ℝ)^l) := by
    dsimp [N]
    push_cast
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show Real.sqrt 4 = 2 by norm_num]
  have h := entrance_polynomial_decay N
  dsimp only at h
  rw [hEq, show -(Real.log 2/32) * (2 * Real.sqrt ((2 : ℝ)^l)) =
    -(Real.log 2/16) * Real.sqrt ((2 : ℝ)^l) by ring] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (one_le_pow₀ (by norm_num)))

section Scales

variable (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
local notation "K" => packing q hq n
local notation "M" => moderate q hq n
local notation "i" => selectedIndex q hq n
local notation "b" => selectedMeshIndex q hq n
local notation "S" => startTime q hq n
local notation "d" => mesh q hq n
local notation "r" => initialRadius q hq n

/-- The fixed start time supplies the same cell-test budgets at every
depth. Its thinning intensity is exactly the packing mean at the
initial matching index. -/
structure InitialWireBudget (j : ℕ) (Kseed Kcell δ τ : ℝ) : Prop where
  meshIndex : 10 ≤ b j
  meshPacking : Kseed ≤ κ q hq (b j)
  cellPacking : Kcell ≤ κ q hq (i j)
  indexSep : b j+5 ≤ i j
  scaleSep : 200 ≤ (2 : ℕ)^(i j-b j)
  indexLe : i j ≤ n j
  moderate : 1 ≤ M j
  initialPacking : κ q hq (i j) ≤ M j
  start_nonneg : 0 ≤ S j
  alpha_bounds : 0 ≤ alpha q hq n j ∧ alpha q hq n j ≤ 1/4
  proximity_le : proximity q hq n j (S j) ≤ r j
  margin : 3 * d j + 2 + alpha q hq n j * proximity q hq n j (S j) <
    (((8*(2 : ℕ)^(i j) : ℕ) : ℝ) + 1/2) / 2
  short_le : alpha q hq n j * proximity q hq n j (S j) ≤ (2 : ℝ)^(i j+5)
  reciprocal : (∑ v ∈ Finset.Ico (b j+10) (i j+5), (κ q hq v)⁻¹) ≤ δ
  crowding : 9 * alpha q hq n j ^ 2 + 9 * Real.exp 1 / (M j)^2 ≤ τ

set_option maxHeartbeats 500000 in
theorem initialWireBudget_eventually
    (h : Tendsto (fun j => K j / heightBudget (n j)) atTop atTop)
    (hbest : ∀ j v, v ≤ n j → κ q hq v ≤ K j)
    {B Kseed Kcell δ τ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hτ : 0 < τ)
    (hback : BackwardPackingBound q hq B) :
    ∀ᶠ j in atTop, InitialWireBudget q hq n j Kseed Kcell δ τ := by
  let P := 723 * 1446 + 1024 * B + 1
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hPow (p : ℝ) (hp : 0 < p) : Tendsto (fun j ↦ M j ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).comp hM
  have hAlpha : Tendsto (alpha q hq n) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/20 by norm_num)).comp hM
  have hCrowd : Tendsto (fun j ↦ 9 * (alpha q hq n j)^2 +
      9 * Real.exp 1 / (M j)^2) atTop (𝓝 0) := by
    have hweak : Tendsto (fun j ↦ 9 * Real.exp 1 / (M j)^2) atTop (𝓝 0) := by
      have hh := (tendsto_const_nhds (x := (9 * Real.exp 1 : ℝ))).div_atTop (hPow 2 (by norm_num))
      refine hh.congr' (Eventually.of_forall fun j ↦ ?_)
      change 9 * Real.exp 1 / ((M j) ^ (2 : ℝ)) = _
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simpa only [zero_pow (show (2 : ℕ) ≠ 0 by decide), mul_zero, add_zero] using
      ((hAlpha.pow 2).const_mul 9).add hweak
  have hRec := reciprocal_mul_log_tendsto q hq n h hB hback
  filter_upwards [lastIndex_eventually q hq n h, meshIndex_offset_eventually q hq n h,
    (mesh_tendsto q hq n h).eventually_ge_atTop ((2 : ℝ)^10),
    packing_range_eventually q hq n h hbest hB hback, time_order_eventually q hq n h,
    hM.eventually_ge_atTop 1, (hPow (1/4) (by norm_num)).eventually_ge_atTop (P * max Kseed Kcell + 1),
    (hPow (3/4) (by norm_num)).eventually_ge_atTop 400, hM.eventually_ge_atTop (Real.exp 1),
    (tendsto_order.mp hAlpha).2 (1/4) (by norm_num),
    (tendsto_order.mp hCrowd).2 τ hτ, (tendsto_order.mp hRec).2 δ hδ]
    with j hLast hOffset hMesh hPacking hTimes hMod hLow hSep hLog hα hCrowdJ hRecJ
  have hbi : b j ≤ i j := meshIndex_le _ _
  have hin : i j ≤ n j := hLast.1.le
  have hb : 10 ≤ b j := by
    by_contra! hf
    exact (not_lt_of_ge hMesh) (pow_lt_pow_right₀ (by norm_num) hf)
  have hαnon := alpha_nonneg q hq n j
  have hsepR : (200 : ℝ) ≤ (2 : ℝ)^(i j-b j) := by
    have hh := hSep.trans (offset_pow_ge hMod)
    have ho : offset (M j) ≤ i j-b j := by omega
    have hp : (2 : ℝ)^offset (M j) ≤ (2 : ℝ)^(i j-b j) :=
      pow_le_pow_right₀ (by norm_num) ho
    linarith only [hh, hp]
  have hsepN : 200 ≤ (2 : ℕ)^(i j-b j) := by exact_mod_cast hsepR
  have hIndex : b j+5 ≤ i j := by
    by_contra! hf
    have hp : (2 : ℕ)^(i j-b j) ≤ 2^4 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hPackingLow (v : ℕ) (hvb : b j ≤ v) (hvn : v ≤ n j+10) :
      max Kseed Kcell ≤ κ q hq v := by
    have hl := hLow.trans (hPacking v hvb hvn).1
    by_contra! hf
    have hp := mul_le_mul_of_nonneg_left hf.le hP
    linarith only [hl, hp]
  have hLambda : 0 ≤ lambda q hq n j (S j) := by unfold lambda Exposure.scale mesh; positivity
  have hG : proximity q hq n j (S j) ≤ r j := by
    have hLs : lambda q hq n j (S j) ≤ r j := by
      rw [lambda_start, startSpacing]
      exact div_le_self (by unfold initialRadius; positivity)
        (Real.one_le_sqrt.mpr (one_le_κ q hq _))
    change max (_ * alpha q hq n j) (_ / M j) ≤ _
    exact max_le ((mul_le_of_le_one_right hLambda (hα.le.trans (by norm_num))).trans hLs)
      ((div_le_self hLambda hMod).trans hLs)
  have hr : 0 ≤ r j := by unfold initialRadius; positivity
  have hShort := (mul_le_mul_of_nonneg_left hG hαnon).trans
    (mul_le_of_le_one_left hr (hα.le.trans (by norm_num)))
  have hMeshI : 2 * d j ≤ r j := by
    have hh : (2 : ℝ)^(b j + 1) ≤ (2 : ℝ)^i j :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    simpa only [mesh, initialRadius, pow_succ, mul_comm ((2 : ℝ)^(b j)) 2] using hh
  have hLog' : 1 ≤ Real.log (M j) := by
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos 1) hLog
  refine ⟨hb, (le_max_left _ _).trans (hPackingLow _ le_rfl (by omega)),
    (le_max_right _ _).trans (hPackingLow _ hbi (by omega)), hIndex, hsepN, hin, hMod, hLast.2.2.1,
    hTimes.1, ⟨hαnon,hα.le⟩, hG, ?_, ?_, ?_, hCrowdJ.le⟩
  · push_cast
    change 3 * d j + 2 + _ < (8 * r j + 1/2) / 2
    have hsmall : 2 ≤ r j / 2 := by
      have hh : (2 : ℝ)^2 ≤ (2 : ℝ)^i j := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hh
      change 2 ≤ (2 : ℝ)^i j / 2
      linarith only [hh]
    linarith only [hShort, hMeshI, hsmall]
  · exact hShort.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · let f := fun v ↦ (κ q hq v)⁻¹
    have hf (v : ℕ) : 0 ≤ f v := inv_nonneg.mpr (zero_le_one.trans (one_le_κ q hq v))
    have hsum : (Finset.Ico (b j+10) (i j+5)) ⊆ Finset.Icc (b j) (n j+10) := by
      intro v hv
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hv ⊢
      omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsum (fun x _ _ ↦ hf x)).trans ?_
    exact (le_mul_of_one_le_left (Finset.sum_nonneg fun v _ ↦ hf v) hLog').trans hRecJ.le

end Scales
end Lorentz.Transport
