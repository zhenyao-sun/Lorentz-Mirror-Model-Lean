module

public import Lorentz.NetworkEnergyOccupancy
public import Lorentz.BackwardMoments.ReciprocalBudget
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace Lorentz.ScaleParameterBudget

open Filter
open scoped Topology

noncomputable def heightBudget (n : ℕ) : ℝ :=
  1 + (n : ℝ) * Real.log (2 + n)

theorem heightBudget_pos (n : ℕ) : 0 < heightBudget n := by
  unfold heightBudget
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ 2 + n by linarith)
  linarith [mul_nonneg hn hl]

theorem heightBudget_mono : Monotone heightBudget := by
  intro a b hab
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hl : Real.log (2 + (a : ℝ)) ≤ Real.log (2 + (b : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hl0 : 0 ≤ Real.log (2 + (a : ℝ)) := Real.log_nonneg (by linarith)
  unfold heightBudget
  exact add_le_add le_rfl (mul_le_mul hab' hl hl0 hb)

/-- Failure of the transport bound yields a divergent sequence whose
index maximizes the actual packing through that same index. -/
theorem exists_maximizing_sequence (q : ℝ) (hq : 0 < q ∧ q < 1)
    (hfail : ¬ ∃ C : ℝ, ∀ n, κ q hq n ≤ C * heightBudget n) :
    ∃ n : ℕ → ℕ, (∀ j l, l ≤ n j → κ q hq l ≤ κ q hq (n j)) ∧
      Tendsto (fun j => κ q hq (n j) / heightBudget (n j)) atTop atTop := by
  classical
  have hlarge (j : ℕ) : ∃ m, (j : ℝ) * heightBudget m < κ q hq m := by
    by_contra! h
    exact hfail ⟨j, h⟩
  choose m hm using hlarge
  have hmax (j : ℕ) : ∃ n ≤ m j, ∀ l ≤ m j, κ q hq l ≤ κ q hq n := by
    obtain ⟨n, hn, h⟩ := (Finset.range (m j + 1)).exists_max_image (κ q hq)
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    exact ⟨n, Nat.le_of_lt_succ (Finset.mem_range.mp hn),
      fun l hl => h l (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))⟩
  choose n hn hbest using hmax
  refine ⟨n, fun j l hl => hbest j l (hl.trans (hn j)), ?_⟩
  refine tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro j
  apply (le_div_iff₀ (heightBudget_pos _)).2
  calc
    _ ≤ (j : ℝ) * heightBudget (m j) :=
      mul_le_mul_of_nonneg_left (heightBudget_mono (hn j)) (Nat.cast_nonneg j)
    _ ≤ κ q hq (m j) := (hm j).le
    _ ≤ _ := hbest j _ le_rfl

noncomputable def packing (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ) (j : ℕ) : ℝ :=
  κ q hq (n j)

noncomputable def moderate (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ) (j : ℕ) : ℝ :=
  Transport.moderatePacking (packing q hq n j) (n j)

section Limits

variable (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
local notation "K" => packing q hq n
local notation "M" => moderate q hq n

theorem packing_tendsto
    (h : Tendsto (fun j => K j / heightBudget (n j)) atTop atTop) :
    Tendsto K atTop atTop := by
  apply tendsto_atTop_mono' atTop (f₁ := fun j => K j / heightBudget (n j)) _ h
  exact Eventually.of_forall fun j => (div_le_iff₀ (heightBudget_pos _)).2 (le_mul_of_one_le_right
    (zero_le_one.trans (one_le_κ q hq _)) (by
      unfold heightBudget
      have hl := Real.log_nonneg (show (1 : ℝ) ≤ 2 + (n j : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (n j)])
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n j)) hl]))

theorem height_tendsto (hK : Tendsto K atTop atTop) : Tendsto n atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  have hb := hK.eventually_gt_atTop (723 * (2 : ℝ)^a * κ q hq 0)
  filter_upwards [hb] with j hj
  by_contra! hn
  have hforward := ForwardPacking.kappa_le_forward q hq (show 0 ≤ n j by omega)
  simp only [Nat.sub_zero] at hforward
  have hpow : (2 : ℝ)^(n j) ≤ (2 : ℝ)^a := pow_le_pow_right₀ (by norm_num) hn.le
  have hle : K j ≤ 723 * (2 : ℝ)^a * κ q hq 0 := hforward.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
      (zero_le_one.trans (one_le_κ q hq 0)))
  exact (not_lt_of_ge hle) hj

theorem height_logPacking_div_tendsto
    (h : Tendsto (fun j => K j / heightBudget (n j)) atTop atTop) :
    Tendsto (fun j => (n j : ℝ) * Real.log (K j) / K j) atTop (𝓝 0) := by
  have hK := packing_tendsto q hq n h
  have hinv : Tendsto (fun j => heightBudget (n j) / K j) atTop (𝓝 0) := by
    refine h.inv_tendsto_atTop.congr' (Eventually.of_forall fun j => ?_)
    change (K j / heightBudget (n j))⁻¹ = _
    exact inv_div _ _
  have hpower := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)
  have hlog := hpower.tendsto_div_nhds_zero.comp hK
  have hlog' : Tendsto (fun j => Real.log (K j) / Real.sqrt (K j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ← Real.sqrt_eq_rpow] using hlog
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun j => Real.log (K j) / Real.sqrt (K j) +
      2 * (heightBudget (n j) / K j)) atTop (𝓝 0) by
      simpa using hlog'.add (hinv.const_mul 2))
  · exact Eventually.of_forall fun j => div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (one_le_κ q hq _)))
      (zero_le_one.trans (one_le_κ q hq _))
  · exact Eventually.of_forall fun j => (Transport.height_logPacking_div_le
      (show 1 ≤ K j from one_le_κ q hq _) (Nat.cast_nonneg (α := ℝ) (n j))).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by unfold heightBudget; linarith)
          (zero_le_one.trans (one_le_κ q hq _))) (by norm_num)))


theorem moderate_div_packing_tendsto
    (h : Tendsto (fun j => K j / heightBudget (n j)) atTop atTop) :
    Tendsto (fun j => M j / K j) atTop (𝓝 0) := by
  refine ((height_logPacking_div_tendsto q hq n h).sqrt.congr'
    (Eventually.of_forall fun j => ?_)).trans_eq (congrArg nhds Real.sqrt_zero)
  exact (Transport.moderatePacking_div (K j) (n j)
    (zero_lt_one.trans_le (one_le_κ q hq _))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (one_le_κ q hq _)))).symm


theorem moderate_sq_eventually
    (hK : Tendsto K atTop atTop) :
    ∀ᶠ j in atTop, K j ≤ (M j)^2 ∧ 1 ≤ M j := by
  have hn := (height_tendsto q hq n hK).eventually_ge_atTop 1
  have hl := (Real.tendsto_log_atTop.comp hK).eventually_ge_atTop 1
  filter_upwards [hn, hl] with j hj hlog
  have hnj : (1 : ℝ) ≤ n j := by exact_mod_cast hj
  have hs : 1 ≤ (n j : ℝ) * Real.log (K j) := one_le_mul_of_one_le_of_one_le hnj hlog
  have hk : 1 ≤ K j := one_le_κ q hq _
  have hm : K j ≤ K j * ((n j : ℝ) * Real.log (K j)) := le_mul_of_one_le_right (by linarith) hs
  rw [moderate, Transport.moderatePacking_eq_sqrt, Real.sq_sqrt (by linarith)]
  exact ⟨hm, Real.one_le_sqrt.mpr (hk.trans hm)⟩

theorem moderate_tendsto (hK : Tendsto K atTop atTop) : Tendsto M atTop atTop := by
  apply tendsto_atTop_mono' atTop (f₁ := fun j => Real.sqrt (K j)) _
    (Real.tendsto_sqrt_atTop.comp hK)
  filter_upwards [moderate_sq_eventually q hq n hK] with j hj
  exact (Real.sqrt_le_iff.mpr ⟨(zero_le_one.trans hj.2), hj.1⟩)

theorem height_logModerate_div_tendsto
    (h : Tendsto (fun j => K j / heightBudget (n j)) atTop atTop) :
    Tendsto (fun j => (n j : ℝ) * Real.log (M j) / M j) atTop (𝓝 0) := by
  have hK := packing_tendsto q hq n h
  have hMratio := moderate_div_packing_tendsto q hq n h
  have hsmall : ∀ᶠ j in atTop, M j < K j := by
    filter_upwards [hMratio.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with j hj
    exact (div_lt_one (zero_lt_one.trans_le (one_le_κ q hq _))).mp hj
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMratio
  · filter_upwards [moderate_sq_eventually q hq n hK] with j hj
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hj.2)) (by linarith [hj.2])
  · filter_upwards [moderate_sq_eventually q hq n hK, hsmall] with j hj hsmall
    have hm := zero_lt_one.trans_le hj.2
    have hk : 0 < K j := zero_lt_one.trans_le (one_le_κ q hq _)
    have he : (M j)^2 = K j * ((n j : ℝ) * Real.log (K j)) := by
      rw [moderate, Transport.moderatePacking_eq_sqrt]
      exact Real.sq_sqrt (mul_nonneg hk.le (mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (one_le_κ q hq _))))
    calc
      _ ≤ (n j : ℝ) * Real.log (K j) / M j := by
        gcongr
      _ = _ := by
        apply (div_eq_div_iff hm.ne' hk.ne').2
        nlinarith only [he]

end Limits

/-- The exact last moderate index, with a default at inadmissible finite
indices before the asymptotic inequalities hold. -/
def LastModerate (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ) (M : ℝ) (i : ℕ) : Prop :=
  i < n ∧ M / 1446 < κ q hq i ∧ κ q hq i ≤ M ∧
    (∀ j, i < j → j ≤ n → M < κ q hq j) ∧
    (2 : ℝ)^i / 2^n ≤ 723 * M / κ q hq n

noncomputable def lastIndex (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ) (M : ℝ) : ℕ := by
  classical
  exact if h : ∃ i, LastModerate q hq n M i then Classical.choose h else 0

theorem lastIndex_spec (q : ℝ) (hq : 0 < q ∧ q < 1) {n : ℕ} {M : ℝ}
    (h0 : κ q hq 0 ≤ M) (hn : M < κ q hq n) :
    LastModerate q hq n M (lastIndex q hq n M) := by
  have h : ∃ i, LastModerate q hq n M i := Transport.exists_last_moderatePackingScale q hq h0 hn
  unfold lastIndex
  rw [dite_eq_left h]
  exact Classical.choose_spec h

noncomputable def offset (M : ℝ) : ℕ := ⌊(3/4 : ℝ) * (Real.log M / Real.log 2)⌋₊

noncomputable def meshIndex (i : ℕ) (M : ℝ) : ℕ := i - offset M

theorem meshIndex_le (i : ℕ) (M : ℝ) : meshIndex i M ≤ i := Nat.sub_le _ _

theorem packing_le_at_height (q : ℝ) (hq : 0 < q ∧ q < 1) (i : ℕ) :
    κ q hq i ≤ (723 * κ q hq 0) * (2 : ℝ)^i := by
  simpa [mul_right_comm] using ForwardPacking.kappa_le_forward q hq (Nat.zero_le i)

theorem mesh_lower_of_lastIndex (q : ℝ) (hq : 0 < q ∧ q < 1) {n i : ℕ} {M : ℝ}
    (hM : 1 ≤ M) (hi : LastModerate q hq n M i) :
    M ^ (1/4 : ℝ) / (1446 * (723 * κ q hq 0)) ≤ (2 : ℝ)^(meshIndex i M) := by
  have hm : 0 < M := zero_lt_one.trans_le hM
  have ha : 0 < 723 * κ q hq 0 := mul_pos (by norm_num)
    (zero_lt_one.trans_le (one_le_κ q hq 0))
  have hpow := BackwardMoments.moderate_offset_pow_le M hM i
  change (2 : ℝ)^(i - meshIndex i M) ≤ M ^ (3/4 : ℝ) at hpow
  have hr : (2 : ℝ)^i = 2^(meshIndex i M) * 2^(i - meshIndex i M) := by
    rw [← pow_add, Nat.add_sub_of_le (meshIndex_le i M)]
  have hmain : M ≤ (1446 * (723 * κ q hq 0)) * (2 : ℝ)^(meshIndex i M) *
      M ^ (3/4 : ℝ) := calc
    M ≤ 1446 * κ q hq i := by linarith [hi.2.1]
    _ ≤ 1446 * ((723 * κ q hq 0) * (2 : ℝ)^i) :=
      mul_le_mul_of_nonneg_left (packing_le_at_height q hq i) (by norm_num)
    _ = (1446 * (723 * κ q hq 0)) * 2^(meshIndex i M) * 2^(i - meshIndex i M) := by
      rw [hr]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  apply (div_le_iff₀ (mul_pos (by norm_num) ha)).2
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hm (3/4 : ℝ))).mp
  calc
    _ = M := by
      rw [← Real.rpow_add hm, show (3/4 : ℝ) + 1/4 = 1 by norm_num, Real.rpow_one]
    _ ≤ _ := by convert hmain using 1; ring

theorem lastIndex_eventually (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
    (h : Tendsto (fun j => packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, LastModerate q hq (n j) (moderate q hq n j)
      (lastIndex q hq (n j) (moderate q hq n j)) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hratio := moderate_div_packing_tendsto q hq n h
  filter_upwards [hM.eventually_ge_atTop (κ q hq 0),
    hratio.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with j h0 hj
  exact lastIndex_spec q hq h0 ((div_lt_one
    (zero_lt_one.trans_le (one_le_κ q hq _))).mp hj)

end Lorentz.ScaleParameterBudget
