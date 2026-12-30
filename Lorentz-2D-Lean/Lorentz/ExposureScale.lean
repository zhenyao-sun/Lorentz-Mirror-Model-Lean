module

public import Lorentz.ExposureEntrance

@[expose] public section

namespace Lorentz.Exposure

/-- A matching scale exists as soon as the final index meets the
matching inequality. -/
theorem exists_minimal_matchedScale_of_terminal (q : ℝ) (hq : 0 < q ∧ q < 1)
    {i n : ℕ} (hin : i ≤ n) (lam : ℝ)
    (hlast : lam ≤ (2 : ℝ)^n / Real.sqrt (κ q hq n)) :
    ∃ a, i ≤ a ∧ a ≤ n ∧ lam ≤ (2 : ℝ)^a / Real.sqrt (κ q hq a) ∧
      ∀ j, i ≤ j → j < a → (2 : ℝ)^j / Real.sqrt (κ q hq j) < lam := by
  let P := fun a : ℕ ↦ i ≤ a ∧ lam ≤ (2 : ℝ)^a / Real.sqrt (κ q hq a)
  have hex : ∃ a, P a := ⟨n, hin, hlast⟩
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_min' hex ⟨hin, hlast⟩,
    (Nat.find_spec hex).2, ?_⟩
  intro j hij hja
  exact lt_of_not_ge fun hj ↦ Nat.find_min hex hja ⟨hij, hj⟩

/-- The packing budget at the cut scale ensures that the matching index
exists within the range used by exposure. -/
theorem exists_minimal_matchedScale (q : ℝ) (hq : 0 < q ∧ q < 1)
    {i n : ℕ} (hin : i ≤ n) {M lam : ℝ} (hM : 1 ≤ M) (hlam : 0 ≤ lam)
    (hbudget : κ q hq n ≤ M ^ 2) (hwire : lam * M ^ 5 ≤ (2 : ℝ) ^ n) :
    ∃ a, i ≤ a ∧ a ≤ n ∧ lam ≤ (2 : ℝ) ^ a / Real.sqrt (κ q hq a) ∧
      ∀ j, i ≤ j → j < a → (2 : ℝ) ^ j / Real.sqrt (κ q hq j) < lam := by
  have hroot : Real.sqrt (κ q hq n) ≤ M := by
    have h := Real.sqrt_le_sqrt hbudget
    rwa [Real.sqrt_sq (by linarith)] at h
  have hpos : 0 < Real.sqrt (κ q hq n) :=
    Real.sqrt_pos_of_pos (zero_lt_one.trans_le (one_le_κ q hq n))
  have hm : M ≤ M ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ hM (by decide : 1 ≤ (5 : ℕ))
  have hlast : lam ≤ (2 : ℝ) ^ n / Real.sqrt (κ q hq n) :=
    (le_div_iff₀ hpos).mpr ((mul_le_mul_of_nonneg_left (hroot.trans hm) hlam).trans hwire)
  exact exists_minimal_matchedScale_of_terminal q hq hin lam hlast

/-- The floor of the wire-to-entrance scale ratio has the required fourth
power lower bound and gives a wire test at a diameter below the target. -/
theorem wireScale_floor_bounds {M lam t C : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (ht : 0 < t) (hC : 0 < C)
    (htop : t ≤ C * M * lam) (hlarge : 8 ≤ M ^ 4 / (20 * C)) :
    let N := ⌊M ^ 6 * lam / (20 * M * t)⌋₊
    4 ≤ N ∧ M ^ 4 / (40 * C) ≤ (N : ℝ) ∧ 20 * (N : ℝ) * t ≤ M ^ 6 * lam / M := by
  dsimp only
  let X := M ^ 6 * lam / (20 * M * t)
  have hm : 0 < 20 * M := by positivity
  have lower : M ^ 4 / (20 * C) ≤ X := by
    calc
      _ = M ^ 6 * lam / (20 * M * (C * M * lam)) := by
        field_simp [hM.ne', hlam.ne', hC.ne']
      _ ≤ X := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left htop hm.le)
  have hx : 0 ≤ X := by positivity
  have hfl := Nat.lt_floor_add_one X
  have h8 : 8 ≤ X := hlarge.trans lower
  have h4 : (4 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by linarith
  have hhalf : M ^ 4 / (40 * C) ≤ (⌊X⌋₊ : ℝ) := by
    have h : M ^ 4 / (40 * C) = (M ^ 4 / (20 * C)) / 2 := by ring
    rw [h]
    linarith
  have hupper : 20 * (⌊X⌋₊ : ℝ) * t ≤ M ^ 6 * lam / M := by
    calc
      _ ≤ 20 * X * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by norm_num)) ht.le
      _ = _ := by dsimp [X]; field_simp [hM.ne', ht.ne']
  exact ⟨by exact_mod_cast h4, hhalf, hupper⟩

end Lorentz.Exposure
