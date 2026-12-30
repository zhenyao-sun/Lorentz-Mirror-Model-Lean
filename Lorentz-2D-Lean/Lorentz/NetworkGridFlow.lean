module

public import Lorentz.Network
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Lorentz.Network

/-- East current from the `k`th site of diagonal `l`. -/
noncomputable def fanEast (l k : ℕ) : ℝ :=
  ((k : ℝ) + 1) / (((l : ℝ) + 1) * ((l : ℝ) + 2))

/-- North current from the `k`th site of diagonal `l`. -/
noncomputable def fanNorth (l k : ℕ) : ℝ :=
  ((l : ℝ) + 1 - k) / (((l : ℝ) + 1) * ((l : ℝ) + 2))

theorem fan_outgoing (l k : ℕ) :
    fanEast l k + fanNorth l k = 1 / ((l : ℝ) + 1) := by
  unfold fanEast fanNorth
  have h₁ : (l : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (l : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The next diagonal receives the uniform law, including its two
boundary sites where only one incoming edge is present. -/
theorem fan_incoming (l k : ℕ) (hk : k ≤ l + 1) :
    (if k = 0 then 0 else fanEast l (k - 1)) +
      (if k = l + 1 then 0 else fanNorth l k) = 1 / ((l : ℝ) + 2) := by
  have h₁ : (l : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (l : ℝ) + 2 ≠ 0 := by positivity
  by_cases hzero : k = 0
  · subst k
    simp [fanNorth]
    field_simp
  · have hk' : (1 : ℕ) ≤ k := by omega
    by_cases hlast : k = l + 1
    · subst k
      simp [fanEast]
      field_simp
    · simp [hzero, hlast, fanEast, fanNorth, Nat.cast_sub hk']
      field_simp
      ring

private theorem fan_east_bounds (l k : ℕ) (hk : k ≤ l) :
    0 ≤ fanEast l k ∧ fanEast l k ≤ 1 / ((l : ℝ) + 2) := by
  unfold fanEast
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).2
    have he : (1 / ((l : ℝ) + 2)) * (((l : ℝ) + 1) * ((l : ℝ) + 2)) = (l : ℝ) + 1 := by
      have : (l : ℝ) + 2 ≠ 0 := by positivity
      field_simp
    rw [he]
    have h : (k : ℝ) ≤ l := by exact_mod_cast hk
    linarith

private theorem fan_north_bounds (l k : ℕ) (hk : k ≤ l) :
    0 ≤ fanNorth l k ∧ fanNorth l k ≤ 1 / ((l : ℝ) + 2) := by
  unfold fanNorth
  constructor
  · have h : (k : ℝ) ≤ l := by exact_mod_cast hk
    exact div_nonneg (by linarith) (by positivity)
  · apply (div_le_iff₀ (by positivity)).2
    have he : (1 / ((l : ℝ) + 2)) * (((l : ℝ) + 1) * ((l : ℝ) + 2)) = (l : ℝ) + 1 := by
      have : (l : ℝ) + 2 ≠ 0 := by positivity
      field_simp
    rw [he]
    exact sub_le_self _ (Nat.cast_nonneg _)

/-- A diagonal of the grid fan costs at most one reciprocal of its
destination width. The total outgoing current is one. -/
theorem fan_stage_energy_le (l : ℕ) :
    (∑ k ∈ Finset.range (l + 1), (fanEast l k ^ 2 + fanNorth l k ^ 2)) ≤
      1 / ((l : ℝ) + 2) := by
  calc
    _ ≤ ∑ k ∈ Finset.range (l + 1),
        (1 / ((l : ℝ) + 2)) * (fanEast l k + fanNorth l k) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkl : k ≤ l := by simpa using (Finset.mem_range.mp hk)
      obtain ⟨he₀, he⟩ := fan_east_bounds l k hkl
      obtain ⟨hn₀, hn⟩ := fan_north_bounds l k hkl
      nlinarith only [mul_le_mul_of_nonneg_right he he₀, mul_le_mul_of_nonneg_right hn hn₀]
    _ = _ := by
      simp_rw [fan_outgoing]
      simp
      have h : (l : ℝ) + 1 ≠ 0 := by positivity
      field_simp

/-- Uniform average on the diagonal whose sites have indices `0,…,l`. -/
noncomputable def diagonalAverage (u : ℕ → ℕ → ℝ) (l : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (l + 1), u l k) / ((l : ℝ) + 1)

noncomputable def fanStageDrop (u : ℕ → ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (l + 1),
    (fanEast l k * (u l k - u (l + 1) (k + 1)) +
      fanNorth l k * (u l k - u (l + 1) k))

/-- Multiplying by a label drop produces the difference of the two
adjacent diagonal averages. This is discrete current conservation
against an arbitrary potential. -/
theorem fanStageDrop_eq (u : ℕ → ℕ → ℝ) (l : ℕ) :
    fanStageDrop u l = diagonalAverage u l - diagonalAverage u (l + 1) := by
  classical
  have he : (∑ k ∈ Finset.range (l + 1), fanEast l k * u (l + 1) (k + 1)) =
      ∑ k ∈ Finset.range (l + 2), (if k = 0 then 0 else fanEast l (k - 1)) * u (l + 1) k := by
    conv_rhs => rw [Finset.sum_range_succ']
    simp
  have hn : (∑ k ∈ Finset.range (l + 1), fanNorth l k * u (l + 1) k) =
      ∑ k ∈ Finset.range (l + 2), (if k = l + 1 then 0 else fanNorth l k) * u (l + 1) k := by
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [↓reduceIte, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have hne : k ≠ l + 1 := (Finset.mem_range.mp hk).ne
    rw [ite_eq_right hne]
  have hin : (∑ k ∈ Finset.range (l + 1), fanEast l k * u (l + 1) (k + 1)) +
      (∑ k ∈ Finset.range (l + 1), fanNorth l k * u (l + 1) k) =
      diagonalAverage u (l + 1) := by
    rw [he, hn, ← Finset.sum_add_distrib]
    unfold diagonalAverage
    simp only [div_eq_mul_inv, Finset.sum_mul, Nat.cast_add, Nat.cast_one]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← add_mul, fan_incoming l k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    ring
  have hout : (∑ k ∈ Finset.range (l + 1), fanEast l k * u l k) +
      (∑ k ∈ Finset.range (l + 1), fanNorth l k * u l k) = diagonalAverage u l := by
    rw [← Finset.sum_add_distrib]
    unfold diagonalAverage
    simp_rw [← add_mul, fan_outgoing, div_eq_mul_inv, one_mul, ← Finset.mul_sum]
    exact mul_comm _ _
  unfold fanStageDrop
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith only [hin, hout]

/-- A depth-`n` fan sends one unit from the source to the uniform law
on the last diagonal. -/
theorem fanDrop_telescope (u : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ l ∈ Finset.range n, fanStageDrop u l) = u 0 0 - diagonalAverage u n := by
  induction n with
  | zero => simp [diagonalAverage]
  | succ n ih => rw [Finset.sum_range_succ, ih, fanStageDrop_eq]; ring

private theorem reciprocal_le_log_step (l : ℕ) :
    1 / ((l : ℝ) + 2) ≤ Real.log ((l : ℝ) + 2) - Real.log ((l : ℝ) + 1) := by
  have h₁ : 0 < (l : ℝ) + 1 := by positivity
  have h₂ : 0 < (l : ℝ) + 2 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
  rw [Real.log_div h₁.ne' h₂.ne'] at h
  have he : ((l : ℝ) + 1) / ((l : ℝ) + 2) - 1 = -(1 / ((l : ℝ) + 2)) := by
    field_simp
    ring
  rw [he] at h
  linarith only [h]

/-- The energy of one quadrant fan through all its diagonals is
logarithmic in its depth. -/
theorem fan_total_energy_le (n : ℕ) :
    (∑ l ∈ Finset.range n, ∑ k ∈ Finset.range (l + 1), (fanEast l k ^ 2 + fanNorth l k ^ 2)) ≤
      Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have he := (fan_stage_energy_le n).trans (reciprocal_le_log_step n)
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    linarith only [ih, he]

end Lorentz.Network
