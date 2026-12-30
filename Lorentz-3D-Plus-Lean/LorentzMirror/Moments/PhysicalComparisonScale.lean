import LorentzMirror.Moments.PhysicalProjectedDual

namespace LorentzMirror.Moments

/-- If expansion is proportional to the mark cap and the available
ports are proportional to the face area, the physical comparison
factor has the scale of the mark cap divided by the face area. -/
theorem physicalComparisonFactor_le (d : ℕ) (M h K coeff density area : ℝ)
    (hM : 1 ≤ M) (hc : 0 < coeff) (hd : 0 < density) (ha : 0 < area)
    (hexpand : coeff * (M + 1) ≤ h) (hports : density * area ≤ K) :
    let Q := 8 * M + 128 * (d : ℝ)^2 * M * (M+1)^2 / h^2
    (10 * Q + 20) / K ≤ ((100 + 1280 * (d : ℝ)^2 / coeff^2) / density) * (M / area) := by
  intro Q
  have hm : 0 ≤ M := by linarith
  have hm1 : 0 < M + 1 := by linarith
  have hh : 0 < h := (mul_pos hc hm1).trans_le hexpand
  have hk : 0 < K := (mul_pos hd ha).trans_le hports
  have hf : (M+1)^2 / h^2 ≤ (coeff^2)⁻¹ := by
    have hp : (coeff * (M+1))^2 ≤ h^2 := pow_le_pow_left₀ (mul_nonneg hc.le hm1.le) hexpand _
    rw [mul_pow] at hp
    apply (div_le_iff₀ (sq_pos_of_pos hh)).mpr
    calc
      _ = (coeff^2)⁻¹ * (coeff^2 * (M+1)^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  let L := 8 + 128 * (d : ℝ)^2 / coeff^2
  have hQ : Q ≤ L * M := by
    calc
      _ = 8 * M + (128 * (d : ℝ)^2 * M) * ((M+1)^2 / h^2) := by dsimp [Q]; ring
      _ ≤ 8 * M + (128 * (d : ℝ)^2 * M) * (coeff^2)⁻¹ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hf (by positivity))
      _ = _ := by dsimp [L]; ring
  have hnum : 10 * Q + 20 ≤ (100 + 1280 * (d : ℝ)^2 / coeff^2) * M := by
    calc
      _ ≤ 10 * (L * M) + 20 * M := add_le_add (mul_le_mul_of_nonneg_left hQ (by norm_num))
        (by linarith)
      _ = _ := by dsimp [L]; ring
  have hN : 0 ≤ (100 + 1280 * (d : ℝ)^2 / coeff^2) * M := by positivity
  calc
    _ ≤ ((100 + 1280 * (d : ℝ)^2 / coeff^2) * M) / K := div_le_div_of_nonneg_right hnum hk.le
    _ ≤ ((100 + 1280 * (d : ℝ)^2 / coeff^2) * M) / (density * area) :=
      div_le_div_of_nonneg_left hN (mul_pos hd ha) hports
    _ = _ := by field_simp

end LorentzMirror.Moments
