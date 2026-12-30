import LorentzMirror.Moments.MidpointIncrementMoment

namespace LorentzMirror.Moments

open MeasureTheory
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem linearAt_step_formula (a : ℕ → E) (t : ℝ≥0) :
    linearAt a t = a ⌊(t : ℝ)⌋₊ +
      ((t : ℝ) - ⌊(t : ℝ)⌋₊) • (a (⌊(t : ℝ)⌋₊+1) - a ⌊(t : ℝ)⌋₊) := by
  unfold linearAt
  module

theorem norm_linearAt_sub_floor_le (a : ℕ → E)
    (hs : ∀ n, ‖a (n+1) - a n‖ ≤ 1) (t : ℝ≥0) :
    ‖linearAt a t - a ⌊(t : ℝ)⌋₊‖ ≤ 1 := by
  have hnon : 0 ≤ (t : ℝ) - (⌊(t : ℝ)⌋₊ : ℕ) :=
    sub_nonneg.mpr (Nat.floor_le t.property)
  rw [linearAt_step_formula, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  change |(t : ℝ) - (⌊(t : ℝ)⌋₊ : ℕ)| * ‖a (⌊(t : ℝ)⌋₊+1) - a ⌊(t : ℝ)⌋₊‖ ≤ _
  rw [abs_of_nonneg hnon]
  have hf := Nat.lt_floor_add_one (t : ℝ)
  exact (mul_le_mul_of_nonneg_left (hs _) (sub_nonneg.mpr (Nat.floor_le t.property))).trans
    (by rw [mul_one]; exact sub_le_iff_le_add.mpr (by simpa [add_comm] using hf.le))

theorem norm_linearAt_sub_le_of_short (a : ℕ → E) (hs : ∀ n, ‖a (n+1)-a n‖ ≤ 1)
    {s t : ℝ≥0} (hst : s ≤ t) (hshort : (t : ℝ)-(s : ℝ) ≤ 1) :
    ‖linearAt a t - linearAt a s‖ ≤ (t : ℝ)-(s : ℝ) := by
  let m := ⌊(s : ℝ)⌋₊
  let n := ⌊(t : ℝ)⌋₊
  have hreal : (s : ℝ) ≤ t := hst
  have hmn : m ≤ n := Nat.floor_mono hreal
  have hs₀ := Nat.floor_le s.property
  have ht₀ := Nat.floor_le t.property
  have hs₁ := Nat.lt_floor_add_one (s : ℝ)
  have hn : n ≤ m+1 := by
    have hcast : (n : ℝ) < ((m+2 : ℕ) : ℝ) := by
      calc
        (n : ℝ) ≤ (t : ℝ) := ht₀
        _ ≤ (s : ℝ)+1 := by linarith only [hshort]
        _ < (m : ℝ)+1+1 := add_lt_add_left hs₁ 1
        _ = ((m+2 : ℕ) : ℝ) := by push_cast; ring
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hcast)
  have hstep (q : ℕ) (x : ℝ) (hx : 0 ≤ x) : ‖x • (a (q+1)-a q)‖ ≤ x := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hs q) hx
  rw [linearAt_step_formula, linearAt_step_formula]
  change ‖a n + ((t : ℝ) - n) • (a (n+1)-a n) -
    (a m + ((s : ℝ)-m) • (a (m+1)-a m))‖ ≤ (t : ℝ)-(s : ℝ)
  rcases Nat.eq_or_lt_of_le hmn with h | h
  · rw [← h, add_sub_add_left_eq_sub, ← sub_smul]
    rw [show ((t : ℝ)-(m : ℝ))-((s : ℝ)-m) = (t : ℝ)-(s : ℝ) by ring]
    exact hstep m ((t : ℝ)-(s : ℝ)) (sub_nonneg.mpr hreal)
  · have he : n = m+1 := by omega
    have hnon₁ : 0 ≤ (t : ℝ) - n := sub_nonneg.mpr ht₀
    have hnon₂ : 0 ≤ (m : ℝ)+1-(s : ℝ) := by dsimp [m]; linarith
    let u := ((t : ℝ)-n) • (a (n+1)-a n)
    let v := ((m : ℝ)+1-(s : ℝ)) • (a (m+1)-a m)
    have hvec : a n + ((t : ℝ)-n) • (a (n+1)-a n) -
        (a m + ((s : ℝ)-m) • (a (m+1)-a m)) = u+v := by
      dsimp [u,v]
      rw [he]
      module
    rw [hvec]
    refine (norm_add_le _ _).trans ((add_le_add (hstep _ _ hnon₁) (hstep _ _ hnon₂)).trans_eq ?_)
    rw [he, Nat.cast_add, Nat.cast_one]
    ring

/-- The mesh increment bound extends to arbitrary interpolation times.
At distances at most one, use the pathwise unit-speed bound. For longer
intervals the two endpoint errors are each at most one. -/
theorem integral_linearAt_increment_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : Ω → ℕ → E)
    (hs : ∀ z j, ‖a z (j+1)-a z j‖ ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hi : ∀ j k, Integrable (fun z => ‖a z (j+k)-a z j‖^(41/20 : ℝ)) μ)
    (hm : ∀ j k, (∫ z, ‖a z (j+k)-a z j‖^(41/20 : ℝ) ∂μ) ≤ C * (k : ℝ)^(41/40 : ℝ))
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ z, ‖linearAt (a z) t - linearAt (a z) s‖^(41/20 : ℝ) ∂μ) ≤
      (1 + (2 : ℝ)^(41/20 : ℝ) * ((2 : ℝ)^(41/20 : ℝ) + C*(2 : ℝ)^(41/40 : ℝ))) *
        ((t : ℝ)-(s : ℝ))^(41/40 : ℝ) := by
  let Δ := (t : ℝ)-(s : ℝ)
  let f := fun z => ‖linearAt (a z) t - linearAt (a z) s‖^(41/20 : ℝ)
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr hst
  have hf : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hpos : 0 ≤ (2 : ℝ)^(41/20 : ℝ) * ((2 : ℝ)^(41/20 : ℝ) + C*(2 : ℝ)^(41/40 : ℝ)) := by positivity
  by_cases hshort : Δ ≤ 1
  · have h := integral_mono_of_nonneg hf (integrable_const (Δ^(41/40 : ℝ)))
      (Filter.Eventually.of_forall fun z =>
        (Real.rpow_le_rpow (norm_nonneg _) (norm_linearAt_sub_le_of_short (a z) (hs z) hst hshort)
          (by norm_num)).trans
            (Real.rpow_le_rpow_of_exponent_ge' hΔ hshort (by norm_num) (by norm_num)))
    simp only [integral_const, probReal_univ, one_smul] at h
    exact h.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := (1 : ℝ)) hpos)
        (Real.rpow_nonneg hΔ (41/40 : ℝ)))
  · let m := ⌊(s : ℝ)⌋₊
    let n := ⌊(t : ℝ)⌋₊
    let L := n-m
    let g (z : Ω) := ‖a z n - a z m‖^(41/20 : ℝ)
    have hmn : m ≤ n := Nat.floor_mono hst
    have he : m+L = n := Nat.add_sub_of_le hmn
    have hgi : Integrable g μ := by simpa only [g,he] using hi m L
    have hgm : (∫ z, g z ∂μ) ≤ C * (L : ℝ)^(41/40 : ℝ) := by
      simpa only [g,he] using hm m L
    have hL : (L : ℝ) ≤ 2 * Δ := by
      dsimp [L]
      rw [Nat.cast_sub hmn]
      have h₀ : (n : ℝ) ≤ t := Nat.floor_le t.property
      have h₁ : (s : ℝ) < (m : ℝ)+1 := Nat.lt_floor_add_one _
      dsimp [Δ] at hshort ⊢
      linarith
    have hbound (z : Ω) : f z ≤ (2 : ℝ)^(41/20 : ℝ) * ((2 : ℝ)^(41/20 : ℝ) + g z) := by
      let u := linearAt (a z) t - linearAt (a z) s
      let v := a z n - a z m
      have h₀ := norm_linearAt_sub_floor_le (a z) (hs z) t
      have h₁ := norm_linearAt_sub_floor_le (a z) (hs z) s
      have heq : u = ((linearAt (a z) t - a z n) -
          (linearAt (a z) s - a z m)) + v := by dsimp [u,v]; abel
      have hnorm : ‖u‖ ≤ 2 * max 2 ‖v‖ := by
        rw [heq]
        change ‖linearAt (a z) t - a z n‖ ≤ 1 at h₀
        change ‖linearAt (a z) s - a z m‖ ≤ 1 at h₁
        calc
          _ ≤ ‖(linearAt (a z) t - a z n) - (linearAt (a z) s - a z m)‖ + ‖v‖ :=
            norm_add_le _ _
          _ ≤ (1+1) + ‖v‖ := add_le_add_left ((norm_sub_le _ _).trans (add_le_add h₀ h₁)) _
          _ ≤ max 2 ‖v‖ + max 2 ‖v‖ := add_le_add
            (by simpa only [one_add_one_eq_two] using le_max_left (2 : ℝ) ‖v‖) (le_max_right _ _)
          _ = _ := by ring
      refine (Real.rpow_le_rpow (norm_nonneg u) hnorm (by norm_num : (0 : ℝ) ≤ 41/20)).trans ?_
      rw [Real.mul_rpow (by norm_num) ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change _ ≤ (2 : ℝ)^(41/20 : ℝ) + ‖v‖^(41/20 : ℝ)
      rcases le_total (2 : ℝ) ‖v‖ with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
    have h := integral_mono_of_nonneg hf
      (((integrable_const ((2 : ℝ)^(41/20 : ℝ))).add hgi).const_mul ((2 : ℝ)^(41/20 : ℝ)))
      (Filter.Eventually.of_forall hbound)
    rw [integral_const_mul] at h
    simp only [Pi.add_apply] at h
    rw [integral_add (integrable_const _) hgi, integral_const, probReal_univ, one_smul] at h
    refine h.trans ?_
    have h₀ : 1 ≤ Δ^(41/40 : ℝ) := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
        (le_of_not_ge hshort) (by norm_num : (0 : ℝ) ≤ 41/40)
    have h₁ : (L : ℝ)^(41/40 : ℝ) ≤ (2 : ℝ)^(41/40 : ℝ) * Δ^(41/40 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) hΔ]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hL (by norm_num)
    have hh := add_le_add (mul_le_mul_of_nonneg_left h₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (41/20 : ℝ)))
      (hgm.trans (mul_le_mul_of_nonneg_left h₁ hC))
    rw [mul_one] at hh
    have hh' := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (41/20 : ℝ))
    dsimp [Δ] at hh' ⊢
    nlinarith only [hh', Real.rpow_nonneg hΔ (41/40 : ℝ)]

end LorentzMirror.Moments
