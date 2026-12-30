module

public import Lorentz.ExactTubeParameters.Dimensions
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ExactTubeParameters

open MeasureTheory Lorentz.Geometry Lorentz.ForwardPacking Lorentz.LocalCounts Lorentz.PackingExits

/-- The packing mean cannot reach a large threshold at a bounded lattice
index, uniformly in the iid parameter. -/
theorem kappa_le_linear_scale (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ) :
    κ q hq u ≤ 723*(1+(smallPackingCap : ℝ))*scale u := by
  have h₀ : κ q hq 0 ≤ 1+(smallPackingCap : ℝ) := by
    have h := integral_mono (integrable_scalePacking (iidLaw q hq) 0)
      (integrable_const (smallPackingCap : ℝ)) fun ω ↦
        Nat.cast_le.mpr (scalePacking_le_smallPackingCap ω (v := 0) (by decide))
    rw [integral_const,probReal_univ,smul_eq_mul,one_mul] at h
    unfold κ
    linarith only [h]
  have h := kappa_le_forward q hq (Nat.zero_le u)
  rw [Nat.sub_zero] at h
  change κ q hq u ≤ 723*scale u*κ q hq 0 at h
  calc
    _ ≤ 723*scale u*(1+(smallPackingCap : ℝ)) :=
      h.trans (mul_le_mul_of_nonneg_left h₀ (mul_nonneg (by norm_num) (scale_pos u).le))
    _ = _ := by ring

theorem fine_index_of_kappa (q : ℝ) (hq : 0 < q ∧ q < 1) (u n : ℕ)
    (h : 723*(1+(smallPackingCap : ℝ))*scale n+1 ≤ κ q hq u) : n ≤ u := by
  by_contra! hn
  have hs : scale u ≤ scale n := pow_le_pow_right₀ (by norm_num) hn.le
  have hC : 0 ≤ (723 : ℝ)*(1+(smallPackingCap : ℝ)) := by positivity
  have hh := (kappa_le_linear_scale q hq u).trans (mul_le_mul_of_nonneg_left hs hC)
  linarith only [h,hh]

theorem regularAt_one_of_regularOne (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ)
    (h : RegularOne (κ q hq) u) : RegularAt q hq 1 u := by
  intro j hj
  have h' := h j hj
  change scale j*κ q hq j ≤ scale u*κ q hq u at h'
  rw [← scale_deficit hj] at h'
  rw [one_mul,Real.rpow_natCast]
  have hh : scale j*κ q hq j ≤ scale j*(scale (u-j)*κ q hq u) := by
    convert h' using 1
    ring
  exact (mul_le_mul_iff_right₀ (scale_pos j)).mp hh

/-- A single dyadic deficit makes the local cap span small enough
whenever the source aspect gap is bounded below proportionally. -/
theorem exists_fixed_span_deficit (δ : ℝ) (hδ : 0 < δ) :
    ∃ b : ℕ, ∀ u ≥ b, 4*scale (u-b) ≤ δ*scale u/8 := by
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (32/δ) (by norm_num : (1 : ℝ) < 2)
  have hb' : 32 ≤ δ*scale b := by
    have h := (div_lt_iff₀ hδ).mp hb
    simpa [scale,mul_comm] using h.le
  refine ⟨b,fun u hu ↦ ?_⟩
  have hm := mul_le_mul_of_nonneg_left hb' (scale_pos (u-b)).le
  rw [← scale_deficit hu]
  calc
    4*scale (u-b) ≤ (scale (u-b)*(δ*scale b))/8 := by linarith only [hm]
    _ = _ := by ring

/-- The regular cap factor is constant at a fixed deficit. -/
theorem fixed_deficit_cap_factor (u b B : ℕ) (hb : b ≤ u) :
    ((Fintype.card (DyadicGrid B) : ℕ) : ℝ) * (2 : ℝ)^(1*((u-(u-b) : ℕ) : ℝ)) =
      ((Fintype.card (DyadicGrid B) : ℕ) : ℝ)*scale b := by
  rw [one_mul,Real.rpow_natCast,show u-(u-b) = b by omega]
  rfl

end Lorentz.ExactTubeParameters
