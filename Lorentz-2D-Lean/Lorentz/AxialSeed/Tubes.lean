module

public import Lorentz.RectangleCapture
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.AxialSeed

/-- The horizontal lattice width is (20s). The allowance for each
transverse error is (s/5), one percent of that width. -/
def risingTube (s : ℤ) (m : ℝ) (v : Vertex) : Prop :=
  -(2 * (s : ℝ)) / 5 ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ 20 * (s : ℝ) + 2 * (s : ℝ) / 5 ∧
    |(v.2 : ℝ) - m * (v.1 : ℝ)| ≤ (s : ℝ) / 5

/-- The perpendicular tube through the right entrance. Its equation
avoids division by the slope. -/
def fallingTube (s : ℤ) (m : ℝ) (v : Vertex) : Prop :=
  -(2 * (s : ℝ)) / 5 ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ 20 * (s : ℝ) + 2 * (s : ℝ) / 5 ∧
    |m * (v.2 : ℝ) + (v.1 : ℝ) - 20 * (s : ℝ)| ≤ (s : ℝ) / 5

theorem rising_bottom {s : ℤ} {m : ℝ} {v : Vertex} (hs : 0 ≤ s) (hm : 0 ≤ m)
    (hm₁ : m ≤ 1) (hv : risingTube s m v) : -s ≤ v.2 := by
  have hx := mul_le_mul_of_nonneg_left hv.1 hm
  have hsR : 0 ≤ (s : ℝ) := by exact_mod_cast hs
  have hmul := mul_nonneg (sub_nonneg.mpr hm₁) hsR
  have hy := (abs_le.mp hv.2.2).1
  exact_mod_cast (show -(s : ℝ) ≤ (v.2 : ℝ) by nlinarith only [hx, hy, hmul, hsR])

/-- The shallow sector fits the axial rectangle all the way to its gates,
even after the small longitudinal overshoot. -/
theorem rising_shallow_height {s : ℤ} {m : ℝ} {v : Vertex} (hs : 0 ≤ s) (hm : 0 ≤ m)
    (hm₁ : m ≤ 3/5) (hv : risingTube s m v) : -s ≤ v.2 ∧ v.2 ≤ 15*s := by
  refine ⟨rising_bottom hs hm (hm₁.trans (by norm_num)) hv, ?_⟩
  have hsR : 0 ≤ (s : ℝ) := by exact_mod_cast hs
  have hx := mul_le_mul_of_nonneg_left hv.2.1 hm
  have hy := (abs_le.mp hv.2.2).2
  have hz := mul_nonneg (sub_nonneg.mpr hm₁) hsR
  exact_mod_cast (show (v.2 : ℝ) ≤ 15 * (s : ℝ) by nlinarith only [hx, hy, hz, hsR])

theorem falling_bottom {s : ℤ} {m : ℝ} {v : Vertex} (hs : 0 ≤ s) (hm : 3/5 ≤ m)
    (hv : fallingTube s m v) : -s ≤ v.2 := by
  have hsR : 0 ≤ (s : ℝ) := by exact_mod_cast hs
  have hm₀ : 0 < m := by linarith
  have hy := (abs_le.mp hv.2.2).1
  have hh := mul_nonneg (sub_nonneg.mpr hm) hsR
  apply (Int.cast_le (R := ℝ)).mp
  push_cast
  apply (mul_le_mul_iff_right₀ hm₀).mp
  nlinarith only [hy, hv.2.1, hh]

theorem rising_right_after_top {s : ℤ} {m : ℝ} {v : Vertex} (hs : 0 < s)
    (hm : 3/5 ≤ m) (hv : risingTube s m v) (hx : 20*s < v.1) : 11*s < v.2 := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hxR : 20 * (s : ℝ) < (v.1 : ℝ) := by exact_mod_cast hx
  have hy := (abs_le.mp hv.2.2).1
  have hh := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ (s : ℝ) by linarith)
  have hprod := mul_lt_mul_of_pos_left hxR (show 0 < m by linarith)
  exact_mod_cast (show 11 * (s : ℝ) < (v.2 : ℝ) by nlinarith only [hy, hh, hprod, hsR])

theorem falling_left_after_top {s : ℤ} {m : ℝ} {v : Vertex} (hs : 0 < s)
    (hm : 3/5 ≤ m) (hm₁ : m ≤ 1) (hv : fallingTube s m v) (hx : v.1 < 0) :
    11*s < v.2 := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hxR : (v.1 : ℝ) < 0 := by exact_mod_cast hx
  have hy := (abs_le.mp hv.2.2).1
  have hh := mul_nonneg (sub_nonneg.mpr hm₁) hsR.le
  apply (Int.cast_lt (R := ℝ)).mp
  push_cast
  apply (mul_lt_mul_iff_right₀ (show 0 < m by linarith)).mp
  nlinarith only [hy, hxR, hh, hsR]

theorem rising_below_top_right {s : ℤ} {m : ℝ} {v : Vertex} (hs : 2 ≤ s)
    (hm : 3/5 ≤ m) (hv : risingTube s m v) (hy : v.2 ≤ 11*s + 1) : v.1 ≤ 20*s := by
  have hsR : 2 ≤ (s : ℝ) := by exact_mod_cast hs
  have hyR : (v.2 : ℝ) ≤ 11 * (s : ℝ) + 1 := by exact_mod_cast hy
  have hh := (abs_le.mp hv.2.2).1
  have hprod := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ (s : ℝ) by linarith)
  apply (Int.cast_le (R := ℝ)).mp
  push_cast
  apply (mul_le_mul_iff_right₀ (show 0 < m by linarith)).mp
  nlinarith only [hsR, hyR, hh, hprod]

theorem falling_below_top_left {s : ℤ} {m : ℝ} {v : Vertex} (hs : 2 ≤ s)
    (hm : 3/5 ≤ m) (hm₁ : m ≤ 1) (hv : fallingTube s m v) (hy : v.2 ≤ 11*s + 1) :
    0 ≤ v.1 := by
  have hsR : 2 ≤ (s : ℝ) := by exact_mod_cast hs
  have hyR : (v.2 : ℝ) ≤ 11 * (s : ℝ) + 1 := by exact_mod_cast hy
  have hh := (abs_le.mp hv.2.2).1
  have hprod := mul_le_mul_of_nonneg_left hyR (show 0 ≤ m by linarith)
  have hprod' := mul_le_mul_of_nonneg_right hm₁ (show 0 ≤ 11 * (s : ℝ) + 1 by linarith)
  exact_mod_cast (show 0 ≤ (v.1 : ℝ) by nlinarith only [hsR, hh, hprod, hprod'])

/-- At the actual integer top gates the ascending left tube lies to the
right of the descending right tube, with finite positive separation.
The estimate includes the extra row reached by the terminal exit dart. -/
theorem top_gate_order {s : ℤ} {m : ℝ} {p q : Vertex} (hs : 2 ≤ s)
    (hm : 3/5 ≤ m) (hm₁ : m ≤ 1) (hp : risingTube s m p) (hq : fallingTube s m q)
    (hpTop : p.2 = 11*s + 1) (hqTop : q.2 = 11*s + 1) :
    s ≤ p.1 - q.1 := by
  have hsR : 2 ≤ (s : ℝ) := by exact_mod_cast hs
  have hpTopR : (p.2 : ℝ) = 11*(s : ℝ) + 1 := by exact_mod_cast hpTop
  have hqTopR : (q.2 : ℝ) = 11*(s : ℝ) + 1 := by exact_mod_cast hqTop
  have hm₀ : 0 < m := by linarith
  have ha := (abs_le.mp hp.2.2).2
  have hb := (abs_le.mp hq.2.2).2
  rw [hpTopR] at ha
  rw [hqTopR] at hb
  have hbm := mul_le_mul_of_nonneg_left hb hm₀.le
  have hsq := mul_nonneg (sq_nonneg (m - 1)) (show 0 ≤ (s : ℝ) by linarith)
  have hz := mul_nonneg (sub_nonneg.mpr hm₁) (show 0 ≤ (s : ℝ) by linarith)
  have hc := sq_nonneg m
  have hmS := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ (s : ℝ) by linarith)
  apply (Int.cast_le (R := ℝ)).mp
  push_cast
  apply (mul_le_mul_iff_right₀ hm₀).mp
  nlinarith only [ha, hbm, hsq, hz, hc, hsR, hmS]

theorem rising_top_pos {s : ℤ} {m : ℝ} {v : Vertex} (hs : 0 ≤ s) (hm : 0 ≤ m)
    (hv : risingTube s m v) (hy : v.2 = 11*s + 1) : 0 < v.1 := by
  by_contra! hn
  have hu : m * (v.1 : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm (by exact_mod_cast hn)
  have hsR : 0 ≤ (s : ℝ) := by exact_mod_cast hs
  have hyR : (v.2 : ℝ) = 11 * (s : ℝ) + 1 := by exact_mod_cast hy
  have hh := (abs_le.mp hv.2.2).2
  linarith

theorem falling_top_strict_left {s : ℤ} {m : ℝ} {v : Vertex} (hs : 0 ≤ s) (hm : 3/5 ≤ m)
    (hv : fallingTube s m v) (hy : v.2 = 11*s + 1) : v.1 < 20*s := by
  have hsR : 0 ≤ (s : ℝ) := by exact_mod_cast hs
  have hyR : (v.2 : ℝ) = 11 * (s : ℝ) + 1 := by exact_mod_cast hy
  have hh := (abs_le.mp hv.2.2).2
  rw [hyR] at hh
  have hprod := mul_nonneg (sub_nonneg.mpr hm) (by linarith : 0 ≤ 11 * (s : ℝ) + 1)
  exact_mod_cast (show (v.1 : ℝ) < 20 * (s : ℝ) by nlinarith only [hh, hprod, hsR])

end Lorentz.AxialSeed
