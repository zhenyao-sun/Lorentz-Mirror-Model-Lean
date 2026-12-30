module

public import Lorentz.Geometry

@[expose] public section

namespace Lorentz.Geometry

/-- A diameter-one polygonal curve anchored at (0,0) and (1,0)
lies in the overlap of these two unit disks. -/
def InUnitLens (x y : ℝ) : Prop := x^2 + y^2 ≤ 1 ∧ (x - 1)^2 + y^2 ≤ 1

theorem unitLens_x_bounds {x y : ℝ} (h : InUnitLens x y) : 0 ≤ x ∧ x ≤ 1 := by
  have hleft : |x - 1| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [h.2, sq_nonneg y]) zero_le_one
  have hright : |x| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [h.1, sq_nonneg y]) zero_le_one
  exact ⟨by linarith [(abs_le.mp hleft).1], (abs_le.mp hright).2⟩

theorem unitLens_y_bound {x y : ℝ} (h : InUnitLens x y) : |y| ≤ 867 / 1000 := by
  apply abs_le_of_sq_le_sq _ (by norm_num)
  by_cases hx : (1 : ℝ) / 2 ≤ x
  · nlinarith [h.1, mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + 1 / 2 by linarith)]
  · have hn : x ≤ (1 : ℝ) / 2 := le_of_not_ge hx
    nlinarith [h.2, mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 3 / 2 - x by linarith)]

theorem unitLens_y_small_at_hit {x y : ℝ} (h : InUnitLens x y)
    (hx : 999 / 1000 ≤ x) : |y| ≤ 45 / 1000 := by
  apply abs_le_of_sq_le_sq _ (by norm_num)
  nlinarith [h.1, mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + 999 / 1000 by linarith)]

/-- At two depth hits spaced 3δ, the allowed vertical spans of
nonelongated prefixes lie in strictly ordered disjoint intervals. -/
theorem nonelongated_span_bands_disjoint {x y δ : ℝ}
    (hx : x ≤ 1) (hδ : 0 < δ) (hδ' : δ < 1) (hgap : x + 3 * δ ≤ y) :
    (1 + δ) * x < y / (1 + δ) := by
  apply (lt_div_iff₀ (by linarith)).mpr
  have hh : (1 + δ)^2 * x ≤ (1 + δ)^2 :=
    mul_le_of_le_one_right (sq_nonneg _) hx
  have hlt : (2 + δ) * δ < 3 * δ :=
    mul_lt_mul_of_pos_right (by linarith) hδ
  have hs : (1 + δ) * x * (1 + δ) < x + 3 * δ := by
    have hp : (2 + δ) * δ * x ≤ (2 + δ) * δ :=
      mul_le_of_le_one_right (by positivity) hx
    linarith only [hp, hlt]
  exact hs.trans_le hgap

/-- At a nearly full-width hit, a nonelongated prefix has both a high
and a low point, bounded away from the level of the hit. -/
theorem nonelongated_extrema_far {x δ lo hi : ℝ}
    (hx : 999 / 1000 ≤ x) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 10000)
    (hlo : -(867 : ℝ) / 1000 ≤ lo) (hhi : hi ≤ 867 / 1000)
    (hspan : x / (1 + δ) ≤ hi - lo) :
    lo < -(12 : ℝ) / 100 ∧ 12 / 100 < hi := by
  have hs := (div_le_iff₀ (by linarith : 0 < 1 + δ)).mp hspan
  have hh : δ * (hi - lo) ≤ (1 / 10000) * ((1734 : ℝ) / 1000) := by
    calc
      _ ≤ δ * (1734 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hδ
      _ ≤ _ := mul_le_mul_of_nonneg_right hδ' (by norm_num)
  constructor <;> linarith [hs, hh]

/-- A new extremum after a near-axis hit makes the intervening piece
have vertical spread larger than 1/16. -/
theorem new_extremum_gives_spread {hit lo hi lo' hi' : ℝ}
    (hhit : |hit| ≤ 45 / 1000)
    (hlo : lo < -(12 : ℝ) / 100) (hhi : 12 / 100 < hi)
    (hchange : hi - lo < hi' - lo') :
    (1 / 16 : ℝ) < |hi' - hit| ∨ (1 / 16 : ℝ) < |lo' - hit| := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hhit
  by_cases h : hi < hi'
  · exact Or.inl ((show (1 / 16 : ℝ) < hi' - hit by linarith).trans_le (le_abs_self _))
  · exact Or.inr ((show (1 / 16 : ℝ) < -(lo' - hit) by linarith [le_of_not_gt h]).trans_le (neg_le_abs _))

end Lorentz.Geometry
