import LorentzMirror.Homogenization.PhysicalAnchorCubeCost
import LorentzMirror.Homogenization.PhysicalAnchorPalmCount

open Filter MeasureTheory
open LorentzMirror.Moments LorentzMirror.Retention
open scoped Classical Topology ENNReal unitInterval

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero B] [NeZero b]

/-- Use precisely the complete cell cube of radius floor(δ/(εB)).
In dimension at least three its physical cut count scale eventually
dominates one at every fixed positive δ. -/
theorem physicalAnchorMacroCube_eventually_countRate (hd : 3 ≤ d) (δ : ℝ) (hδ : 0 < δ)
    (ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m) (hlim : Tendsto ε atTop (𝓝 0))
    (rate : ℕ → I) (hrate : ∀ m, (rate m : ℝ) = (ε m)^2) :
    ∀ᶠ m in atTop,
      1 ≤ ((zeroWalkCellWindow d ⌊δ/(ε m*(B : ℝ))⌋₊).card : ℝ) * (rate m : ℝ) := by
  let D := δ / (B : ℝ)
  have hB : (0 : ℝ) < B := by exact_mod_cast NeZero.pos B
  have hD : 0 < D := div_pos hδ hB
  have hthr : 0 < min D (D^3) := lt_min hD (pow_pos hD 3)
  filter_upwards [hlim.eventually_lt_const hthr] with m hm
  let c := δ/(ε m*(B : ℝ))
  let R := ⌊c⌋₊
  have hs : c = D / ε m := by
    change δ/(ε m*(B : ℝ)) = _
    dsimp only [D]
    field_simp
  have hc : 1 ≤ c := by
    rw [hs,le_div_iff₀ (hε m),one_mul]
    exact hm.le.trans (min_le_left ..)
  have hfloor : c < (R : ℝ)+1 := Nat.lt_floor_add_one c
  have hR : 1 ≤ R := Nat.le_floor (by simpa using hc)
  have hside : c ≤ (2*R+1 : ℕ) := by
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    push_cast
    linarith
  have hpow : c^3 ≤ ((2*R+1 : ℕ) : ℝ)^d :=
    (pow_le_pow_left₀ (zero_le_one.trans hc) hside 3).trans
      (pow_le_pow_right₀ (hc.trans hside) hd)
  have hscaled : c^3 * (ε m)^2 = D^3 / ε m := by
    rw [hs]
    field_simp
  change 1 ≤ ((zeroWalkCellWindow d R).card : ℝ) * (rate m : ℝ)
  rw [zeroWalkCellWindow_card,hrate m,Nat.cast_pow]
  refine ((le_div_iff₀ (hε m)).mpr (by simpa using hm.le.trans (min_le_right D (D^3)))).trans ?_
  rw [← hscaled]
  exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

end LorentzMirror.Homogenization
