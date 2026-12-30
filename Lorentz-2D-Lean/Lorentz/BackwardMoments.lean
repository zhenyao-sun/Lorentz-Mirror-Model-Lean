module

public import Lorentz.BackwardMoments.Moments
public import Lorentz.ArmCollisionSums.Scales
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.BackwardMoments

open MeasureTheory Lorentz.Geometry Lorentz.ArmCollisionSums

/-- The producer's cap on the length of the small-square list. -/
noncomputable def rankCap (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ) (A : ℝ) : ℕ :=
  ⌊A * κ q hq u⌋₊

theorem rankCap_le (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    (rankCap q hq u A : ℝ) ≤ A * κ q hq u :=
  Nat.floor_le (mul_nonneg hA (zero_le_one.trans (one_le_κ q hq u)))

/-- The remaining seed and physical switch bounds for a pair of scales.
All events use the capped list and the actual cut traces. -/
structure RankBounds (q : ℝ) (hq : 0 < q ∧ q < 1) (u v cap : ℕ) (c L : ℝ)
    (picker : RankPicker := infixPicker) : Prop where
  seed : c * κ q hq u ≤ ∫ ω, selectedCount u cap ω picker ∂iidLaw q hq
  loss : ∀ i : Fin cap, (iidLaw q hq).real (rankLoss u v cap i picker) ≤
    L * (2 : ℝ) ^ (v - u) / κ q hq u
  collision : ∀ i j : Fin cap, i ≠ j →
    (iidLaw q hq).real (rankCollision u v cap i j picker) ≤ L * (2 : ℝ) ^ (v - u) / κ q hq u

private theorem weighted_young_of_sq_le {S P M t : ℝ} (hS : 0 ≤ S) (hP : 0 ≤ P)
    (hM : 0 ≤ M) (ht : 0 < t) (hCS : S^2 ≤ P*M) : 2*S ≤ t*P + M/t := by
  apply (sq_le_sq₀ (by positivity : 0 ≤ 2 * S) (by positivity : 0 ≤ t * P + M / t)).mp
  calc
    (2 * S)^2 ≤ 4 * (P * M) := by nlinarith only [hCS]
    _ ≤ (t * P + M / t)^2 := by
      have he : (t * P + M / t)^2 - 4 * (P*M) = (t * P - M / t)^2 := by
        field_simp
        ring
      linarith only [he, sq_nonneg (t * P - M / t)]

/-- Integrate the weighted Cauchy–Schwarz bound with any positive multiplier. -/
theorem weighted_mean_survivorCount_le (q : ℝ) (hq : 0 < q ∧ q < 1)
    (u v cap : ℕ) (huv : u ≤ v) {t : ℝ} (ht : 0 < t)
    (picker : RankPicker := infixPicker) :
    2 * (∫ ω, survivorCount u v cap ω picker ∂iidLaw q hq) ≤
      t * (∫ ω, (scalePacking ω v : ℝ) ∂iidLaw q hq) +
        (∫ ω, squareCount u v cap ω picker ∂iidLaw q hq) / t := by
  let μ := iidLaw q hq
  have hS := integrable_survivorCount μ u v cap picker
  have hP := integrable_scalePacking μ v
  have hM := integrable_squareCount μ u v cap picker
  have hpoint (ω : Config) : 2 * survivorCount u v cap ω picker ≤
      t * (scalePacking ω v : ℝ) + squareCount u v cap ω picker / t := by
    apply weighted_young_of_sq_le (by unfold survivorCount; positivity) (by positivity)
      (by unfold squareCount; positivity) ht
    exact survivorCount_sq_le_packing_mul u v cap huv ω picker
  have h : (∫ ω, 2 * survivorCount u v cap ω picker ∂μ) ≤
      ∫ ω, t * (scalePacking ω v : ℝ) + squareCount u v cap ω picker / t ∂μ :=
    integral_mono (hS.const_mul 2) ((hP.const_mul t).add (hM.div_const t)) hpoint
  rw [integral_const_mul, integral_add (hP.const_mul t) (hM.div_const t),
    integral_const_mul, integral_div] at h
  exact h

noncomputable def backwardConstant (A c L : ℝ) : ℝ :=
  1 + 2 * A * L / c + 4 * (1 + A + A^2 * L) / c^2

theorem kappa_le_backward_of_rankBounds (q : ℝ) (hq : 0 < q ∧ q < 1)
    {u v cap : ℕ} (huv : u ≤ v) {A c L : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hL : 0 ≤ L)
    (hcap : (cap : ℝ) ≤ A * κ q hq u)
    (hsmall : A * L * (2 : ℝ) ^ (v - u) ≤ c * κ q hq u / 2)
    {picker : RankPicker} (hdata : RankBounds q hq u v cap c L picker) :
    κ q hq u ≤ backwardConstant A c L * (2 : ℝ) ^ (v - u) * κ q hq v := by
  let K := κ q hq u
  let B := (2 : ℝ) ^ (v - u)
  let M := 1 + A + A^2 * L
  let μ := iidLaw q hq
  have hK : 0 < K := zero_lt_one.trans_le (one_le_κ q hq u)
  have hB : 0 < B := by positivity
  have hB₁ : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hM : 0 < M := by dsimp [M]; positivity
  let E := L * B / K
  have hE : 0 ≤ E := by positivity
  have hcapE : (cap : ℝ) * E ≤ A * L * B := calc
    _ ≤ (A * K) * E := mul_le_mul_of_nonneg_right hcap hE
    _ = _ := by dsimp [E]; field_simp
  have hfirst : c * K / 2 ≤ ∫ ω, survivorCount u v cap ω picker ∂μ := by
    have hh := mean_survivorCount_ge μ u v cap hdata.loss
    have hs := hdata.seed
    linarith only [hh, hs, hcapE, hsmall]
  have hsecond : (∫ ω, squareCount u v cap ω picker ∂μ) ≤ M * B * K := by
    have hh := mean_squareCount_le μ u v cap hE hdata.collision
    refine hh.trans ?_
    calc
      _ ≤ A * K + (A * K)^2 * E := add_le_add hcap
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcap 2) hE)
      _ = A * K + (A^2*L) * B * K := by dsimp [E]; field_simp
      _ ≤ _ := by
        dsimp [M]
        have hhA := mul_le_mul_of_nonneg_right hB₁ (by positivity : 0 ≤ A * K)
        have hp : 0 ≤ B * K := by positivity
        nlinarith only [hhA, hp]
  let t := 2 * M * B / c
  have ht : 0 < t := by positivity
  have hbound : (∫ ω, squareCount u v cap ω picker ∂μ) / t ≤ c * K / 2 := calc
    _ ≤ (M * B * K) / t := div_le_div_of_nonneg_right hsecond ht.le
    _ = _ := by dsimp [t]; field_simp
  let P := ∫ ω, (scalePacking ω v : ℝ) ∂μ
  have hmean : P ≤ κ q hq v := by change P ≤ 1 + P; linarith
  have hCS := weighted_mean_survivorCount_le q hq u v cap huv ht picker
  have hPK : c * K / 2 ≤ t * P := by linarith only [hCS, hfirst, hbound]
  have hcompar : K ≤ (4 * M / c^2) * B * κ q hq v := calc
    K ≤ (t * P) / (c / 2) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hPK])
    _ ≤ (t * κ q hq v) / (c / 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmean ht.le) (by positivity)
    _ = _ := by dsimp [t]; field_simp; ring
  have hKv : 0 ≤ κ q hq v := zero_le_one.trans (one_le_κ q hq v)
  have hcoef : 4 * M / c^2 ≤ backwardConstant A c L := by
    change 4 * M / c^2 ≤ 1 + 2 * A * L / c + 4 * M / c^2
    linarith [show 0 ≤ 2 * A * L / c by positivity]
  exact hcompar.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef hB.le) hKv)

/-- Large scale ratios are automatic. For small ratios it suffices to
supply the ranked seed and pair estimates at exponent-one regular scales. -/
theorem backwardPackingBound_of_regular_rankBounds (q : ℝ) (hq : 0 < q ∧ q < 1)
    {A c L : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hL : 0 ≤ L)
    {picker : RankPicker} (hregular : ∀ u v, u < v → RegularOne (κ q hq) u →
      A * L * (2 : ℝ) ^ (v - u) ≤ c * κ q hq u / 2 →
        RankBounds q hq u v (rankCap q hq u A) c L picker) :
    BackwardPackingBound q hq (backwardConstant A c L) := by
  let C := backwardConstant A c L
  have hC : 1 ≤ C := by
    unfold C backwardConstant
    have h₀ : 0 ≤ 2 * A * L / c := by positivity
    have h₁ : 0 ≤ 4 * (1 + A + A^2 * L) / c^2 := by positivity
    linarith
  have hlocal (u v : ℕ) (huv : u ≤ v) (hreg : RegularOne (κ q hq) u) :
      κ q hq u ≤ C * (2 : ℝ) ^ (v - u) * κ q hq v := by
    by_cases he : u = v
    · subst v
      simp only [Nat.sub_self, pow_zero, mul_one]
      exact le_mul_of_one_le_left (zero_le_one.trans (one_le_κ q hq u)) hC
    by_cases hs : A * L * (2 : ℝ) ^ (v - u) ≤ c * κ q hq u / 2
    · exact kappa_le_backward_of_rankBounds q hq huv hA hc hL (rankCap_le q hq u hA) hs
        (hregular u v (lt_of_le_of_ne huv he) hreg hs)
    · have hb : κ q hq u ≤ (2 * A * L / c) * (2 : ℝ) ^ (v - u) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        linarith only [le_of_lt (lt_of_not_ge hs)]
      have hcoef : 2 * A * L / c ≤ C := by
        unfold C backwardConstant
        linarith [show 0 ≤ 4 * (1 + A + A^2 * L) / c^2 by positivity]
      have hh : κ q hq u ≤ C * (2 : ℝ) ^ (v - u) :=
        hb.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
      exact hh.trans (le_mul_of_one_le_right (by positivity) (one_le_κ q hq v))
  have hscaled := backward_comparison_of_regularOne (κ q hq) C (by
    intro u v huv hreg
    have h := mul_le_mul_of_nonneg_left (hlocal u v huv hreg)
      (by positivity : 0 ≤ (2 : ℝ)^u)
    calc
      _ ≤ (2 : ℝ)^u * (C * (2 : ℝ)^(v-u) * κ q hq v) := h
      _ = C * (((2 : ℝ)^u * 2^(v-u)) * κ q hq v) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le huv])
  intro u v huv
  apply le_of_mul_le_mul_left ?_ (by positivity : 0 < (2 : ℝ)^u)
  calc
    _ ≤ C * ((2 : ℝ)^v * κ q hq v) := hscaled u v huv
    _ = C * (((2 : ℝ)^u * 2^(v-u)) * κ q hq v) := by rw [← pow_add, Nat.add_sub_of_le huv]
    _ = _ := by ring

end Lorentz.BackwardMoments
