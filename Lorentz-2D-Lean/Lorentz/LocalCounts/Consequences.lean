module

public import Lorentz.Adaptive.Terminal
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.LocalCounts

open MeasureTheory
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem exp_sub_one_le_linear_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x - 1 ≤ x + x ^ 2 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  linarith

/-- Relative upper and lower tails from a two-sided exponential bound with coefficient `c`.
Each probability is at most `exp (-δ² M / (4c))`. -/
theorem relative_tails_of_exponential_tail (μ : Measure Ω) (X : Ω → ℝ) (c M δ : ℝ)
    (hc : 0 < c) (hM : 0 ≤ M) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (htail : ∀ t l : ℝ,
      μ.real {x | l ≤ t * X x} ≤ Real.exp ((Real.exp (c * t) - 1) * M / c - l)) :
    μ.real {x | (1 + δ) * M ≤ X x} ≤ Real.exp (-(δ ^ 2 * M) / (4 * c)) ∧
    μ.real {x | X x ≤ (1 - δ) * M} ≤ Real.exp (-(δ ^ 2 * M) / (4 * c)) := by
  let t := δ / (2 * c)
  have ht : 0 < t := div_pos hδ (by positivity)
  have hct : c * t = δ / 2 := by dsimp [t]; field_simp
  have hsmall : |δ / 2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have hplus := exp_sub_one_le_linear_add_sq hsmall
  have hminus := exp_sub_one_le_linear_add_sq (x := -(δ / 2)) (by rwa [abs_neg])
  constructor
  · have he : {x | (1 + δ) * M ≤ X x} = {x | t * ((1 + δ) * M) ≤ t * X x} := by
      ext x
      exact (mul_le_mul_iff_right₀ ht).symm
    rw [he]
    refine (htail t _).trans (Real.exp_le_exp.mpr ?_)
    rw [hct]
    have h := mul_le_mul_of_nonneg_right hplus (div_nonneg hM hc.le)
    rw [← mul_div_assoc, ← mul_div_assoc] at h
    have he : (δ / 2 + (δ / 2) ^ 2) * M / c - t * ((1 + δ) * M) =
        -(δ ^ 2 * M) / (4 * c) := by dsimp [t]; ring
    rw [← he]
    exact sub_le_sub_right h _
  · have he : {x | X x ≤ (1 - δ) * M} = {x | -t * ((1 - δ) * M) ≤ -t * X x} := by
      ext x
      change X x ≤ (1 - δ) * M ↔ -t * ((1 - δ) * M) ≤ -t * X x
      rw [neg_mul, neg_mul, neg_le_neg_iff, mul_le_mul_iff_right₀ ht]
    rw [he]
    refine (htail (-t) _).trans (Real.exp_le_exp.mpr ?_)
    rw [mul_neg, hct]
    have h := mul_le_mul_of_nonneg_right hminus (div_nonneg hM hc.le)
    rw [← mul_div_assoc, ← mul_div_assoc] at h
    have he : (-(δ / 2) + (-(δ / 2)) ^ 2) * M / c - -t * ((1 - δ) * M) =
        -(δ ^ 2 * M) / (4 * c) := by dsimp [t]; ring
    rw [← he]
    exact sub_le_sub_right h _

/-- A scale above the mean gives an exponential upper bound at twice that scale,
even when the mean is much smaller than the scale. -/
theorem upper_tail_twice_scale (μ : Measure Ω) (X : Ω → ℝ) (c M K : ℝ)
    (hc : 0 < c) (hK : 0 ≤ K) (hMK : M ≤ K)
    (htail : ∀ t l : ℝ,
      μ.real {x | l ≤ t * X x} ≤ Real.exp ((Real.exp (c * t) - 1) * M / c - l)) :
    μ.real {x | 2 * K ≤ X x} ≤ Real.exp (-K / (4 * c)) := by
  let t := 1 / (2 * c)
  have ht : 0 < t := by dsimp [t]; positivity
  have he : {x | 2 * K ≤ X x} = {x | t * (2 * K) ≤ t * X x} := by
    ext x
    exact (mul_le_mul_iff_right₀ ht).symm
  have hct : c * t = 1 / 2 := by dsimp [t]; field_simp
  have hb := exp_sub_one_le_linear_add_sq (x := 1 / 2) (by norm_num)
  have hnonneg : 0 ≤ Real.exp (1 / 2) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  rw [he]
  refine (htail t _).trans (Real.exp_le_exp.mpr ?_)
  rw [hct]
  calc
    _ ≤ (Real.exp (1 / 2) - 1) * K / c - t * (2 * K) := by
      exact sub_le_sub_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMK hnonneg) hc.le) _
    _ ≤ (1 / 2 + (1 / 2) ^ 2) * K / c - t * (2 * K) := by
      exact sub_le_sub_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hK) hc.le) _
    _ = _ := by dsimp [t]; ring

/-- A lower bound on the mean gives an exponential lower tail at half that bound. -/
theorem lower_tail_half_scale (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ) (c M K : ℝ)
    (hc : 0 < c) (hM : 0 ≤ M) (hKM : K ≤ M)
    (htail : ∀ t l : ℝ,
      μ.real {x | l ≤ t * X x} ≤ Real.exp ((Real.exp (c * t) - 1) * M / c - l)) :
    μ.real {x | X x ≤ K / 2} ≤ Real.exp (-K / (16 * c)) := by
  have h := (relative_tails_of_exponential_tail μ X c M (1 / 2) hc hM
    (by norm_num) (by norm_num) htail).2
  calc
    _ ≤ μ.real {x | X x ≤ (1 - 1 / 2) * M} :=
      measureReal_mono (fun x hx => by
        change X x ≤ K / 2 at hx
        change X x ≤ (1 - 1 / 2) * M
        linarith) (measure_ne_top _ _)
    _ ≤ _ := h
    _ ≤ _ := Real.exp_le_exp.mpr (by
      apply (div_le_div_iff₀ (by positivity : 0 < 4 * c) (by positivity : 0 < 16 * c)).mpr
      have hm := mul_le_mul_of_nonneg_right hKM hc.le
      nlinarith only [hm])

/-- An exponential moment estimate implies the quadratic moment bound at any scale
`K ≥ 1` dominating the mean. The scale may be a packing statistic supplied by geometry. -/
theorem second_moment_of_log_moment (μ : Measure Ω) (X : Ω → ℝ) (c K : ℝ)
    (hc : 0 < c) (hK : 1 ≤ K) (hX : ∀ x, 0 ≤ X x)
    (hmean : (∫ x, X x ∂μ) ≤ K)
    (hexp : Integrable (fun x => Real.exp (X x / (c * K))) μ)
    (hpos : 0 < ∫ x, Real.exp (X x / (c * K)) ∂μ)
    (hmom : Real.log (∫ x, Real.exp (X x / (c * K)) ∂μ) ≤
      (Real.exp (1 / K) - 1) * (∫ x, X x ∂μ) / c) :
    (∫ x, (X x) ^ 2 ∂μ) ≤ 2 * c ^ 2 * Real.exp (2 / c) * K ^ 2 := by
  have hK₀ : 0 < K := by positivity
  have ht : 0 < c * K := mul_pos hc hK₀
  have hk : 0 ≤ 1 / K := by positivity
  have hke : 1 / K ≤ 1 := (div_le_iff₀ hK₀).2 (by simpa using hK)
  have hbound := exp_sub_one_le_linear_add_sq (x := 1 / K) (by rwa [abs_of_nonneg hk])
  have hsmall : Real.exp (1 / K) - 1 ≤ 2 / K := by
    have hs := mul_le_mul_of_nonneg_left hke hk
    calc
      _ ≤ 1 / K + (1 / K) ^ 2 := hbound
      _ ≤ 1 / K + 1 / K := by nlinarith only [hs]
      _ = _ := by ring
  have hnonneg : 0 ≤ Real.exp (1 / K) - 1 := sub_nonneg.mpr (Real.one_le_exp hk)
  have hb : (Real.exp (1 / K) - 1) * (∫ x, X x ∂μ) / c ≤ 2 / c := by
    apply (div_le_div_iff_of_pos_right hc).2
    calc
      _ ≤ (Real.exp (1 / K) - 1) * K := mul_le_mul_of_nonneg_left hmean hnonneg
      _ ≤ (2 / K) * K := mul_le_mul_of_nonneg_right hsmall hK₀.le
      _ = 2 := div_mul_cancel₀ _ hK₀.ne'
  have hE : (∫ x, Real.exp (X x / (c * K)) ∂μ) ≤ Real.exp (2 / c) := by
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (hmom.trans hb)
  have hpoint (x : Ω) :
      (X x) ^ 2 ≤ (2 * (c * K) ^ 2) * Real.exp (X x / (c * K)) := by
    have h := Real.pow_div_factorial_le_exp _ (div_nonneg (hX x) ht.le) 2
    norm_num at h
    calc
      _ = (2 * (c * K) ^ 2) * ((X x / (c * K)) ^ 2 / 2) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  calc
    _ ≤ ∫ x, (2 * (c * K) ^ 2) * Real.exp (X x / (c * K)) ∂μ :=
      integral_mono_of_nonneg (ae_of_all μ fun _ => sq_nonneg _) (hexp.const_mul _)
        (ae_of_all μ hpoint)
    _ = (2 * (c * K) ^ 2) * ∫ x, Real.exp (X x / (c * K)) ∂μ := integral_const_mul _ _
    _ ≤ (2 * (c * K) ^ 2) * Real.exp (2 / c) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring

/-- Transfer a deterministic finite cover to an expected count. The comparisons may
depend on geometry. No independence across the covering windows is needed. -/
theorem mean_le_of_cover {J : Type*} [Fintype J] (μ : Measure Ω)
    (Y : Ω → ℝ) (X : J → Ω → ℝ) (a : ℝ)
    (hY : ∀ x, 0 ≤ Y x) (hX : ∀ j, Integrable (X j) μ)
    (hcover : ∀ x, Y x ≤ a * ∑ j, X j x) :
    (∫ x, Y x ∂μ) ≤ a * ∑ j, ∫ x, X j x ∂μ := by
  have hs : Integrable (fun x => ∑ j, X j x) μ := integrable_finsetSum _ fun j _ => hX j
  calc
    _ ≤ ∫ x, a * ∑ j, X j x ∂μ :=
      integral_mono_of_nonneg (ae_of_all μ hY) (hs.const_mul a) (ae_of_all μ hcover)
    _ = _ := by rw [integral_const_mul, integral_finsetSum _ (fun j _ => hX j)]

/-- Transfer a deterministic finite cover to a second moment, without independence. -/
theorem second_moment_le_of_cover {J : Type*} [Fintype J] (μ : Measure Ω)
    (Y : Ω → ℝ) (X : J → Ω → ℝ) (a : ℝ)
    (hY : ∀ x, 0 ≤ Y x)
    (hX : ∀ j, Integrable (fun x => (X j x) ^ 2) μ)
    (hcover : ∀ x, Y x ≤ a * ∑ j, X j x) :
    (∫ x, (Y x) ^ 2 ∂μ) ≤ a ^ 2 * Fintype.card J * ∑ j, ∫ x, (X j x) ^ 2 ∂μ := by
  let C := a ^ 2 * (Fintype.card J : ℝ)
  have hs : Integrable (fun x => ∑ j, (X j x) ^ 2) μ := integrable_finsetSum _ fun j _ => hX j
  have hpoint (x : Ω) : (Y x) ^ 2 ≤ C * ∑ j, (X j x) ^ 2 := by
    calc
      _ ≤ (a * ∑ j, X j x) ^ 2 := pow_le_pow_left₀ (hY x) (hcover x) 2
      _ = a ^ 2 * (∑ j, X j x) ^ 2 := mul_pow _ _ _
      _ ≤ _ := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (f := fun _ : J => (1 : ℝ))
          (g := fun j => X j x)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_univ] at h
        simpa [C, mul_assoc] using mul_le_mul_of_nonneg_left h (sq_nonneg a)
  calc
    _ ≤ ∫ x, C * ∑ j, (X j x) ^ 2 ∂μ :=
      integral_mono_of_nonneg (ae_of_all μ fun _ => sq_nonneg _) (hs.const_mul C)
        (ae_of_all μ hpoint)
    _ = _ := by rw [integral_const_mul, integral_finsetSum _ (fun j _ => hX j)]

end Lorentz.LocalCounts
