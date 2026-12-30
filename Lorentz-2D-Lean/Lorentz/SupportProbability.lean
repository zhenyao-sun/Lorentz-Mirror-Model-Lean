module

public import Lorentz.SupportingGrid
public import Lorentz.RankedSwitchBounds
import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

namespace Lorentz.Geometry

open MeasureTheory
open scoped ENNReal BigOperators

/-- Finite energy is a finite real constant whenever every pairing has
positive probability. -/
theorem finiteEnergy_ne_top (q : ℝ) (hq : 0 < q ∧ q < 1) : finiteEnergy q ≠ ∞ := by
  unfold finiteEnergy
  exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
    (lt_min (sub_pos.mpr hq.2) (half_pos hq.1))).ne'

/-- Convert the weighted switch count to the probability of the good part
of the rank event. The contact lower bound is expressed at packing scale K. -/
theorem measureReal_le_of_support_weight {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (E : Set α)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (m N d : ℕ) {k b ρ D : ℝ}
    (hk : 0 < k) (hρ : 0 < ρ) (hcount : ρ * k ≤ m) (hN : (N : ℝ) ≤ D * b)
    (hweight : (m : ℝ≥0∞) * μ E ≤ (d : ℝ≥0∞) * finiteEnergy q * (N : ℝ≥0∞)) :
    μ.real E ≤ ((d : ℝ) * (finiteEnergy q).toReal * D / ρ) * (b/k) := by
  have htop : (d : ℝ≥0∞) * finiteEnergy q * (N : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) (finiteEnergy_ne_top q hq))
      (ENNReal.natCast_ne_top N)
  have h := ENNReal.toReal_mono htop hweight
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  change (m : ℝ) * μ.real E ≤ _ at h
  have hμ : 0 ≤ μ.real E := measureReal_nonneg
  have hE : 0 ≤ (d : ℝ) * (finiteEnergy q).toReal := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hmono : ρ * k * μ.real E ≤ (d : ℝ) * (finiteEnergy q).toReal * (D * b) :=
    (mul_le_mul_of_nonneg_right hcount hμ).trans (h.trans (mul_le_mul_of_nonneg_left hN hE))
  have ht : μ.real E * (ρ*k) ≤ (d : ℝ) * (finiteEnergy q).toReal * (D*b) := by
    simpa only [mul_comm (μ.real E)] using hmono
  have hg := (le_div_iff₀ (show 0 < ρ * k by positivity)).mpr ht
  convert hg using 1
  field_simp

/-- A quadratic catalog failure probability can be absorbed in the linear
per-rank bound in the regime B ≤ K. -/
theorem quadratic_exp_le_ratio {a B K : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hBK : B ≤ K)
    (hK : 0 < K) : B^2 * Real.exp (-a*K) ≤ (4/a^2) * (B/K) := by
  have h := Real.add_one_le_exp (a*K/2)
  have hhalf : 0 ≤ a*K/2 := by positivity
  have hle : a*K/2 ≤ Real.exp (a*K/2) := by linarith
  have hs := pow_le_pow_left₀ hhalf hle 2
  rw [pow_two (Real.exp (a*K/2)), ← Real.exp_add] at hs
  have he : a*K/2 + a*K/2 = a*K := by ring
  rw [he] at hs
  have ht : (a*K)^2 ≤ 4 * Real.exp (a*K) := by nlinarith only [hs]
  have he₀ : 0 ≤ Real.exp (-a*K) := Real.exp_nonneg _
  have hKbound : K^2 * Real.exp (-a*K) ≤ 4/a^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
    have hn := mul_le_mul_of_nonneg_right ht he₀
    have he₁ : Real.exp (a*K) * Real.exp (-a*K) = 1 := by
      rw [← Real.exp_add, show a*K + -a*K = 0 by ring, Real.exp_zero]
    calc
      _ = (a*K)^2 * Real.exp (-a*K) := by ring
      _ ≤ 4 * (Real.exp (a*K) * Real.exp (-a*K)) := by simpa only [mul_assoc] using hn
      _ = 4 := by rw [he₁, mul_one]
  calc
    _ = (B/K) * (B*K * Real.exp (-a*K)) := by field_simp
    _ ≤ (B/K) * (K^2 * Real.exp (-a*K)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hBK hK.le) he₀) (div_nonneg hB hK.le)
    _ ≤ _ := by
      rw [mul_comm (4/a^2)]
      exact mul_le_mul_of_nonneg_left hKbound (div_nonneg hB hK.le)

/-- Union over all boundedly many supporting templates, followed by the
finite-energy bound on the part where the supporting returns are available. -/
theorem measureReal_rank_event_le_of_catalog {α T : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (event good : Set α) (templates : Finset T)
    (bad : T → Set α) {A a D R B K : ℝ}
    (hA : 0 ≤ A) (ha : 0 < a) (hD : 0 ≤ D) (hB : 0 ≤ B) (hBK : B ≤ K) (hK : 0 < K)
    (hcard : (templates.card : ℝ) ≤ D * B^2)
    (hbad : ∀ t ∈ templates, μ.real (bad t) ≤ A * Real.exp (-a*K))
    (hcover : event ⊆ good ∪ ⋃ t ∈ templates, bad t)
    (hgood : μ.real good ≤ R * (B/K)) :
    μ.real event ≤ (R + 4*D*A/a^2) * (B/K) := by
  have hfail : μ.real (⋃ t ∈ templates, bad t) ≤
      D * A * (B^2 * Real.exp (-a*K)) := by
    calc
      _ ≤ ∑ t ∈ templates, μ.real (bad t) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _t ∈ templates, A * Real.exp (-a*K) := Finset.sum_le_sum hbad
      _ = (templates.card : ℝ) * (A * Real.exp (-a*K)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D*B^2) * (A * Real.exp (-a*K)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have hratio := mul_le_mul_of_nonneg_left (quadratic_exp_le_ratio ha hB hBK hK)
    (mul_nonneg hD hA)
  have hm := (measureReal_mono (μ := μ) hcover).trans (measureReal_union_le good (⋃ t ∈ templates, bad t))
  calc
    _ ≤ μ.real good + μ.real (⋃ t ∈ templates, bad t) := hm
    _ ≤ R * (B/K) + D * A * (B^2 * Real.exp (-a*K)) := add_le_add hgood hfail
    _ ≤ R * (B/K) + D * A * ((4/a^2) * (B/K)) := add_le_add_right hratio _
    _ = _ := by ring

end Lorentz.Geometry
