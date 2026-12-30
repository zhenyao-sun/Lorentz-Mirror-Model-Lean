module

public import Lorentz.ScalePieces
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace Lorentz.Geometry

/-- Regularity with exponent one, written without division. -/
def RegularOne (packing : ℕ → ℝ) (v : ℕ) : Prop :=
  ∀ u ≤ v, (2 : ℝ)^u * packing u ≤ 2^v * packing v

/-- Maximizing the scaled packing up to the final index supplies a regular
index. A backward comparison proved only at that index extends to every
index in the range, regardless of which side of the maximum it lies on. -/
theorem backward_comparison_of_regularOne (packing : ℕ → ℝ) (C : ℝ)
    (h : ∀ u v, u ≤ v → RegularOne packing u →
      (2 : ℝ)^u * packing u ≤ C * (2^v * packing v)) :
    ∀ u v, u ≤ v → (2 : ℝ)^u * packing u ≤ C * (2^v * packing v) := by
  intro u v huv
  have hn : (Finset.Iic v).Nonempty := ⟨v, Finset.mem_Iic.mpr le_rfl⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.Iic v)
    (fun j ↦ (2 : ℝ)^j * packing j) hn
  refine (hmax u (Finset.mem_Iic.mpr huv)).trans (h i v (Finset.mem_Iic.mp hi) ?_)
  intro j hj
  exact hmax j (Finset.mem_Iic.mpr (hj.trans (Finset.mem_Iic.mp hi)))

theorem sum_dyadic_reverse_Icc (l a : ℕ) (hl : l ≤ a) :
    ∑ i ∈ Finset.Icc l a, (2 : ℝ) ^ (a - i) = 2 ^ (a - l + 1) - 1 := by
  have hinj : (↑(Finset.Icc l a) : Set ℕ).InjOn (fun i ↦ a - i) := by
    intro i hi j hj he
    change i ∈ Finset.Icc l a at hi
    change j ∈ Finset.Icc l a at hj
    have hi' := (Finset.mem_Icc.mp hi).2
    have hj' := (Finset.mem_Icc.mp hj).2
    change a - i = a - j at he
    omega
  have him : (Finset.Icc l a).image (fun i ↦ a - i) = Finset.range (a - l + 1) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hn⟩, rfl⟩
      omega
    · intro hx
      exact ⟨a - x, ⟨by omega, Nat.sub_le _ _⟩, by omega⟩
  rw [← Finset.sum_image hinj, him]
  have hg := geom_sum_mul (2 : ℝ) (a - l + 1)
  norm_num at hg
  exact hg

/-- The low-scale part of the collision charge sums geometrically using
the forward packing comparison. -/
theorem collision_reciprocal_sum_below (packing : ℕ → ℝ) (C : ℝ)
    (l a : ℕ) (hl : l ≤ a) (hpos : ∀ i, 0 < packing i) (hC : 0 ≤ C)
    (hforward : ∀ i ∈ Finset.Icc l a, packing a ≤ C * 2 ^ (a - i) * packing i) :
    ∑ i ∈ Finset.Icc l a, (packing i)⁻¹ ≤
      (C / packing a) * 2 ^ (a - l + 1) := by
  calc
    _ ≤ ∑ i ∈ Finset.Icc l a, (C / packing a) * 2 ^ (a - i) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [← one_div, div_le_iff₀ (hpos i)]
      calc
        (1 : ℝ) = packing a / packing a := (div_self (hpos a).ne').symm
        _ ≤ (C * 2 ^ (a - i) * packing i) / packing a :=
          div_le_div_of_nonneg_right (hforward i hi) (hpos a).le
        _ = _ := by ring
    _ = (C / packing a) * (2 ^ (a - l + 1) - 1) := by
      rw [← Finset.mul_sum, sum_dyadic_reverse_Icc l a hl]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (div_nonneg hC (hpos a).le)

end Lorentz.Geometry
