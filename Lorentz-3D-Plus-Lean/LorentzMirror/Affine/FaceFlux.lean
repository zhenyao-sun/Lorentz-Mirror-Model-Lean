import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace LorentzMirror.Affine

/-- Telescoping a test over successive crossings keeps every reversal and
returns the drop between the actual first and last cells. -/
theorem sum_cell_drops (test : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (test j - test (j + 1))) = test 0 - test n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

variable {R : Type*} [Fintype R]

/-- There are `n r` links in a full row, with an exterior value at each
end. Constants may depend on the coordinate row. Their total action is zero
even when the flux is zero on an outer link. -/
theorem center_full_rows (n : R → ℕ) (test flux : R → ℕ → ℝ) (mean : R → ℝ)
    (hfirst : ∀ r, test r 0 = 0) (hlast : ∀ r, test r (n r) = 0) :
    (∑ r, ∑ j ∈ Finset.range (n r), flux r j * (test r j - test r (j + 1))) =
      ∑ r, ∑ j ∈ Finset.range (n r), (flux r j - mean r) *
        (test r j - test r (j + 1)) := by
  apply Finset.sum_congr rfl
  intro r _
  have hz : (∑ j ∈ Finset.range (n r), mean r * (test r j - test r (j + 1))) = 0 := by
    rw [← Finset.mul_sum, sum_cell_drops, hfirst r, hlast r, sub_self, mul_zero]
  simp only [sub_mul, Finset.sum_sub_distrib, hz, sub_zero]

variable {F : Type*} [Fintype F]

/-- Weighted face-energy comparison for the centered flux and a cell test. -/
theorem weighted_face_flux_bound (centered drop weight : F → ℝ)
    (hw : ∀ f, 0 < weight f) :
    (∑ f, centered f * drop f)^2 ≤
      (∑ f, weight f * centered f ^ 2) * (∑ f, drop f ^ 2 / weight f) := by
  let u (f : F) := √(weight f) * centered f
  let v (f : F) := drop f / √(weight f)
  have hmul (f : F) : u f * v f = centered f * drop f := by
    dsimp [u, v]
    field_simp [(Real.sqrt_pos.2 (hw f)).ne']
  have hu (f : F) : u f ^ 2 = weight f * centered f ^ 2 := by
    simp [u, mul_pow, Real.sq_sqrt (hw f).le]
  have hv (f : F) : v f ^ 2 = drop f ^ 2 / weight f := by
    simp [v, div_pow, Real.sq_sqrt (hw f).le]
  simpa only [hmul, hu, hv] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

end LorentzMirror.Affine
