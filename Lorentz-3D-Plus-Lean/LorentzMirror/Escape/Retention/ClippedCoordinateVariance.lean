import LorentzMirror.Moments.LinePoincare
import Mathlib.Data.Fintype.Prod

open scoped BigOperators

namespace LorentzMirror.Retention

open LorentzMirror.Moments

variable {d : ℕ} {width : Fin d → ℕ}

/-- The site coordinates of a clipped rectangular box, with its actual
width on each axis. -/
abbrev ClippedGrid (width : Fin d → ℕ) := (i : Fin d) → Fin (width i)

private def mix (j : ℕ) (x y : ClippedGrid width) : ClippedGrid width :=
  fun i => if i.val < j then y i else x i

private theorem mix_step (j : Fin d) (x y : ClippedGrid width) :
    mix (j.val + 1) x y = Function.update (mix j.val x y) j (y j) := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [mix]
  · have he : i.val < j.val + 1 ↔ i.val < j.val := by
      have hv : i.val ≠ j.val := fun h => hi (Fin.ext h)
      omega
    simp [mix, he, Function.update_of_ne hi]

private theorem sum_mix (j : ℕ) (f : ClippedGrid width → ℝ) :
    (∑ x : ClippedGrid width, ∑ y : ClippedGrid width, f (mix j x y)) =
      Fintype.card (ClippedGrid width) * ∑ x, f x := by
  classical
  let swap (z : ClippedGrid width × ClippedGrid width) := (mix j z.1 z.2, mix j z.2 z.1)
  have hi : Function.Involutive swap := by
    intro z
    apply Prod.ext <;> funext i <;> by_cases h : i.val < j <;> simp [swap, mix, h]
  let p := hi.toPerm swap
  have he := Equiv.sum_comp p (fun z : ClippedGrid width × ClippedGrid width => f z.1)
  change (∑ z : ClippedGrid width × ClippedGrid width, f (mix j z.1 z.2)) =
    (∑ z : ClippedGrid width × ClippedGrid width, f z.1) at he
  simpa [Fintype.sum_prod_type, Finset.mul_sum, mul_comm] using he

/-- Coordinate-wise replacement on a full cell grid. If each (z_i)
is constant along the lattice lines parallel to axis (i), the
global variance of (g) is bounded using the deviations from those
line fields. The constant depends only on the number of axes. -/
theorem clipped_coordinate_variance (hwidth : ∀ i, 0 < width i) (g : ClippedGrid width → ℝ) (z : Fin d → ClippedGrid width → ℝ)
    (constantOnLines : ∀ i x y, z i (Function.update x i y) = z i x) :
    (∑ x : ClippedGrid width, (g x - (∑ y, g y) / Fintype.card (ClippedGrid width)) ^ 2) ≤
      2 * (d : ℝ) * ∑ i, ∑ x, (g x - z i x) ^ 2 := by
  classical
  let N : ℝ := Fintype.card (ClippedGrid width)
  have hN : 0 < N := by
    haveI : Nonempty (ClippedGrid width) := ⟨fun i => ⟨0,hwidth i⟩⟩
    change (0 : ℝ) < (Fintype.card (ClippedGrid width) : ℝ)
    exact Nat.cast_pos.mpr Fintype.card_pos
  let error (i : Fin d) (x : ClippedGrid width) := (g x - z i x) ^ 2
  have htel (x y : ClippedGrid width) :
      (g y - g x) ^ 2 ≤ d * ∑ j : Fin d, (g (mix (j.val + 1) x y) - g (mix j x y)) ^ 2 := by
    have hzero : mix 0 x y = x := by funext i; simp [mix]
    have hd : mix d x y = y := by funext i; simp [mix, i.isLt]
    have h := line_sq_difference_le d (fun j => g (mix j x y))
      (i := d) (j := 0) le_rfl (Nat.zero_le _)
    rwa [hzero, hd, ← Fin.sum_univ_eq_sum_range] at h
  have hs (j : Fin d) (x y : ClippedGrid width) :
      (g (mix (j.val + 1) x y) - g (mix j x y)) ^ 2 ≤
        2 * (error j (mix (j.val + 1) x y) + error j (mix j x y)) := by
    have he : z j (mix (j.val + 1) x y) = z j (mix j x y) := by
      rw [mix_step, constantOnLines]
    dsimp [error]
    rw [he]
    nlinarith [sq_nonneg (g (mix (j.val + 1) x y) + g (mix j x y) - 2 * z j (mix j x y))]
  have hsum : (∑ x : ClippedGrid width, ∑ y : ClippedGrid width, (g y - g x) ^ 2) ≤
      4 * N * d * ∑ j, ∑ x, error j x := by
    calc
      _ ≤ ∑ x : ClippedGrid width, ∑ y : ClippedGrid width,
        (d : ℝ) * ∑ j : Fin d, 2 * (error j (mix (j.val + 1) x y) + error j (mix j x y)) := by
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => (htel x y).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hs j x y) (Nat.cast_nonneg _))
      _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        have hi (o : Fin d → ℕ) : (∑ x : ClippedGrid width, ∑ y : ClippedGrid width, ∑ j, error j (mix (o j) x y)) =
            N * ∑ j, ∑ x, error j x := by
          calc
            _ = ∑ x : ClippedGrid width, ∑ j : Fin d, ∑ y : ClippedGrid width, error j (mix (o j) x y) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ j : Fin d, ∑ x : ClippedGrid width, ∑ y : ClippedGrid width, error j (mix (o j) x y) :=
              Finset.sum_comm
            _ = _ := by simp_rw [sum_mix]; exact (Finset.mul_sum _ _ _).symm
        rw [hi, hi]
        ring
  have he : (∑ x : ClippedGrid width, ∑ y : ClippedGrid width, (g y - g x) ^ 2) =
      2 * N * ∑ x, (g x - (∑ y, g y) / N) ^ 2 := by
    let m := (∑ y, g y) / N
    have hz : ∑ y, (g y - m) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (∑ y, g y) - N * m = 0
      dsimp [m]
      field_simp
      ring
    have hsq (x y : ClippedGrid width) : (g y - g x) ^ 2 =
        (g y - m) ^ 2 + (g x - m) ^ 2 - 2 * (g x - m) * (g y - m) := by ring
    simp only [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hz,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change N * _ + N * _ = 2 * N * _
    ring
  rw [he] at hsum
  apply le_of_mul_le_mul_left _ (show 0 < 2 * N by positivity)
  convert hsum using 1 <;> ring

end LorentzMirror.Retention
