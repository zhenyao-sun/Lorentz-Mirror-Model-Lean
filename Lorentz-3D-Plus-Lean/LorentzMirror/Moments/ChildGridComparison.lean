import LorentzMirror.Escape.Retention.GridDetourCurrent

open scoped BigOperators
open SimpleGraph LorentzMirror.Retention

namespace LorentzMirror.Moments

open Classical in
/-- The potential drop between surviving children can be tested against
the exact detour current in their defective rectangle. Here the energy is
on the actual surviving child links. -/
theorem surviving_child_sq_drop (a b n : ℕ) (ha : 3 ≤ a) (hb : 2 ≤ b)
    (deleted : Finset (Fin a × GridCoordinates b (n + 2))) (hd : deleted.card ≤ 2) :
    let H := (pathGraph a □ gridCoordinatesGraph b (n + 2)).induce {x | x ∉ deleted}
    ∀ (u : {x // x ∉ deleted} → ℝ) (x y : {x // x ∉ deleted}),
      (u x - u y) ^ 2 ≤ ((2 * a + (n + 2) * (b - 1) : ℕ) : ℝ) *
        ∑ e : H.edgeSet, (u (SimpleGraphCurrent.edgeTail H e) -
          u (SimpleGraphCurrent.edgeHead H e)) ^ 2 := by
  intro H u x y
  have hJ := rectangularGrid_delete_two_current a b n ha hb deleted hd x y
  obtain ⟨J, hdiv, hnorm⟩ := hJ
  have hs := currentDivergence_energy (SimpleGraphCurrent.edgeTail H)
    (SimpleGraphCurrent.edgeHead H) J u
  have hsum : (∑ v, currentDivergence (SimpleGraphCurrent.edgeTail H)
      (SimpleGraphCurrent.edgeHead H) J v * u v) = u x - u y := by
    have hv (v : {x // x ∉ deleted}) :
        currentDivergence (SimpleGraphCurrent.edgeTail H) (SimpleGraphCurrent.edgeHead H) J v =
          (if x = v then 1 else 0) - (if y = v then 1 else 0) := hdiv v
    simp only [hv, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    simp
  rw [hsum] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hnorm (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end LorentzMirror.Moments
