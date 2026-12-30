import LorentzMirror.Affine.RoutedCellFlux

namespace LorentzMirror.Affine

open Moments

variable {d : ℕ}

/-- Grid label with an arbitrary translated origin and positive integer
side length. Euclidean division also labels sites on the negative side. -/
def gridCell (origin : Site d) (B : ℤ) (x : Site d) : Site d :=
  fun k => (x k - origin k) / B

private theorem ediv_add_one_bounds (B x : ℤ) (hB : 0 < B) :
    x / B ≤ (x + 1) / B ∧ (x + 1) / B ≤ x / B + 1 := by
  refine ⟨Int.ediv_le_ediv hB (by omega), ?_⟩
  have h := Int.ediv_le_ediv hB (show x + 1 ≤ x + B by omega)
  rwa [Int.add_ediv_of_dvd_right (dvd_refl B), Int.ediv_self hB.ne'] at h

/-- One positive or negative physical step either stays in the same cell
or crosses exactly one cell face in its own signed direction. -/
theorem gridCell_add_port (origin : Site d) (B : ℤ) (hB : 0 < B) (x : Site d) (v : Port d) :
    gridCell origin B (x + v.displacement) = gridCell origin B x ∨
      gridCell origin B (x + v.displacement) = gridCell origin B x + v.displacement := by
  let i := v.1
  have hsame (j : Fin d) (hj : j ≠ i) :
      gridCell origin B (x + v.displacement) j = gridCell origin B x j := by
    simp [gridCell, Port.displacement, i, hj]
  have hstep : gridCell origin B (x + v.displacement) i = gridCell origin B x i ∨
      gridCell origin B (x + v.displacement) i = gridCell origin B x i + v.displacement i := by
    rcases v with ⟨j, b⟩
    let y := x j - origin j
    cases b
    · have hy := ediv_add_one_bounds B (y - 1) hB
      rw [sub_add_cancel] at hy
      change (x j + (if j = j then (if false then 1 else -1) else 0) - origin j) / B = y / B ∨
        (x j + (if j = j then (if false then 1 else -1) else 0) - origin j) / B =
          y / B + (if j = j then (if false then 1 else -1) else 0)
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [show x j + -1 - origin j = y - 1 by dsimp [y]; omega]
      omega
    · have hy := ediv_add_one_bounds B y hB
      have hh : x j + 1 - origin j = y + 1 := by dsimp [y]; omega
      simpa only [gridCell, Port.displacement, i, Pi.add_apply, ↓reduceIte, hh] using
        (show (y + 1) / B = y / B ∨ (y + 1) / B = y / B + 1 by omega)
  rcases hstep with hi | hi
  · left
    funext j
    by_cases hj : j = i
    · subst j
      exact hi
    · exact hsame j hj
  · right
    funext j
    by_cases hj : j = i
    · subst j
      exact hi
    · simpa [Pi.add_apply, Port.displacement, i, hj] using hsame j hj

/-- Interior-to-interior elementary crossings in the actual cut graph have
the same signed cell-face property. The proof uses the physical crossing,
and no surrogate rule for compressed jumps. -/
theorem gridCell_actual_cross (V : Moments.CutVolume d) (origin : Site d)
    (B : ℤ) (hB : 0 < B) {x y : V.PortAt}
    (h : V.cross (.inl x) = .inl y) :
    gridCell origin B y.1.val = gridCell origin B x.1.val ∨
      gridCell origin B y.1.val = gridCell origin B x.1.val + x.2.displacement := by
  classical
  by_cases hn : V.IsTerminated x
  · simp [Moments.CutVolume.cross, hn] at h
  · have he : y.1.val = x.neighbor := by
      rw [Moments.CutVolume.cross, dite_eq_right hn] at h
      exact (congrArg (fun z : V.PortAt => z.1.val) (Sum.inl.inj h)).symm
    rw [he]
    exact gridCell_add_port origin B hB x.1.val x.2

end LorentzMirror.Affine
