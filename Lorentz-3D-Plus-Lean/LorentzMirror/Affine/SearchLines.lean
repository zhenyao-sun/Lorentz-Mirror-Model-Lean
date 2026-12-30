import LorentzMirror.Foundation.Model
import Mathlib.Data.Finset.Card

open Set

namespace LorentzMirror.Affine

variable {d : ℕ}

/-- The physical lattice sites on a coordinate line. -/
def axisLine (i : Fin d) (origin : Site d) : Set (Site d) :=
  {x | ∀ j, j ≠ i → x j = origin j}

theorem parallel_lines_eq_of_meet {i : Fin d} {a b x : Site d}
    (ha : x ∈ axisLine i a) (hb : x ∈ axisLine i b) :
    axisLine i a = axisLine i b := by
  ext y
  constructor
  · intro hy j hj
    exact (hy j hj).trans ((ha j hj).symm.trans (hb j hj))
  · intro hy j hj
    exact (hy j hj).trans ((hb j hj).symm.trans (ha j hj))

/-- An old transverse line forbids at most one new queried site. -/
theorem transverse_intersection_subsingleton {i j : Fin d} (hij : i ≠ j) (a b : Site d) :
    (axisLine i a ∩ axisLine j b).Subsingleton := by
  intro x hx y hy
  funext k
  by_cases hk : k = i
  · subst k
    exact (hx.2 i hij).trans (hy.2 i hij).symm
  · exact (hx.1 k hk).trans (hy.1 k hk).symm

/-- If the coordinate of a new mark in the direction of its arrival is fresh,
any transverse line born there contains no previously discovered mark. -/
theorem transverse_line_avoids_discovered (old : Set (Site d)) {a : Site d}
    {arrival transverse : Fin d} (hne : arrival ≠ transverse)
    (hfresh : ∀ x ∈ old, x arrival ≠ a arrival) : Disjoint old (axisLine transverse a) := by
  rw [Set.disjoint_left]
  exact fun _ hxOld hxLine => hfresh _ hxOld (hxLine _ hne)

/-- Previously inspected sites on finitely many transverse lines can remove
at most one site per registered line from a fresh search. The lines may
intersect each other. -/
theorem transverse_loss_bound {L : Type*} (registered : Finset L) (axis : Fin d)
    (origin : Site d) (direction : L → Fin d) (base : L → Site d)
    (transverse : ∀ line ∈ registered, axis ≠ direction line)
    (inspected : Finset (Site d))
    (hline : ∀ x ∈ inspected, x ∈ axisLine axis origin)
    (hcovered : ∀ x ∈ inspected, ∃ line ∈ registered, x ∈ axisLine (direction line) (base line)) :
    inspected.card ≤ registered.card := by
  classical
  by_cases hnonempty : inspected.Nonempty
  · choose owner howner hmem using hcovered
    obtain ⟨x₀, hx₀⟩ := hnonempty
    let pick (x : Site d) := if hx : x ∈ inspected then owner x hx else owner x₀ hx₀
    refine Finset.card_le_card_of_injOn pick (fun x hx => ?_) ?_
    · change x ∈ inspected at hx
      change pick x ∈ registered
      simpa only [pick, dite_eq_left hx] using howner x hx
    · intro x hx y hy hxy
      change x ∈ inspected at hx
      change y ∈ inspected at hy
      have he : owner x hx = owner y hy := by simpa only [pick, dite_eq_left hx, dite_eq_left hy] using hxy
      have hmy : y ∈ axisLine (direction (owner x hx)) (base (owner x hx)) := by
        rw [he]
        exact hmem y hy
      exact transverse_intersection_subsingleton (transverse _ (howner x hx)) _ _
        ⟨hline x hx, hmem x hx⟩ ⟨hline y hy, hmy⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hnonempty, Finset.card_empty]
    exact Nat.zero_le _

end LorentzMirror.Affine
