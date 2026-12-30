module

public import Lorentz.ErasedWalk

@[expose] public section

namespace Lorentz.Geometry

/-- Close an excursion along a horizontal external line. -/
def westClosure (v : Vertex) : ℕ → List Dart
  | 0 => []
  | n+1 =>
    let d : Dart := ⟨v, .west⟩
    d :: westClosure d.head n

theorem westClosure_walk (v : Vertex) (n : ℕ) :
    EdgeWalk v (westClosure v n) (v.1 - (n : ℤ), v.2) := by
  induction n generalizing v with
  | zero => simpa [westClosure] using EdgeWalk.nil v
  | succ n ih =>
    let d : Dart := ⟨v, .west⟩
    have hi := EdgeWalk.cons (d := d) (ih d.head)
    simpa [westClosure, d, Dart.head, Direction.step, sub_eq_add_neg,
      Nat.cast_succ, add_assoc, add_comm, add_left_comm] using hi

theorem westClosure_same_row (v : Vertex) (n : ℕ) :
    ∀ d ∈ westClosure v n, d.tail.2 = v.2 ∧ d.head.2 = v.2 := by
  induction n generalizing v with
  | zero => simp [westClosure]
  | succ n ih =>
    let d : Dart := ⟨v, .west⟩
    intro e he
    change e ∈ d :: westClosure d.head n at he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨rfl, by simp [d, Dart.head, Direction.step]⟩
    · have hh : d.head.2 = v.2 := by simp [d, Dart.head, Direction.step]
      obtain ⟨h₁, h₂⟩ := ih d.head e he
      exact ⟨h₁.trans hh, h₂.trans hh⟩

private theorem leftRowSum_zero {l : List Dart} (x y : ℤ)
    (h : ∀ d ∈ l, (y < d.tail.2 ↔ y < d.head.2)) :
    (l.map (leftRowCrossing x y)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have he := h d (by simp)
    have hd : rowCrossing y d = 0 := by
      by_cases ht : y < d.tail.2
      · simp [rowCrossing, rowSide, ht, he.mp ht, zmodTwo_add_self]
      · have hn : ¬y < d.head.2 := fun h ↦ ht (he.mpr h)
        simp [rowCrossing, rowSide, ht, hn]
    simp [leftRowCrossing, hd, ih (fun a ha ↦ h a (List.mem_cons_of_mem _ ha))]

/-- The supporting U-return separates a near extremum from an arc endpoint
above the tube. Since the original arc stays on the inner side of the
external line, its forced contour contact is with the U-return itself. -/
theorem supportTube_return_meets_arc_of_offset {u v p q : Vertex} {route arc : List Dart}
    (hroute : EdgeWalk u route v) (harc : EdgeWalk p arc q)
    (s xOrigin yOrigin : ℝ) (hs : 0 < s) (hline : u.2 = v.2)
    (hbase : u.1 ≤ p.1 ∧ u.2 ≤ p.2 ∧ p.1 < v.1)
    (hoffset : |(p.1 : ℝ) + 1/2 - xOrigin| ≤ 2 * s)
    (hrow : (p.2 : ℝ) - yOrigin < 21 * s / 4)
    (htube : ∀ d ∈ route, supportTube s
      ((d.point (1/2)).1 - xOrigin, (d.point (1/2)).2 - yOrigin))
    (hfar : ∀ d ∈ route, d.tail.2 ≤ q.2 ∧ d.head.2 ≤ q.2)
    (hinner : ∀ d ∈ arc, u.2 < d.tail.2 ∧ u.2 < d.head.2) :
    ∃ a ∈ route, ∃ b ∈ arc, a.tail = b.tail ∨ a.tail = b.head ∨ a.head = b.tail ∨ a.head = b.head := by
  let n := (v.1-u.1).toNat
  let close := westClosure v n
  have hn : (n : ℤ) = v.1-u.1 := Int.toNat_of_nonneg (by omega)
  have hclose : EdgeWalk v close u := by
    have he : (v.1-(n : ℤ), v.2) = u := Prod.ext (by dsimp; omega) hline.symm
    exact he ▸ westClosure_walk v n
  have hloop := hroute.append hclose
  have hzero (x y : ℤ) : (close.map (leftRowCrossing x y)).sum = 0 := by
    apply leftRowSum_zero
    intro d hd
    obtain ⟨h₁, h₂⟩ := westClosure_same_row v n d hd
    rw [h₁, h₂]
  have hone : contourParity (route ++ close) p = 1 := by
    unfold contourParity
    rw [List.map_append, List.sum_append, hzero, add_zero]
    exact route_left_row_parity hroute p.1 p.2 ⟨hbase.1, hbase.2.1⟩ hbase.2.2
      (fun d hd ↦ supportTube_dart_no_lower_bridge_of_offset hs hoffset hrow d (htube d hd))
  have hnil : contourParity (route ++ close) q = 0 := by
    unfold contourParity
    rw [List.map_append, List.sum_append, hzero, add_zero]
    exact leftRowSum_zero _ _ (fun d hd ↦
      iff_of_false (not_lt_of_ge (hfar d hd).1) (not_lt_of_ge (hfar d hd).2))
  obtain ⟨a, ha, b, hb, hm⟩ := closed_walk_parity_separates hloop harc
    (by rw [hone, hnil]; decide)
  rcases List.mem_append.mp ha with hra | hca
  · exact ⟨a, hra, b, hb, hm⟩
  · obtain ⟨h₁, h₂⟩ := westClosure_same_row v n a hca
    obtain ⟨hi₁, hi₂⟩ := hinner b hb
    rw [hline] at hi₁ hi₂
    exfalso
    rcases hm with he | he | he | he
    · have hh := congrArg Prod.snd he; omega
    · have hh := congrArg Prod.snd he; omega
    · have hh := congrArg Prod.snd he; omega
    · have hh := congrArg Prod.snd he; omega

/-- The centered form is the case where the tube origin lies on the tested divider. -/
theorem supportTube_return_meets_arc {u v p q : Vertex} {route arc : List Dart}
    (hroute : EdgeWalk u route v) (harc : EdgeWalk p arc q)
    (s yOrigin : ℝ) (hs : 0 < s) (hline : u.2 = v.2)
    (hbase : u.1 ≤ p.1 ∧ u.2 ≤ p.2 ∧ p.1 < v.1)
    (hrow : (p.2 : ℝ) - yOrigin < 21 * s / 4)
    (htube : ∀ d ∈ route, supportTube s
      ((d.point (1/2)).1 - ((p.1 : ℝ) + 1/2), (d.point (1/2)).2 - yOrigin))
    (hfar : ∀ d ∈ route, d.tail.2 ≤ q.2 ∧ d.head.2 ≤ q.2)
    (hinner : ∀ d ∈ arc, u.2 < d.tail.2 ∧ u.2 < d.head.2) :
    ∃ a ∈ route, ∃ b ∈ arc, a.tail = b.tail ∨ a.tail = b.head ∨ a.head = b.tail ∨ a.head = b.head :=
  supportTube_return_meets_arc_of_offset hroute harc s _ yOrigin hs hline hbase
    (by simpa using hs.le) hrow htube hfar hinner

end Lorentz.Geometry
