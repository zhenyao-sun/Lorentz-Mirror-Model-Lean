module

public import Lorentz.CollisionGeometry

@[expose] public section

namespace Lorentz.Geometry

def cornerLabel (x y : ℤ) (v : Vertex) : ZMod 2 :=
  if v.1 ≤ x ∧ v.2 ≤ y then 1 else 0

def leftRowCrossing (x y : ℤ) (d : Dart) : ZMod 2 :=
  if d.tail.1 ≤ x then rowCrossing y d else 0

/-- When the vertical divider can only be crossed above the tested row,
a change of lower-left quadrant is exactly a left-row crossing. -/
theorem leftRowCrossing_eq_label (x y : ℤ) (d : Dart)
    (hbridge : (d.tail.1 ≤ x ↔ ¬ d.head.1 ≤ x) → y < d.tail.2) :
    leftRowCrossing x y d = cornerLabel x y d.tail + cornerLabel x y d.head := by
  by_cases ht : d.tail.1 ≤ x <;> by_cases hh : d.head.1 ≤ x
  · have hcomp (v : Vertex) : (if v.2 ≤ y then (1 : ZMod 2) else 0) =
          1 + rowSide y v := by
        by_cases h : y < v.2
        · simp [rowSide, h, not_le_of_gt h, zmodTwo_add_self]
        · simp [rowSide, h, le_of_not_gt h]
    simp only [leftRowCrossing, cornerLabel, ht, hh, ite_true, true_and, rowCrossing, hcomp]
    rw [show (1 + rowSide y d.tail) + (1 + rowSide y d.head) =
      (1 + 1) + (rowSide y d.tail + rowSide y d.head) by abel, zmodTwo_add_self, zero_add]
  · have hy := hbridge (by simp [ht, hh])
    have hs := dart_same_x_or_same_y d
    have hyy : d.tail.2 = d.head.2 := by rcases hs with hs | hs <;> omega
    simp [leftRowCrossing, cornerLabel, rowCrossing, rowSide, ht, hh, hy, ← hyy,
      zmodTwo_add_self]
  · have hy := hbridge (by simp [ht, hh])
    have hs := dart_same_x_or_same_y d
    have hyy : d.tail.2 = d.head.2 := by rcases hs with hs | hs <;> omega
    simp [leftRowCrossing, cornerLabel, ht, hh, hy, ← hyy]
  · simp [leftRowCrossing, cornerLabel, ht, hh]

theorem EdgeWalk.leftRowCrossing_sum_of_labels {u v : Vertex} {route : List Dart}
    (hwalk : EdgeWalk u route v) (x y : ℤ)
    (hlabels : ∀ d ∈ route,
      leftRowCrossing x y d = cornerLabel x y d.tail + cornerLabel x y d.head) :
    (route.map (leftRowCrossing x y)).sum = cornerLabel x y u + cornerLabel x y v := by
  induction hwalk with
  | nil _ => simp [zmodTwo_add_self]
  | @cons d l v hw ih =>
    have ht := ih (fun a ha ↦ hlabels a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, List.sum_cons, hlabels d (by simp), ht]
    calc
      _ = cornerLabel x y d.tail + (cornerLabel x y d.head + cornerLabel x y d.head) +
        cornerLabel x y v := by abel
      _ = _ := by simp [zmodTwo_add_self]

/-- A U-route between opposite windows below the row crosses that row
an odd number of times on the left. This is invariant under backtracking
and repeated vertices as long as the divider-crossing condition holds. -/
theorem route_left_row_parity {u v : Vertex} {route : List Dart}
    (hwalk : EdgeWalk u route v) (x y : ℤ)
    (hu : u.1 ≤ x ∧ u.2 ≤ y) (hv : x < v.1)
    (hbridge : ∀ d ∈ route, (d.tail.1 ≤ x ↔ ¬ d.head.1 ≤ x) → y < d.tail.2) :
    (route.map (leftRowCrossing x y)).sum = 1 := by
  rw [hwalk.leftRowCrossing_sum_of_labels x y
    (fun d hd ↦ leftRowCrossing_eq_label x y d (hbridge d hd))]
  simp [cornerLabel, hu, not_le_of_gt hv]

theorem supportTube_divider_high_of_offset (s : ℝ) (hs : 0 < s) (x y : ℝ)
    (hx : |x| ≤ 2 * s) (h : supportTube s (x, y)) : 21 * s / 4 ≤ y := by
  obtain ⟨hxlo, hxhi⟩ := abs_le.mp hx
  rcases h with ⟨ha, _, _⟩ | ⟨ha, _, _⟩ | ⟨_, hy⟩
  · have hhi := (abs_le.mp ha).2
    change x + 11 * s / 2 ≤ s / 4 at hhi
    linarith
  · have hlo := (abs_le.mp ha).1
    change -(s / 4) ≤ x - 11 * s / 2 at hlo
    linarith
  · have hlo := (abs_le.mp hy).1
    change -(s / 4) ≤ y - 11 * s / 2 at hlo
    linarith

/-- Any dart crossing a divider within two mesh lengths of the tube center
has its midpoint above the tested row. -/
theorem supportTube_dart_no_lower_bridge_of_offset {x y : ℤ} {s xOrigin yOrigin : ℝ} (hs : 0 < s)
    (hOffset : |(x : ℝ) + 1/2 - xOrigin| ≤ 2 * s)
    (hrow : (y : ℝ) - yOrigin < 21 * s / 4)
    (d : Dart) (hm : supportTube s
      ((d.point (1/2)).1 - xOrigin, (d.point (1/2)).2 - yOrigin))
    (hside : d.tail.1 ≤ x ↔ ¬ d.head.1 ≤ x) :
    y < d.tail.2 := by
  have hmidX : (d.point (1/2)).1 = (x : ℝ) + 1 / 2 := by
    have hx := Axis.coord_dart_point .horizontal d (1/2)
    rcases d with ⟨⟨i, j⟩, a⟩
    cases a <;> simp [Dart.head, Direction.step, Axis.coord, Vertex.toPoint] at hx hside
    · have hi : i = x := by omega
      subst i
      linarith
    · omega
    · have hi : i = x + 1 := by omega
      subst i
      push_cast at hx
      linarith
    · omega
  have hmidY : (d.point (1/2)).2 = (d.tail.2 : ℝ) := by
    have hy := Axis.coord_dart_point .vertical d (1/2)
    rcases d with ⟨⟨i, j⟩, a⟩
    cases a <;> simp [Dart.head, Direction.step, Axis.coord, Vertex.toPoint] at hy hside ⊢
    · linarith
    · omega
    · linarith
    · omega
  rw [hmidX, hmidY] at hm
  exact_mod_cast (show (y : ℝ) < d.tail.2 by
    have hh := supportTube_divider_high_of_offset s hs _ _ hOffset hm
    linarith)

theorem supportTube_divider_high (s : ℝ) (hs : 0 < s) (y : ℝ)
    (h : supportTube s (0, y)) : 21 * s / 4 ≤ y :=
  supportTube_divider_high_of_offset s hs 0 y (by simpa using hs.le) h

theorem supportTube_dart_no_lower_bridge {x y : ℤ} {s yOrigin : ℝ} (hs : 0 < s)
    (hrow : (y : ℝ) - yOrigin < 21 * s / 4)
    (d : Dart) (hm : supportTube s
      ((d.point (1/2)).1 - ((x : ℝ) + 1/2), (d.point (1/2)).2 - yOrigin))
    (hside : d.tail.1 ≤ x ↔ ¬ d.head.1 ≤ x) :
    y < d.tail.2 :=
  supportTube_dart_no_lower_bridge_of_offset hs (by simpa using hs.le) hrow d hm hside

theorem supportTube_route_left_row_parity {u v : Vertex} {route : List Dart}
    (hwalk : EdgeWalk u route v) (x y : ℤ) (s yOrigin : ℝ) (hs : 0 < s)
    (hrow : (y : ℝ) - yOrigin < 21 * s / 4)
    (hu : u.1 ≤ x ∧ u.2 ≤ y) (hv : x < v.1)
    (htube : ∀ d ∈ route, supportTube s
      ((d.point (1/2)).1 - ((x : ℝ) + 1/2), (d.point (1/2)).2 - yOrigin)) :
    (route.map (leftRowCrossing x y)).sum = 1 :=
  route_left_row_parity hwalk x y hu hv
    (fun d hd ↦ supportTube_dart_no_lower_bridge hs hrow d (htube d hd))

/-- A vertex missed by a contour has no marked incident bonds. The
northeast unit face shares its coordinates in the shifted dual lattice. -/
def EvenEdges.Vacant (e : EvenEdges) (v : ℕ × ℤ) : Prop :=
  e.vertical v.1 v.2 = 0 ∧ e.horizontal v.1 v.2 = 0 ∧
    e.vertical v.1 (v.2 - 1) = 0 ∧
    (∀ x : ℕ, x + 1 = v.1 → e.horizontal x v.2 = 0)

inductive GridStep : (ℕ × ℤ) → (ℕ × ℤ) → Prop where
  | east (x : ℕ) (y : ℤ) : GridStep (x, y) (x + 1, y)
  | west (x : ℕ) (y : ℤ) : GridStep (x + 1, y) (x, y)
  | north (x : ℕ) (y : ℤ) : GridStep (x, y) (x, y + 1)
  | south (x : ℕ) (y : ℤ) : GridStep (x, y + 1) (x, y)

theorem GridStep.openStep_of_vacant {e : EvenEdges} {u v : ℕ × ℤ}
    (h : GridStep u v) (hu : e.Vacant u) (hv : e.Vacant v) : e.OpenStep u v := by
  cases h with
  | east x y => exact .east x y hv.1
  | west x y => exact .west x y hu.1
  | north x y => exact .north x y hv.2.1
  | south x y => exact .south x y hu.2.1

/-- Parity on northeast faces of primal vertices differs only when the
connecting primal path meets a marked contour vertex. This is the local
separation implication used after evaluating route parity. -/
theorem EvenEdges.no_vacant_grid_route {e : EvenEdges} {u v : ℕ × ℤ}
    (hp : e.parity u.1 u.2 ≠ e.parity v.1 v.2) :
    ¬ Relation.ReflTransGen (fun a b ↦ GridStep a b ∧ e.Vacant a ∧ e.Vacant b) u v := by
  intro h
  apply e.no_open_route_of_parity_ne hp
  refine Relation.ReflTransGen.mono (p := e.OpenStep) ?_ u v h
  intro a b hs
  exact hs.1.openStep_of_vacant hs.2.1 hs.2.2

end Lorentz.Geometry
