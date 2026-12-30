module

public import Lorentz.Geometry

@[expose] public section

namespace Lorentz.Geometry

/-- Edges crossing no supporting line to the left of column zero.
Horizontal and vertical entries are the mod-two indicators of edges
leaving the indexed vertex towards the east and north. -/
structure EvenEdges where
  horizontal : ℕ → ℤ → ZMod 2
  vertical : ℕ → ℤ → ZMod 2
  balanced : ∀ x y, vertical x (y + 1) + vertical x y =
    horizontal x (y + 1) + (if x = 0 then 0 else horizontal (x - 1) (y + 1))

/-- Mod-two count of vertical edges crossed by the horizontal segment from
the supporting line to the center of the indicated unit face. -/
def EvenEdges.parity (edges : EvenEdges) (x : ℕ) (y : ℤ) : ZMod 2 :=
  ∑ i ∈ Finset.range (x + 1), edges.vertical i y

theorem EvenEdges.parity_step_east (e : EvenEdges) (x : ℕ) (y : ℤ) :
    e.parity (x + 1) y = e.parity x y + e.vertical (x + 1) y := by
  exact Finset.sum_range_succ _ _

theorem zmodTwo_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

theorem EvenEdges.parity_pair_north (e : EvenEdges) (x : ℕ) (y : ℤ) :
    e.parity x (y + 1) + e.parity x y = e.horizontal x (y + 1) := by
  induction x with
  | zero => simpa [EvenEdges.parity] using e.balanced 0 y
  | succ n ih =>
    rw [e.parity_step_east, e.parity_step_east]
    calc
      _ = (e.parity n (y + 1) + e.parity n y) + (e.vertical (n + 1) (y + 1) +
        e.vertical (n + 1) y) := by abel
      _ = e.horizontal n (y + 1) + (e.horizontal (n + 1) (y + 1) +
        e.horizontal n (y + 1)) := by rw [ih, e.balanced]; simp
      _ = _ := by
        rw [add_left_comm, zmodTwo_add_self, add_zero]

theorem EvenEdges.parity_step_north (e : EvenEdges) (x : ℕ) (y : ℤ) :
    e.parity x (y + 1) = e.parity x y + e.horizontal x (y + 1) := by
  rw [← e.parity_pair_north x y, add_left_comm, zmodTwo_add_self, add_zero]

/-- Adjacent faces with an unmarked edge between them. -/
inductive EvenEdges.OpenStep (e : EvenEdges) : (ℕ × ℤ) → (ℕ × ℤ) → Prop where
  | east (x : ℕ) (y : ℤ) (h : e.vertical (x + 1) y = 0) : OpenStep e (x, y) (x + 1, y)
  | west (x : ℕ) (y : ℤ) (h : e.vertical (x + 1) y = 0) : OpenStep e (x + 1, y) (x, y)
  | north (x : ℕ) (y : ℤ) (h : e.horizontal x (y + 1) = 0) : OpenStep e (x, y) (x, y + 1)
  | south (x : ℕ) (y : ℤ) (h : e.horizontal x (y + 1) = 0) : OpenStep e (x, y + 1) (x, y)

theorem EvenEdges.OpenStep.parity_eq {e : EvenEdges} {u v : ℕ × ℤ} (h : e.OpenStep u v) :
    e.parity u.1 u.2 = e.parity v.1 v.2 := by
  cases h with
  | east x y h => simp [e.parity_step_east, h]
  | west x y h => simp [e.parity_step_east, h]
  | north x y h => simp [e.parity_step_north, h]
  | south x y h => simp [e.parity_step_north, h]

/-- A route between faces having different ray parity must cross an edge
of the closed contour. The path certificate may be built by shifting a
primal lattice path into its incident faces. -/
theorem EvenEdges.no_open_route_of_parity_ne {e : EvenEdges} {u v : ℕ × ℤ}
    (h : e.parity u.1 u.2 ≠ e.parity v.1 v.2) :
    ¬ Relation.ReflTransGen e.OpenStep u v := by
  intro hw
  apply h
  clear h
  induction hw with
  | refl => rfl
  | tail _ hs ih => exact ih.trans hs.parity_eq

private theorem interval_indicator_pair (b t y : ℤ) (h : b < t) :
    (if b ≤ y + 1 ∧ y + 1 < t then (1 : ZMod 2) else 0) +
      (if b ≤ y ∧ y < t then 1 else 0) = (if y + 1 = b ∨ y + 1 = t then 1 else 0) := by
  by_cases ha : b ≤ y + 1 ∧ y + 1 < t <;>
    by_cases hb : b ≤ y ∧ y < t <;>
    by_cases hc : y + 1 = b ∨ y + 1 = t <;>
    first | omega | simp [ha, hb, hc, zmodTwo_add_self]

/-- The mod-two edge indicator of a lattice rectangle whose left side
lies on column zero and whose width is a positive integer. -/
def rectangleEdges (w : ℕ) (b t : ℤ) (hw : 0 < w) (hbt : b < t) : EvenEdges where
  horizontal x y := if x < w then (if y = b ∨ y = t then 1 else 0) else 0
  vertical x y := if x = 0 ∨ x = w then (if b ≤ y ∧ y < t then 1 else 0) else 0
  balanced x y := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simpa [hw] using interval_indicator_pair b t y hbt
    · rcases lt_trichotomy x w with hlt | heq | hgt
      · simp [hx.ne', hlt.ne, hlt, show x - 1 < w by omega, zmodTwo_add_self]
      · subst x
        simpa [hw.ne', Nat.sub_lt hw (by decide : 0 < 1)] using interval_indicator_pair b t y hbt
      · simp [hx.ne', hgt.ne', not_lt_of_ge hgt.le, show ¬ x - 1 < w by omega]

theorem rectangleEdges_parity_inside (w x : ℕ) (b t y : ℤ) (hw : 0 < w)
    (hbt : b < t) (hx : x < w) (hy : b ≤ y ∧ y < t) :
    (rectangleEdges w b t hw hbt).parity x y = 1 := by
  unfold EvenEdges.parity
  rw [Finset.sum_eq_single 0]
  · simp [rectangleEdges, hy]
  · intro i hi hi0
    have hiw : i ≠ w := by
      have hh := Finset.mem_range.mp hi
      omega
    simp [rectangleEdges, hi0, hiw]
  · simp

theorem rectangleEdges_parity_past_right (w x : ℕ) (b t y : ℤ) (hw : 0 < w)
    (hbt : b < t) (hx : w ≤ x) :
    (rectangleEdges w b t hw hbt).parity x y = 0 := by
  unfold EvenEdges.parity
  have hsub : ({0, w} : Finset ℕ) ⊆ Finset.range (x + 1) := by
    simp [Finset.insert_subset_iff]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    simp [rectangleEdges, zmodTwo_add_self]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [rectangleEdges, hi.1, hi.2]

/-- The computed parity gives separation for the straight rectangular
contour. For the random route the remaining step is to compare its closed
erasure inside its tube with this contour. -/
theorem rectangleEdges_separates (w x z : ℕ) (b t y v : ℤ) (hw : 0 < w)
    (hbt : b < t) (hx : x < w) (hz : w ≤ z) (hy : b ≤ y ∧ y < t) :
    ¬ Relation.ReflTransGen (rectangleEdges w b t hw hbt).OpenStep (x, y) (z, v) := by
  apply EvenEdges.no_open_route_of_parity_ne
  change (rectangleEdges w b t hw hbt).parity x y ≠ (rectangleEdges w b t hw hbt).parity z v
  rw [rectangleEdges_parity_inside w x b t y hw hbt hx hy,
    rectangleEdges_parity_past_right w z b t v hw hbt hz]
  decide

/-- Label the vertices on the two sides of the row cut at height y + 1/2. -/
def rowSide (y : ℤ) (v : Vertex) : ZMod 2 := if y < v.2 then 1 else 0

/-- An edge contributes one precisely when it crosses the row cut. -/
def rowCrossing (y : ℤ) (d : Dart) : ZMod 2 := rowSide y d.tail + rowSide y d.head

theorem rowCrossing_reverse (y : ℤ) (d : Dart) :
    rowCrossing y d.reverse = rowCrossing y d := by
  rw [rowCrossing, rowCrossing, Dart.head_reverse]
  exact add_comm _ _

theorem rowCrossing_eq_one_iff (y : ℤ) (d : Dart) :
    rowCrossing y d = 1 ↔
      (d.tail.2 ≤ y ∧ y < d.head.2) ∨ (d.head.2 ≤ y ∧ y < d.tail.2) := by
  unfold rowCrossing rowSide
  by_cases ht : y < d.tail.2 <;> by_cases hh : y < d.head.2 <;>
    simp [ht, hh, zmodTwo_add_self] <;> omega

/-- An edge walk uses the indicated consecutive vertices without
imposing a pairing or requiring a simple trajectory. -/
inductive EdgeWalk : Vertex → List Dart → Vertex → Prop where
  | nil (v : Vertex) : EdgeWalk v [] v
  | cons {d : Dart} {l : List Dart} {v : Vertex} :
      EdgeWalk d.head l v → EdgeWalk d.tail (d :: l) v

theorem EdgeWalk.rowCrossing_sum {u v : Vertex} {l : List Dart}
    (h : EdgeWalk u l v) (y : ℤ) :
    (l.map (rowCrossing y)).sum = rowSide y u + rowSide y v := by
  induction h with
  | nil _ => simp [zmodTwo_add_self]
  | @cons d l v h ih =>
    simp only [List.map_cons, List.sum_cons, rowCrossing, ih]
    calc
      _ = rowSide y d.tail + (rowSide y d.head + rowSide y d.head) + rowSide y v := by abel
      _ = _ := by rw [zmodTwo_add_self, add_zero]

theorem EdgeWalk.rowCrossing_sum_eq_one_of_opposite {u v : Vertex} {l : List Dart}
    (h : EdgeWalk u l v) {y : ℤ} (hu : u.2 ≤ y) (hv : y < v.2) :
    (l.map (rowCrossing y)).sum = 1 := by
  rw [h.rowCrossing_sum]
  simp [rowSide, not_lt_of_ge hu, hv]

theorem EdgeWalk.rowCrossing_sum_eq_zero_of_same {u v : Vertex} {l : List Dart}
    (h : EdgeWalk u l v) {y : ℤ} (hside : (y < u.2) ↔ (y < v.2)) :
    (l.map (rowCrossing y)).sum = 0 := by
  rw [h.rowCrossing_sum]
  by_cases hu : y < u.2
  · simp [rowSide, hu, hside.mp hu, zmodTwo_add_self]
  · have hv : ¬ y < v.2 := fun hv ↦ hu (hside.mpr hv)
    simp [rowSide, hu, hv]

/-- A followed lattice trace is a walk from the tail of its first dart
to the head of its last dart. -/
theorem edgeWalk_of_followed {ω : Config} {l : List Dart} {first last : Dart}
    (hf : TraceSegment.follows ω l) (hfirst : l.head? = some first)
    (hlast : l.getLast? = some last) : EdgeWalk first.tail l last.head := by
  change l.IsChain (fun a b ↦ successor ω a = b) at hf
  induction l generalizing first with
  | nil => simp at hfirst
  | cons d tl ih =>
    simp only [List.head?_cons, Option.some.injEq] at hfirst
    subst first
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst last
      exact EdgeWalk.cons (EdgeWalk.nil _)
    | cons e remaining =>
      obtain ⟨hde, hchain⟩ := List.isChain_cons_cons.mp hf
      have hlast' : (e :: remaining).getLast? = some last := by simpa using hlast
      have he : e.tail = d.head := by rw [← hde, successor_tail]
      have hw := ih (first := e) rfl hlast' hchain
      exact EdgeWalk.cons (he ▸ hw)

end Lorentz.Geometry
