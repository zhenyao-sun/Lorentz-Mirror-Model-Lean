module

public import Lorentz.TubeParity

@[expose] public section

namespace Lorentz.Geometry

/-- A vertex is missed if no edge of the walk uses it. -/
def WalkMisses (l : List Dart) (v : Vertex) : Prop :=
  ∀ d ∈ l, d.tail ≠ v ∧ d.head ≠ v

private theorem rowCrossing_eq_zero_of_same (y : ℤ) (d : Dart)
    (h : (y < d.tail.2) ↔ (y < d.head.2)) : rowCrossing y d = 0 := by
  unfold rowCrossing rowSide
  by_cases ht : y < d.tail.2
  · simp [ht, h.mp ht, zmodTwo_add_self]
  · have hh : ¬y < d.head.2 := fun hh ↦ ht (h.mpr hh)
    simp [ht, hh]

private theorem row_crossing_touches (x y : ℤ) (d : Dart)
    (hx : d.tail.1 = x) (h : ¬ ((y < d.tail.2) ↔ (y < d.head.2))) :
    d.tail = (x,y) ∨ d.head = (x,y) := by
  rcases d with ⟨⟨i,j⟩, a⟩
  cases a <;> simp [Dart.head, Direction.step] at hx h ⊢ <;> omega

private theorem divider_crossing_touches (x : ℤ) (d : Dart)
    (h : ¬ ((d.tail.1 ≤ x) ↔ (d.head.1 ≤ x))) :
    d.tail = (x,d.tail.2) ∨ d.head = (x,d.tail.2) := by
  rcases d with ⟨⟨i,j⟩, a⟩
  cases a <;> simp [Dart.head, Direction.step] at h ⊢ <;> omega

private theorem leftRowCrossing_east (x y : ℤ) (d : Dart)
    (h₁ : d.tail ≠ (x+1,y)) (h₂ : d.head ≠ (x+1,y)) :
    leftRowCrossing x y d = leftRowCrossing (x+1) y d := by
  unfold leftRowCrossing
  by_cases hx : d.tail.1 ≤ x
  · simp [hx, (show d.tail.1 ≤ x+1 by omega)]
  · by_cases hx' : d.tail.1 ≤ x+1
    · have hr : rowCrossing y d = 0 := by
        apply rowCrossing_eq_zero_of_same
        by_contra hne
        exact (row_crossing_touches (x+1) y d (by omega) hne).elim h₁ h₂
      simp [hx, hx', hr]
    · simp [hx, hx']

private def rowVertexLabel (x y : ℤ) (v : Vertex) : ZMod 2 :=
  if v.1 ≤ x ∧ v.2 = y+1 then 1 else 0

private theorem rowSide_add_succ (y : ℤ) (v : Vertex) :
    rowSide y v + rowSide (y+1) v = if v.2 = y+1 then 1 else 0 := by
  unfold rowSide
  by_cases h : v.2 = y+1
  · simp [h]
  · have he : (y < v.2) ↔ (y+1 < v.2) := by omega
    by_cases hv : y < v.2
    · simp [h, hv, he.mp hv, zmodTwo_add_self]
    · have hv' : ¬y+1 < v.2 := fun hv' ↦ hv (he.mpr hv')
      simp [h, hv, hv']

private theorem leftRowCrossing_add_north (x y : ℤ) (d : Dart)
    (h₁ : d.tail ≠ (x,y+1)) (h₂ : d.head ≠ (x,y+1)) :
    leftRowCrossing x y d + leftRowCrossing x (y+1) d =
      rowVertexLabel x y d.tail + rowVertexLabel x y d.head := by
  by_cases ht : d.tail.1 ≤ x <;> by_cases hh : d.head.1 ≤ x
  · simp only [leftRowCrossing, ht, ite_true, rowCrossing, rowVertexLabel, hh, true_and]
    calc
      _ = (rowSide y d.tail + rowSide (y+1) d.tail) +
          (rowSide y d.head + rowSide (y+1) d.head) := by abel
      _ = _ := by rw [rowSide_add_succ, rowSide_add_succ]
  · have he : d.tail.2 = d.head.2 := by
      rcases dart_same_x_or_same_y d with hx | hy
      · omega
      · exact hy
    have hy : d.tail.2 ≠ y+1 := by
      intro he'
      have htouch := divider_crossing_touches x d (by simp [ht, hh])
      rw [he'] at htouch
      exact htouch.elim h₁ h₂
    have hrow (j : ℤ) : rowCrossing j d = 0 :=
      rowCrossing_eq_zero_of_same j d (by rw [he])
    simp [leftRowCrossing, hrow, rowVertexLabel, ht, hh, hy]
  · have he : d.tail.2 = d.head.2 := by
      rcases dart_same_x_or_same_y d with hx | hy
      · omega
      · exact hy
    have hy : d.head.2 ≠ y+1 := by
      intro he'
      have htouch := divider_crossing_touches x d (by simp [ht, hh])
      rw [he, he'] at htouch
      exact htouch.elim h₁ h₂
    simp [leftRowCrossing, rowVertexLabel, ht, hh, hy]
  · simp [leftRowCrossing, rowVertexLabel, ht, hh]

private theorem leftRowSum_add_north {u v : Vertex} {l : List Dart}
    (h : EdgeWalk u l v) (x y : ℤ) (hm : WalkMisses l (x,y+1)) :
    (l.map (leftRowCrossing x y)).sum + (l.map (leftRowCrossing x (y+1))).sum =
      rowVertexLabel x y u + rowVertexLabel x y v := by
  induction h with
  | nil _ => simp [zmodTwo_add_self]
  | @cons d l v hw ih =>
    have hd := hm d (by simp)
    have htail := ih (fun a ha ↦ hm a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, List.sum_cons]
    calc
      _ = (leftRowCrossing x y d + leftRowCrossing x (y+1) d) +
          ((l.map (leftRowCrossing x y)).sum + (l.map (leftRowCrossing x (y+1))).sum) := by abel
      _ = (rowVertexLabel x y d.tail) +
          (rowVertexLabel x y d.head + rowVertexLabel x y d.head) + rowVertexLabel x y v := by
        rw [leftRowCrossing_add_north x y d hd.1 hd.2, htail]
        abel
      _ = _ := by rw [zmodTwo_add_self, add_zero]

/-- A parity on the strip between the two ends of an open horizontal walk.
The endpoint term supplies the same change as a vertical closing edge. -/
def openStripParity (u : Vertex) (l : List Dart) (p : Vertex) : ZMod 2 :=
  (l.map (leftRowCrossing p.1 p.2)).sum + (1 + rowSide p.2 u)

private theorem openStripParity_east (u : Vertex) (l : List Dart) (x y : ℤ)
    (hm : WalkMisses l (x+1,y)) :
    openStripParity u l (x,y) = openStripParity u l (x+1,y) := by
  have hmap : l.map (leftRowCrossing x y) = l.map (leftRowCrossing (x+1) y) :=
    List.map_congr_left fun d hd ↦ leftRowCrossing_east x y d (hm d hd).1 (hm d hd).2
  unfold openStripParity
  simp only [hmap]

private theorem openStripParity_north {u v : Vertex} {l : List Dart}
    (h : EdgeWalk u l v) (x y : ℤ) (hu : u.1 ≤ x) (hv : x < v.1)
    (hm : WalkMisses l (x,y+1)) :
    openStripParity u l (x,y) = openStripParity u l (x,y+1) := by
  have hs := leftRowSum_add_north h x y hm
  simp only [rowVertexLabel, hu, true_and, not_le_of_gt hv, false_and, ite_false, add_zero] at hs
  rw [← rowSide_add_succ] at hs
  have he : openStripParity u l (x,y) + openStripParity u l (x,y+1) = 0 := by
    unfold openStripParity
    calc
      _ = ((l.map (leftRowCrossing x y)).sum + (l.map (leftRowCrossing x (y+1))).sum) +
          (rowSide y u + rowSide (y+1) u) + (1+1) := by abel
      _ = 0 := by rw [hs, zmodTwo_add_self, zmodTwo_add_self, zero_add]
  exact (add_right_cancel (b := openStripParity u l (x,y+1))
    (he.trans (zmodTwo_add_self _).symm))

private theorem openStripParity_step {u v : Vertex} {l : List Dart}
    (h : EdgeWalk u l v) (d : Dart)
    (ht : u.1 ≤ d.tail.1 ∧ d.tail.1 < v.1)
    (hh : u.1 ≤ d.head.1 ∧ d.head.1 < v.1)
    (hmt : WalkMisses l d.tail) (hmh : WalkMisses l d.head) :
    openStripParity u l d.tail = openStripParity u l d.head := by
  rcases d with ⟨⟨x,y⟩, a⟩
  cases a
  · simpa [Dart.head, Direction.step] using
      openStripParity_east u l x y (by simpa [Dart.head, Direction.step] using hmh)
  · simpa [Dart.head, Direction.step] using
      openStripParity_north h x y ht.1 ht.2 (by simpa [Dart.head, Direction.step] using hmh)
  · have he : x - 1 + 1 = x := by omega
    simpa [Dart.head, Direction.step, show x + -1 = x-1 by omega, he] using
      (openStripParity_east u l (x-1) y (by simpa [he] using hmt)).symm
  · have he : y - 1 + 1 = y := by omega
    simpa [Dart.head, Direction.step, show y + -1 = y-1 by omega, he] using
      (openStripParity_north h x (y-1) ht.1 ht.2 (by simpa [he] using hmt)).symm

theorem EdgeWalk.openStripParity_eq_of_missed {u v p q : Vertex} {l r : List Dart}
    (hl : EdgeWalk u l v) (hr : EdgeWalk p r q)
    (hstrip : ∀ d ∈ r, (u.1 ≤ d.tail.1 ∧ d.tail.1 < v.1) ∧ (u.1 ≤ d.head.1 ∧ d.head.1 < v.1))
    (hm : ∀ d ∈ r, WalkMisses l d.tail ∧ WalkMisses l d.head) :
    openStripParity u l p = openStripParity u l q := by
  induction hr with
  | nil _ => rfl
  | @cons d r q hw ih =>
    exact (openStripParity_step hl d (hstrip d (by simp)).1 (hstrip d (by simp)).2
      (hm d (by simp)).1 (hm d (by simp)).2).trans
      (ih (fun a ha ↦ hstrip a (List.mem_cons_of_mem _ ha))
        (fun a ha ↦ hm a (List.mem_cons_of_mem _ ha)))

private theorem openStripParity_eq_endpoint_term (u p : Vertex) (l : List Dart)
    (h : ∀ d ∈ l, (p.2 < d.tail.2) ↔ (p.2 < d.head.2)) :
    openStripParity u l p = 1 + rowSide p.2 u := by
  have hz : (l.map (leftRowCrossing p.1 p.2)).sum = 0 := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      have hd := rowCrossing_eq_zero_of_same p.2 d (h d (by simp))
      simp [leftRowCrossing, hd, ih (fun a ha ↦ h a (List.mem_cons_of_mem _ ha))]
  rw [openStripParity, hz, zero_add]

/-- A transverse walk across an overlap strip must meet a horizontal walk in a
lattice vertex. The transverse walk stays strictly between the long-gate
columns and its end rows lie below and above all horizontal-walk vertices. -/
theorem strip_overlap_walks_meet {u v p q : Vertex} {l r : List Dart}
    (hl : EdgeWalk u l v) (hr : EdgeWalk p r q)
    (hstrip : ∀ d ∈ r, (u.1 ≤ d.tail.1 ∧ d.tail.1 < v.1) ∧ (u.1 ≤ d.head.1 ∧ d.head.1 < v.1))
    (hub : p.2 < u.2) (hua : u.2 ≤ q.2)
    (hbelow : ∀ d ∈ l, p.2 < d.tail.2 ∧ p.2 < d.head.2)
    (habove : ∀ d ∈ l, d.tail.2 ≤ q.2 ∧ d.head.2 ≤ q.2) :
    ∃ a ∈ l, ∃ b ∈ r, a.tail = b.tail ∨ a.tail = b.head ∨ a.head = b.tail ∨ a.head = b.head := by
  by_contra! hn
  have hm : ∀ d ∈ r, WalkMisses l d.tail ∧ WalkMisses l d.head := by
    intro d hd
    exact ⟨fun a ha ↦ ⟨(hn a ha d hd).1, (hn a ha d hd).2.2.1⟩,
      fun a ha ↦ ⟨(hn a ha d hd).2.1, (hn a ha d hd).2.2.2⟩⟩
  have he := EdgeWalk.openStripParity_eq_of_missed hl hr hstrip hm
  rw [openStripParity_eq_endpoint_term u p l (fun d hd ↦
        iff_of_true (hbelow d hd).1 (hbelow d hd).2),
      openStripParity_eq_endpoint_term u q l (fun d hd ↦
        iff_of_false (not_lt_of_ge (habove d hd).1) (not_lt_of_ge (habove d hd).2))] at he
  simp [rowSide, hub, not_lt_of_ge hua, zmodTwo_add_self] at he


/-- The parity of a finite closed contour viewed from the northeast face of
a lattice vertex. -/
def contourParity (l : List Dart) (p : Vertex) : ZMod 2 :=
  (l.map (leftRowCrossing p.1 p.2)).sum

private theorem contourParity_east (l : List Dart) (x y : ℤ) (hm : WalkMisses l (x+1,y)) :
    contourParity l (x,y) = contourParity l (x+1,y) := by
  have h := openStripParity_east (0 : Vertex) l x y hm
  exact add_right_cancel h

private theorem contourParity_north {u : Vertex} {l : List Dart}
    (h : EdgeWalk u l u) (x y : ℤ) (hm : WalkMisses l (x,y+1)) :
    contourParity l (x,y) = contourParity l (x,y+1) := by
  have hs := leftRowSum_add_north h x y hm
  rw [zmodTwo_add_self] at hs
  exact add_right_cancel (hs.trans (zmodTwo_add_self _).symm)

private theorem contourParity_step {u : Vertex} {l : List Dart} (h : EdgeWalk u l u)
    (d : Dart) (hmt : WalkMisses l d.tail) (hmh : WalkMisses l d.head) :
    contourParity l d.tail = contourParity l d.head := by
  rcases d with ⟨⟨x,y⟩, a⟩
  cases a
  · simpa [Dart.head, Direction.step] using
      contourParity_east l x y (by simpa [Dart.head, Direction.step] using hmh)
  · simpa [Dart.head, Direction.step] using
      contourParity_north h x y (by simpa [Dart.head, Direction.step] using hmh)
  · have he : x - 1 + 1 = x := by omega
    simpa [Dart.head, Direction.step, show x + -1 = x-1 by omega, he] using
      (contourParity_east l (x-1) y (by simpa [he] using hmt)).symm
  · have he : y - 1 + 1 = y := by omega
    simpa [Dart.head, Direction.step, show y + -1 = y-1 by omega, he] using
      (contourParity_north h x (y-1) (by simpa [he] using hmt)).symm

theorem EdgeWalk.contourParity_eq_of_missed {u p q : Vertex} {l r : List Dart}
    (hl : EdgeWalk u l u) (hr : EdgeWalk p r q)
    (hm : ∀ d ∈ r, WalkMisses l d.tail ∧ WalkMisses l d.head) :
    contourParity l p = contourParity l q := by
  induction hr with
  | nil _ => rfl
  | @cons d r q hw ih =>
    exact (contourParity_step hl d (hm d (by simp)).1 (hm d (by simp)).2).trans
      (ih (fun a ha ↦ hm a (List.mem_cons_of_mem _ ha)))

/-- Unequal parity forces a shared lattice vertex. The contour may have
self-intersections and the argument counts its bonds with multiplicity. -/
theorem closed_walk_parity_separates {u p q : Vertex} {l r : List Dart}
    (hl : EdgeWalk u l u) (hr : EdgeWalk p r q)
    (hchange : contourParity l p ≠ contourParity l q) :
    ∃ a ∈ l, ∃ b ∈ r, a.tail = b.tail ∨ a.tail = b.head ∨ a.head = b.tail ∨ a.head = b.head := by
  by_contra! hn
  apply hchange
  exact EdgeWalk.contourParity_eq_of_missed hl hr (fun d hd ↦
    ⟨fun a ha ↦ ⟨(hn a ha d hd).1, (hn a ha d hd).2.2.1⟩,
      fun a ha ↦ ⟨(hn a ha d hd).2.1, (hn a ha d hd).2.2.2⟩⟩)

end Lorentz.Geometry
