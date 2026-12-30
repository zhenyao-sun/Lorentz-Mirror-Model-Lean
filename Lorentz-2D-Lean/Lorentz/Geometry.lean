module

public import Lorentz.Surgery

@[expose] public section

namespace Lorentz.Geometry

inductive Axis where
  | horizontal | vertical
  deriving DecidableEq

def Axis.coord : Axis → Point → ℝ
  | .horizontal, p => p.1
  | .vertical, p => p.2

def Axis.other : Axis → Axis
  | .horizontal => .vertical
  | .vertical => .horizontal

@[simp] theorem Axis.coord_dart_point (a : Axis) (e : Dart) (t : ℝ) :
    a.coord (e.point t) =
      (1 - t) * a.coord (Vertex.toPoint e.tail) + t * a.coord (Vertex.toPoint e.head) := by
  cases a <;> rfl

/-- A shifted coordinate line avoids all lattice vertices if its level is nonintegral. -/
structure CutLine where
  axis : Axis
  level : ℝ
  nonintegral : ∀ k : ℤ, (k : ℝ) ≠ level

def CutLine.Straddles (l : CutLine) (e : Dart) : Prop :=
  l.axis.coord (Vertex.toPoint e.tail) < l.level ∧
      l.level < l.axis.coord (Vertex.toPoint e.head) ∨
    l.axis.coord (Vertex.toPoint e.head) < l.level ∧
      l.level < l.axis.coord (Vertex.toPoint e.tail)

theorem CutLine.no_vertex (l : CutLine) (v : Vertex) :
    l.axis.coord (Vertex.toPoint v) ≠ l.level := by
  cases h : l.axis
  · exact (by simpa [h, Axis.coord, Vertex.toPoint] using l.nonintegral v.1)
  · exact (by simpa [h, Axis.coord, Vertex.toPoint] using l.nonintegral v.2)

theorem CutLine.straddles_iff_exists_crossing (l : CutLine) (e : Dart) :
    l.Straddles e ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1, l.axis.coord (e.point t) = l.level := by
  let x := l.axis.coord (Vertex.toPoint e.tail)
  let y := l.axis.coord (Vertex.toPoint e.head)
  have h : ∀ t : ℝ, l.axis.coord (e.point t) = (1 - t) * x + t * y :=
    Axis.coord_dart_point l.axis e
  change (x < l.level ∧ l.level < y ∨ y < l.level ∧ l.level < x) ↔ _
  constructor
  · intro hxy
    have hne : y - x ≠ 0 := by rcases hxy with hxy | hxy <;> linarith [hxy.1, hxy.2]
    refine ⟨(l.level - x) / (y - x), ?_, ?_⟩
    · rcases hxy with hxy | hxy
      · have hd : 0 < y - x := by linarith [hxy.1, hxy.2]
        exact ⟨div_pos (sub_pos.mpr hxy.1) hd, (div_lt_one hd).mpr (by linarith [hxy.2])⟩
      · have hd : y - x < 0 := by linarith [hxy.1, hxy.2]
        exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr hxy.2) hd,
          (div_lt_one_of_neg hd).mpr (by linarith [hxy.1])⟩
    · rw [h]
      field_simp
      ring
  · rintro ⟨t, ⟨ht0, ht1⟩, ht⟩
    rw [h] at ht
    rcases lt_trichotomy x y with hxy | hxy | hyx
    · left
      constructor <;> nlinarith [mul_pos ht0 (sub_pos.mpr hxy),
        mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hxy)]
    · have hz : x = l.level := by rw [← hxy] at ht; nlinarith
      exact (l.no_vertex e.tail hz).elim
    · right
      constructor <;> nlinarith [mul_pos ht0 (sub_pos.mpr hyx),
        mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hyx)]

theorem CutLine.existsUnique_crossing (l : CutLine) (e : Dart) (h : l.Straddles e) :
    ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ l.axis.coord (e.point t) = l.level := by
  obtain ⟨t, ht, hpos⟩ := (l.straddles_iff_exists_crossing e).mp h
  refine ⟨t, ⟨ht, hpos⟩, ?_⟩
  intro s hs
  have heq := hs.2.trans hpos.symm
  simp only [Axis.coord_dart_point] at heq
  have hz : (s - t) * (l.axis.coord (Vertex.toPoint e.head) -
      l.axis.coord (Vertex.toPoint e.tail)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with hst | hzero
  · exact sub_eq_zero.mp hst
  · rcases h with h | h <;> linarith [h.1, h.2]

/-- An axial half-integer line between adjacent lattice coordinates. -/
noncomputable def halfIntegerCut (axis : Axis) (k : ℤ) : CutLine where
  axis := axis
  level := (k : ℝ) + 1 / 2
  nonintegral j h := by
    have hlt : k < j := by exact_mod_cast (show (k : ℝ) < j by linarith)
    have hgt : j < k + 1 := by exact_mod_cast (show (j : ℝ) < (k + 1 : ℤ) by push_cast; linarith)
    omega

/-- The four lines of a shifted box use the same coordinate convention.
Window and corner decisions may read both coordinates of a crossing point. -/
structure ShiftedRectangle where
  left : CutLine
  right : CutLine
  bottom : CutLine
  top : CutLine
  left_axis : left.axis = .horizontal
  right_axis : right.axis = .horizontal
  bottom_axis : bottom.axis = .vertical
  top_axis : top.axis = .vertical
  horizontal_order : left.level < right.level
  vertical_order : bottom.level < top.level

def ShiftedRectangle.interior (r : ShiftedRectangle) : Set Point :=
  Set.Ioo r.left.level r.right.level ×ˢ Set.Ioo r.bottom.level r.top.level

noncomputable def ShiftedRectangle.vertices (r : ShiftedRectangle) : Finset Vertex :=
  (Finset.Icc (Int.ceil r.left.level) (Int.floor r.right.level)) ×ˢ
    Finset.Icc (Int.ceil r.bottom.level) (Int.floor r.top.level)

theorem ShiftedRectangle.mem_vertices (r : ShiftedRectangle) (v : Vertex) :
    v ∈ r.vertices ↔ Vertex.toPoint v ∈ r.interior := by
  simp only [ShiftedRectangle.vertices, Finset.mem_product, Finset.mem_Icc,
    Int.ceil_le, Int.le_floor, ShiftedRectangle.interior, Set.mem_prod, Set.mem_Ioo, Vertex.toPoint]
  have hl := Ne.symm (r.left.nonintegral v.1)
  have hr := r.right.nonintegral v.1
  have hb := Ne.symm (r.bottom.nonintegral v.2)
  have ht := r.top.nonintegral v.2
  constructor
  · rintro ⟨⟨l, rr⟩, b, t⟩
    exact ⟨⟨lt_of_le_of_ne l hl, lt_of_le_of_ne rr hr⟩,
      lt_of_le_of_ne b hb, lt_of_le_of_ne t ht⟩
  · rintro ⟨⟨l, rr⟩, b, t⟩
    exact ⟨⟨l.le, rr.le⟩, b.le, t.le⟩

inductive RectSide where
  | left | right | bottom | top
  deriving DecidableEq

def ShiftedRectangle.sideLine (r : ShiftedRectangle) : RectSide → CutLine
  | .left => r.left
  | .right => r.right
  | .bottom => r.bottom
  | .top => r.top

def ShiftedRectangle.OnOpenSide (r : ShiftedRectangle) (side : RectSide) (p : Point) : Prop :=
  (r.sideLine side).axis.coord p = (r.sideLine side).level ∧
    match side with
    | .left | .right => p.2 ∈ Set.Ioo r.bottom.level r.top.level
    | .bottom | .top => p.1 ∈ Set.Ioo r.left.level r.right.level

theorem ShiftedRectangle.openSide_unique (r : ShiftedRectangle) {s t : RectSide} {p : Point}
    (hs : r.OnOpenSide s p) (ht : r.OnOpenSide t p) : s = t := by
  cases s <;> cases t <;> first
  | rfl
  | simp [OnOpenSide, sideLine, r.left_axis, r.right_axis, r.bottom_axis, r.top_axis,
      Axis.coord] at hs ht
    linarith [r.horizontal_order, r.vertical_order, hs.1, hs.2.1, hs.2.2, ht.1, ht.2.1, ht.2.2]

theorem dart_same_x_or_same_y (e : Dart) : e.tail.1 = e.head.1 ∨ e.tail.2 = e.head.2 := by
  rcases e with ⟨x, d⟩
  cases d <;> simp [Dart.head, Direction.step]

theorem dart_point_coord_constant (axis : Axis) (e : Dart)
    (he : axis.coord (Vertex.toPoint e.tail) = axis.coord (Vertex.toPoint e.head)) (t : ℝ) :
    axis.coord (e.point t) = axis.coord (Vertex.toPoint e.head) := by
  rw [Axis.coord_dart_point, he]
  ring

/-- The segment of an inward stub meets an open side of the rectangle.
The other coordinate is constant along this segment, and the head lies
strictly between the other two lines. -/
theorem ShiftedRectangle.inward_crosses_openSide (r : ShiftedRectangle) (a : CutStub r.vertices) :
    ∃ side : RectSide, ∃ t ∈ Set.Ioo (0 : ℝ) 1, r.OnOpenSide side (a.dart.point t) := by
  have hout := (r.mem_vertices a.dart.tail).not.mp a.tail_outside
  have hin := (r.mem_vertices a.dart.head).mp a.head_inside
  change ¬ (((a.dart.tail.1 : ℝ) ∈ Set.Ioo r.left.level r.right.level) ∧
    ((a.dart.tail.2 : ℝ) ∈ Set.Ioo r.bottom.level r.top.level)) at hout
  change ((a.dart.head.1 : ℝ) ∈ Set.Ioo r.left.level r.right.level) ∧
    ((a.dart.head.2 : ℝ) ∈ Set.Ioo r.bottom.level r.top.level) at hin
  rcases dart_same_x_or_same_y a.dart with hx | hy
  · have htx : (a.dart.tail.1 : ℝ) ∈ Set.Ioo r.left.level r.right.level := by rw [hx]; exact hin.1
    have hcx (t : ℝ) : (a.dart.point t).1 = (a.dart.head.1 : ℝ) :=
      dart_point_coord_constant .horizontal a.dart (congrArg (fun z : ℤ ↦ (z : ℝ)) hx) t
    have hyout : (a.dart.tail.2 : ℝ) < r.bottom.level ∨ r.top.level < (a.dart.tail.2 : ℝ) := by
      have hb := r.bottom.nonintegral a.dart.tail.2
      have ht := r.top.nonintegral a.dart.tail.2
      have hn : ¬ ((a.dart.tail.2 : ℝ) ∈ Set.Ioo r.bottom.level r.top.level) :=
        fun hy ↦ hout ⟨htx, hy⟩
      simp only [Set.mem_Ioo, not_and_or] at hn
      rcases hn with h | h
      · exact Or.inl (lt_of_le_of_ne (le_of_not_gt h) hb)
      · exact Or.inr (lt_of_le_of_ne (le_of_not_gt h) ht.symm)
    rcases hyout with hb | ht
    · have hs : r.bottom.Straddles a.dart := by
        unfold CutLine.Straddles
        rw [r.bottom_axis]
        exact Or.inl ⟨hb, hin.2.1⟩
      obtain ⟨t, hti, htl⟩ := (r.bottom.straddles_iff_exists_crossing a.dart).mp hs
      exact ⟨.bottom, t, hti, htl, (hcx t) ▸ hin.1⟩
    · have hs : r.top.Straddles a.dart := by
        unfold CutLine.Straddles
        rw [r.top_axis]
        exact Or.inr ⟨hin.2.2, ht⟩
      obtain ⟨t, hti, htl⟩ := (r.top.straddles_iff_exists_crossing a.dart).mp hs
      exact ⟨.top, t, hti, htl, (hcx t) ▸ hin.1⟩
  · have hty : (a.dart.tail.2 : ℝ) ∈ Set.Ioo r.bottom.level r.top.level := by rw [hy]; exact hin.2
    have hcy (t : ℝ) : (a.dart.point t).2 = (a.dart.head.2 : ℝ) :=
      dart_point_coord_constant .vertical a.dart (congrArg (fun z : ℤ ↦ (z : ℝ)) hy) t
    have hxout : (a.dart.tail.1 : ℝ) < r.left.level ∨ r.right.level < (a.dart.tail.1 : ℝ) := by
      have hl := r.left.nonintegral a.dart.tail.1
      have hr := r.right.nonintegral a.dart.tail.1
      have hn : ¬ ((a.dart.tail.1 : ℝ) ∈ Set.Ioo r.left.level r.right.level) :=
        fun hx ↦ hout ⟨hx, hty⟩
      simp only [Set.mem_Ioo, not_and_or] at hn
      rcases hn with h | h
      · exact Or.inl (lt_of_le_of_ne (le_of_not_gt h) hl)
      · exact Or.inr (lt_of_le_of_ne (le_of_not_gt h) hr.symm)
    rcases hxout with hl | hr
    · have hs : r.left.Straddles a.dart := by
        unfold CutLine.Straddles
        rw [r.left_axis]
        exact Or.inl ⟨hl, hin.1.1⟩
      obtain ⟨t, hti, htl⟩ := (r.left.straddles_iff_exists_crossing a.dart).mp hs
      exact ⟨.left, t, hti, htl, (hcy t) ▸ hin.2⟩
    · have hs : r.right.Straddles a.dart := by
        unfold CutLine.Straddles
        rw [r.right_axis]
        exact Or.inr ⟨hin.1.2, hr⟩
      obtain ⟨t, hti, htl⟩ := (r.right.straddles_iff_exists_crossing a.dart).mp hs
      exact ⟨.right, t, hti, htl, (hcy t) ▸ hin.2⟩

/-- Enlarging the geometric and finite windows and weakening the diameter
cut preserves every admissible packing. -/
theorem packingNumber_mono (ω : Config) {vertices vertices' : Finset Vertex}
    {region region' : Set Point} {span span' : ℝ}
    (hv : vertices ⊆ vertices') (hr : region ⊆ region') (hs : span' ≤ span) :
    packingNumber ω vertices region span ≤ packingNumber ω vertices' region' span' := by
  obtain ⟨family, hf, hc⟩ := exists_packingFamily_card ω vertices region span
  rw [← hc]
  apply PackingFamily.card_le_packingNumber
  refine ⟨hf.1, fun support hm ↦ ?_⟩
  obtain ⟨l, hl, ⟨hn, hd, hfollow, u, v, hu, hvi, hlength, hinside, p, hp, q, hq, hdist⟩, he⟩ :=
    hf.2 support hm
  refine ⟨l, ?_, ⟨hn, hd, hfollow, u, v, hu, hvi, hlength, ?_, p, hp, q, hq, hs.trans hdist⟩, he⟩
  · intro e he
    obtain ⟨ht, hh⟩ := (mem_windowDarts vertices e).mp (hl e he)
    exact (mem_windowDarts vertices' e).mpr ⟨hv ht, hv hh⟩
  · exact hinside.trans hr

end Lorentz.Geometry
