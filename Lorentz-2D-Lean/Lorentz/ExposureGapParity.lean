module

public import Lorentz.ExposureGoodCell
public import Lorentz.TubeParity
public import Lorentz.TerminalPacking

@[expose] public section

namespace Lorentz.Exposure

open Function Geometry

private theorem entranceGapCoordinate_bounds (g : Fin 9) :
    -(2 : ℝ) / 5 ≤ entranceGapCoordinate g ∧ entranceGapCoordinate g ≤ 2 / 5 := by
  have hg : (g.val : ℝ) ≤ 8 := by exact_mod_cast (Nat.le_of_lt_succ g.isLt)
  have hn : (0 : ℝ) ≤ g.val := by positivity
  unfold entranceGapCoordinate
  exact ⟨by linarith, by linarith⟩

/-- Bounding boxes for the seven actual legs of the entrance tube. The
loose decimal margins leave room for lattice cuts at bond midpoints. -/
private theorem routeTube_cases {g : Fin 9} {p : Point} (h : entranceRouteTube g p) :
    (p.1 ∈ Set.Icc (entranceGapCoordinate g - 0.021) (entranceGapCoordinate g - 0.019) ∧
      p.2 ∈ Set.Icc 0.62 1.01) ∨
    (p.1 ∈ Set.Icc (-0.63) (entranceGapCoordinate g - 0.015) ∧ p.2 ∈ Set.Icc 0.624 0.626) ∨
    (p.1 ∈ Set.Icc (-0.626) (-0.624) ∧ p.2 ∈ Set.Icc (-0.63) 0.63) ∨
    (p.1 ∈ Set.Icc (-0.63) 0.63 ∧ p.2 ∈ Set.Icc (-0.626) (-0.624)) ∨
    (p.1 ∈ Set.Icc 0.624 0.626 ∧ p.2 ∈ Set.Icc (-0.63) 0.63) ∨
    (p.1 ∈ Set.Icc (entranceGapCoordinate g + 0.015) 0.63 ∧ p.2 ∈ Set.Icc 0.624 0.626) ∨
    (p.1 ∈ Set.Icc (entranceGapCoordinate g + 0.019) (entranceGapCoordinate g + 0.021) ∧
      p.2 ∈ Set.Icc 0.62 1.01) := by
  obtain ⟨j, hj⟩ := h
  have hg := entranceGapCoordinate_bounds g
  have hl : -((5 : ℝ) / 8) < entranceGapCoordinate g - 1 / 50 := by linarith [hg.1]
  have hr : entranceGapCoordinate g + 1 / 50 < (5 : ℝ) / 8 := by linarith [hg.2]
  fin_cases j
  · norm_num [entranceRouteLeg, entranceRouteVertex, Fin.castSucc, Fin.succ, Set.mem_Icc] at hj
    exact Or.inl ⟨⟨by linarith [hj.1.1], by linarith [hj.1.2]⟩,
      by linarith [hj.2.1], by linarith [hj.2.2]⟩
  · norm_num [entranceRouteLeg, entranceRouteVertex, Fin.castSucc, Fin.succ, Set.mem_Icc,
      min_eq_right hl.le, max_eq_left hl.le, hl.ne', hl.ne] at hj
    exact Or.inr (Or.inl ⟨⟨by linarith [hj.1.1], by linarith [hj.1.2]⟩,
      by linarith [hj.2.1], by linarith [hj.2.2]⟩)
  · norm_num [entranceRouteLeg, entranceRouteVertex, Fin.castSucc, Fin.succ, Set.mem_Icc] at hj
    exact Or.inr (Or.inr (Or.inl ⟨⟨by linarith [hj.1.1], by linarith [hj.1.2]⟩,
      by linarith [hj.2.1], by linarith [hj.2.2]⟩))
  · norm_num [entranceRouteLeg, entranceRouteVertex, Fin.castSucc, Fin.succ, Set.mem_Icc] at hj
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by linarith [hj.1.1], by linarith [hj.1.2]⟩,
      by linarith [hj.2.1], by linarith [hj.2.2]⟩)))
  · norm_num [entranceRouteLeg, entranceRouteVertex, Fin.castSucc, Fin.succ, Set.mem_Icc] at hj
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by linarith [hj.1.1], by linarith [hj.1.2]⟩,
      by linarith [hj.2.1], by linarith [hj.2.2]⟩))))
  · norm_num [entranceRouteLeg, entranceRouteVertex, Fin.castSucc, Fin.succ, Set.mem_Icc,
      min_eq_right hr.le, max_eq_left hr.le, hr.ne', hr.ne] at hj
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨
      ⟨by linarith [hj.1.1], by linarith [hj.1.2]⟩, by linarith [hj.2.1], by linarith [hj.2.2]⟩)))))
  · norm_num [entranceRouteLeg, entranceRouteVertex, Fin.castSucc, Fin.succ, Set.mem_Icc] at hj
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨
      ⟨by linarith [hj.1.1], by linarith [hj.1.2]⟩, by linarith [hj.2.1], by linarith [hj.2.2]⟩)))))

theorem entranceRouteTube_at_gap {g : Fin 9} {p : Point} (h : entranceRouteTube g p)
    (hx : |p.1 - entranceGapCoordinate g| ≤ 0.01) : p.2 ≤ -0.624 := by
  have hg := entranceGapCoordinate_bounds g
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  rcases routeTube_cases h with h | h | h | h | h | h | h <;>
    linarith only [h.1.1, h.1.2, h.2.1, h.2.2, hg.1, hg.2, hlo, hhi]

theorem entranceRouteTube_at_core_row {g : Fin 9} {p : Point} (h : entranceRouteTube g p)
    (hy : |p.2| ≤ 0.2) : p.1 ≤ -0.624 ∨ 0.624 ≤ p.1 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hy
  rcases routeTube_cases h with h | h | h | h | h | h | h
  · linarith only [h.2.1, hhi]
  · linarith only [h.2.1, hhi]
  · exact Or.inl h.1.2
  · linarith only [h.2.2, hlo]
  · exact Or.inr h.1.1
  · linarith only [h.2.1, hhi]
  · linarith only [h.2.1, hhi]

theorem entranceRouteTube_above_core {g : Fin 9} {p : Point} (h : entranceRouteTube g p)
    (hy : 0.7 ≤ p.2) : |p.1 - entranceGapCoordinate g| ≤ 0.021 := by
  apply abs_le.mpr
  rcases routeTube_cases h with h | h | h | h | h | h | h <;>
    first
    | exact ⟨by linarith only [h.1.1], by linarith only [h.1.2]⟩
    | linarith only [h.2.2, hy]

theorem entranceRouteTube_radius_bounds {g : Fin 9} {p : Point} (h : entranceRouteTube g p) :
    |p.1| ≤ 0.63 ∧ -0.63 ≤ p.2 := by
  have hg := entranceGapCoordinate_bounds g
  rcases routeTube_cases h with h | h | h | h | h | h | h <;>
    exact ⟨abs_le.mpr ⟨by linarith only [h.1.1, hg.1], by linarith only [h.1.2, hg.2]⟩,
      by linarith only [h.2.1]⟩

private def upperLeftLabel (x y : ℤ) (v : Vertex) : ZMod 2 :=
  if v.1 ≤ x then rowSide y v else 0

private theorem leftRowCrossing_eq_upperLabel (x y : ℤ) (d : Dart)
    (hbridge : (d.tail.1 ≤ x ↔ ¬ d.head.1 ≤ x) → d.tail.2 ≤ y) :
    leftRowCrossing x y d = upperLeftLabel x y d.tail + upperLeftLabel x y d.head := by
  by_cases ht : d.tail.1 ≤ x <;> by_cases hh : d.head.1 ≤ x
  · simp [leftRowCrossing, rowCrossing, upperLeftLabel, ht, hh]
  · have hy := hbridge (by simp [ht, hh])
    have he : d.tail.2 = d.head.2 := by
      rcases dart_same_x_or_same_y d with h | h
      · omega
      · exact h
    simp [leftRowCrossing, rowCrossing, upperLeftLabel, rowSide, ht, hh, hy, ← he]
  · have hy := hbridge (by simp [ht, hh])
    have he : d.tail.2 = d.head.2 := by
      rcases dart_same_x_or_same_y d with h | h
      · omega
      · exact h
    simp [leftRowCrossing, upperLeftLabel, rowSide, ht, hh, hy, ← he]
  · simp [leftRowCrossing, upperLeftLabel, ht, hh]

private theorem EdgeWalk.leftRow_sum_upperLabel {u v : Vertex} {l : List Dart}
    (hwalk : EdgeWalk u l v) (x y : ℤ)
    (hbridge : ∀ d ∈ l, (d.tail.1 ≤ x ↔ ¬d.head.1 ≤ x) → d.tail.2 ≤ y) :
    (l.map (leftRowCrossing x y)).sum = upperLeftLabel x y u + upperLeftLabel x y v := by
  induction hwalk with
  | nil _ => simp [zmodTwo_add_self]
  | @cons d l v hw ih =>
    have hh := ih (fun b hb ↦ hbridge b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons, leftRowCrossing_eq_upperLabel x y d (hbridge d (by simp)), hh]
    calc
      _ = upperLeftLabel x y d.tail + (upperLeftLabel x y d.head + upperLeftLabel x y d.head) +
        upperLeftLabel x y v := by abel
      _ = _ := by simp [zmodTwo_add_self]

private theorem dart_midpoint_horizontal_cut {x : ℤ} (d : Dart)
    (h : d.tail.1 ≤ x ↔ ¬d.head.1 ≤ x) :
    d.point (1 / 2) = ((x : ℝ) + 1 / 2, (d.tail.2 : ℝ)) := by
  have h₁ := Axis.coord_dart_point .horizontal d (1/2)
  have h₂ := Axis.coord_dart_point .vertical d (1/2)
  rcases d with ⟨⟨i,j⟩, a⟩
  cases a <;> simp [Dart.head, Direction.step, Axis.coord, Vertex.toPoint] at h h₁ h₂ ⊢
  · have hi : i = x := by omega
    subst i
    apply Prod.ext <;> linarith
  · omega
  · have hi : i = x + 1 := by omega
    subst i
    push_cast at h₁
    apply Prod.ext <;> linarith
  · omega

private theorem dart_midpoint_row_crossed {y : ℤ} (d : Dart) (h : rowCrossing y d ≠ 0) :
    d.point (1 / 2) = ((d.tail.1 : ℝ), (y : ℝ) + 1 / 2) := by
  have h₁ := Axis.coord_dart_point .horizontal d (1/2)
  have h₂ := Axis.coord_dart_point .vertical d (1/2)
  have hs : d.tail.2 ≤ y ↔ ¬ d.head.2 ≤ y := by
    by_cases ht : d.tail.2 ≤ y <;> by_cases hh : d.head.2 ≤ y
    · simp [rowCrossing, rowSide, not_lt_of_ge ht, not_lt_of_ge hh] at h
    · simp [ht, hh]
    · simp [ht, hh]
    · simp [rowCrossing, rowSide, lt_of_not_ge ht, lt_of_not_ge hh, zmodTwo_add_self] at h
  rcases d with ⟨⟨i,j⟩, a⟩
  cases a <;> simp [Dart.head, Direction.step, Axis.coord, Vertex.toPoint] at hs h₁ h₂ ⊢
  · omega
  · have hj : j = y := by omega
    subst j
    apply Prod.ext <;> linarith
  · omega
  · have hj : j = y + 1 := by omega
    subst j
    push_cast at h₂
    apply Prod.ext <;> linarith

/-- On the middle rows the route crosses only along the two outer columns.
A divider through the top gap lies between those columns and can cross
the route only below the tested row. Thus every core lattice vertex
sees odd left-row parity in the actual seven-leg tube. -/
theorem entranceRoute_core_parity {u v p : Vertex} {route : List Dart} (hwalk : EdgeWalk u route v)
    (c : Vertex) (r : ℕ) (hr : 10 ≤ r) (g : Fin 9) (divider : ℤ)
    (hgap : |(entranceNormalize c r ((divider : ℝ) + 1 / 2, 0)).1 -
      entranceGapCoordinate g| ≤ 0.01)
    (hcoreX : |(entranceNormalize c r p.toPoint).1| ≤ 0.1)
    (hcoreY : |(entranceNormalize c r p.toPoint).2| ≤ 0.1)
    (hu : u.1 ≤ divider ∧ p.2 < u.2) (hv : divider < v.1)
    (htube : ∀ d ∈ route, entranceRouteTube g (entranceNormalize c r (d.point (1 / 2)))) :
    (route.map (leftRowCrossing p.1 p.2)).sum = 1 := by
  let R : ℝ := (r : ℝ) + 1 / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hRbig : 10 ≤ R := by
    have ht : (10 : ℝ) ≤ r := by exact_mod_cast hr
    dsimp [R]
    linarith
  let X (x : ℝ) := (x - (c.1 : ℝ)) / R
  let Y (y : ℝ) := (y - (c.2 : ℝ)) / R
  have hX : StrictMono X := fun _ _ h ↦ div_lt_div_of_pos_right (sub_lt_sub_right h _) hR
  have hY : StrictMono Y := fun _ _ h ↦ div_lt_div_of_pos_right (sub_lt_sub_right h _) hR
  have hx : |X p.1| ≤ 0.1 := hcoreX
  have hy : |Y p.2| ≤ 0.1 := hcoreY
  have hdx : |X ((divider : ℝ) + 1 / 2) - entranceGapCoordinate g| ≤ 0.01 := hgap
  have hgd := entranceGapCoordinate_bounds g
  have hdlo : -0.41 ≤ X ((divider : ℝ) + 1 / 2) := by linarith [(abs_le.mp hdx).1, hgd.1]
  have hdhi : X ((divider : ℝ) + 1 / 2) ≤ 0.41 := by linarith [(abs_le.mp hdx).2, hgd.2]
  have hstep : (1 : ℝ) / (2 * R) ≤ 0.05 := (div_le_iff₀ (by positivity : 0 < 2 * R)).mpr
    (by linarith)
  have hsum : (route.map (leftRowCrossing divider p.2)).sum = 1 := by
    rw [EdgeWalk.leftRow_sum_upperLabel hwalk]
    · simp [upperLeftLabel, rowSide, hu.1, hu.2, not_le_of_gt hv]
    · intro d hd hside
      have hm := dart_midpoint_horizontal_cut d hside
      have ht := htube d hd
      rw [hm] at ht
      have hbottom : Y d.tail.2 ≤ -0.624 := entranceRouteTube_at_gap ht hdx
      have hlt : Y d.tail.2 ≤ Y p.2 := by linarith [(abs_le.mp hy).1]
      exact_mod_cast hY.le_iff_le.mp hlt
  have hcross (d : Dart) (hd : d ∈ route) :
      leftRowCrossing p.1 p.2 d = leftRowCrossing divider p.2 d := by
    by_cases hz : rowCrossing p.2 d = 0
    · simp [leftRowCrossing, hz]
    have hm := dart_midpoint_row_crossed d hz
    have ht := htube d hd
    rw [hm] at ht
    have hy' : |Y ((p.2 : ℝ) + 1 / 2)| ≤ 0.2 := by
      have he : Y ((p.2 : ℝ) + 1 / 2) = Y p.2 + 1 / (2 * R) := by
        dsimp [Y]
        field_simp [hR.ne']
        ring
      rw [he]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hy).1, show 0 ≤ 1 / (2 * R) by positivity],
        by linarith [(abs_le.mp hy).2]⟩
    have hcols : X d.tail.1 ≤ -0.624 ∨ 0.624 ≤ X d.tail.1 :=
      entranceRouteTube_at_core_row ht hy'
    rcases hcols with h | h
    · have hp' : d.tail.1 ≤ p.1 := by
        have hle := hX.le_iff_le.mp (show X d.tail.1 ≤ X p.1 by linarith [(abs_le.mp hx).1])
        exact_mod_cast hle
      have hd' : d.tail.1 ≤ divider := by
        have hb := hX.lt_iff_lt.mp (show X d.tail.1 < X ((divider : ℝ) + 1 / 2) by linarith)
        by_contra! hh
        have hh' : (divider : ℝ) + 1 ≤ d.tail.1 := by exact_mod_cast (Int.add_one_le_iff.mpr hh)
        linarith
      simp [leftRowCrossing, hp', hd']
    · have hp' : p.1 < d.tail.1 := by
        have hle := hX.lt_iff_lt.mp (show X p.1 < X d.tail.1 by linarith [(abs_le.mp hx).2])
        exact_mod_cast hle
      have hd' : divider < d.tail.1 := by
        have hb := hX.lt_iff_lt.mp (show X ((divider : ℝ) + 1 / 2) < X d.tail.1 by linarith)
        by_contra! hh
        have hh' : (d.tail.1 : ℝ) ≤ divider := by exact_mod_cast hh
        linarith
      simp [leftRowCrossing, not_le_of_gt hp', not_le_of_gt hd']
  rw [List.map_congr_left hcross, hsum]

/-- An exterior reference point with the source gap margin sees zero
left-row parity. Only the narrow legs can meet a high row, and the gap
margin puts both narrow legs on the same side of the point. -/
theorem entranceRoute_outer_parity {u v p : Vertex} {route : List Dart} (hwalk : EdgeWalk u route v)
    (c : Vertex) (r : ℕ) (hr : 10 ≤ r) (g : Fin 9)
    (hfar : 0.72 ≤ |(entranceNormalize c r p.toPoint).1| ∨
      0.72 ≤ |(entranceNormalize c r p.toPoint).2|)
    (hgap : 0.04 ≤ |(entranceNormalize c r p.toPoint).1 - entranceGapCoordinate g|)
    (hends : u.2 = v.2)
    (htube : ∀ d ∈ route, entranceRouteTube g (entranceNormalize c r (d.point (1 / 2)))) :
    (route.map (leftRowCrossing p.1 p.2)).sum = 0 := by
  let R : ℝ := (r : ℝ) + 1 / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hRbig : 10 ≤ R := by
    have ht : (10 : ℝ) ≤ r := by exact_mod_cast hr
    dsimp [R]
    linarith
  let X (x : ℝ) := (x - (c.1 : ℝ)) / R
  let Y (y : ℝ) := (y - (c.2 : ℝ)) / R
  have hX : StrictMono X := fun _ _ h ↦ div_lt_div_of_pos_right (sub_lt_sub_right h _) hR
  have hstep : (1 : ℝ) / (2 * R) ≤ 0.05 := (div_le_iff₀ (by positivity : 0 < 2 * R)).mpr
    (by linarith)
  have hsub : Y ((p.2 : ℝ) + 1 / 2) = Y p.2 + 1 / (2 * R) := by
    dsimp [Y]
    field_simp [hR.ne']
    ring
  have hfull : (route.map (rowCrossing p.2)).sum = 0 :=
    hwalk.rowCrossing_sum_eq_zero_of_same (by rw [hends])
  have initial (d : Dart) (hd : d ∈ route) (h : rowCrossing p.2 d ≠ 0) :
      entranceRouteTube g (X d.tail.1, Y ((p.2 : ℝ) + 1 / 2)) := by
    simpa only [dart_midpoint_row_crossed d h, entranceNormalize, X, Y, R] using htube d hd
  have allLeft (hh : ∀ d ∈ route, rowCrossing p.2 d ≠ 0 → X d.tail.1 ≤ X p.1) :
      (route.map (leftRowCrossing p.1 p.2)).sum = 0 := by
    rw [← hfull]
    congr 1
    apply List.map_congr_left
    intro d hd
    by_cases h : rowCrossing p.2 d = 0
    · simp [leftRowCrossing, h]
    · have hp : d.tail.1 ≤ p.1 := by exact_mod_cast (hX.le_iff_le.mp (hh d hd h))
      simp [leftRowCrossing, hp]
  have allRight (hh : ∀ d ∈ route, rowCrossing p.2 d ≠ 0 → X p.1 < X d.tail.1) :
      (route.map (leftRowCrossing p.1 p.2)).sum = 0 := by
    have he : (route.map (leftRowCrossing p.1 p.2)) = route.map (fun _ ↦ 0) := by
      apply List.map_congr_left
      intro d hd
      by_cases h : rowCrossing p.2 d = 0
      · simp [leftRowCrossing, h]
      · have hp : p.1 < d.tail.1 := by exact_mod_cast (hX.lt_iff_lt.mp (hh d hd h))
        simp [leftRowCrossing, not_le_of_gt hp]
    rw [he]
    exact List.sum_map_zero
  change 0.72 ≤ |X p.1| ∨ 0.72 ≤ |Y p.2| at hfar
  change 0.04 ≤ |X p.1 - entranceGapCoordinate g| at hgap
  rcases hfar with hfarX | hfarY
  · rw [le_abs] at hfarX
    rcases hfarX with h | h
    · apply allLeft
      intro a ha hc
      linarith [(abs_le.mp (entranceRouteTube_radius_bounds (initial a ha hc)).1).2]
    · apply allRight
      intro a ha hc
      linarith [(abs_le.mp (entranceRouteTube_radius_bounds (initial a ha hc)).1).1]
  · rw [le_abs] at hfarY
    rcases hfarY with h | h
    · have hh : 0.7 ≤ Y ((p.2 : ℝ) + 1 / 2) := by
        linarith [hsub, show 0 ≤ (1 : ℝ) / (2 * R) by positivity]
      rw [le_abs] at hgap
      rcases hgap with hgap | hgap
      · apply allLeft
        intro a ha hc
        linarith [(abs_le.mp (entranceRouteTube_above_core (initial a ha hc) hh)).2]
      · apply allRight
        intro a ha hc
        linarith [(abs_le.mp (entranceRouteTube_above_core (initial a ha hc) hh)).1]
    · apply allRight
      intro a ha hc
      have hh := (entranceRouteTube_radius_bounds (initial a ha hc)).2
      change -0.63 ≤ Y ((p.2 : ℝ) + 1 / 2) at hh
      linarith [hsub]

private theorem inward_midpoint_mem_tracePoints {c : Vertex} {r : ℕ}
    (a : CutStub (square c r)) (ω : Config) :
    a.dart.point (1 / 2) ∈ LocalCounts.tracePoints (PackingExits.cutSquare c r) (a.trace ω) := by
  have hm := PackingExits.midpoint_mem_cutSquare (e := a.dart.reverse) a.head_inside
  have hpoint : a.dart.reverse.point (1 / 2) = a.dart.point (1 / 2) := by
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using a.dart.point_reverse (1 / 2)
  rw [hpoint] at hm
  have h0 : 0 < (a.trace ω).length := by simp
  have ha := List.getElem_mem h0
  rw [a.trace_getElem, iterate_zero_apply] at ha
  exact ⟨hm, a.dart, ha, 1 / 2, by constructor <;> norm_num, rfl⟩

/-- A leftover starting in a gap window and ending at a designated
margin-avoiding endpoint passes the actual clipped long-terminal test. -/
theorem entranceLeftover_long {center : Vertex} {r : ℕ}
    (g : Fin 9) (side : Bool) (ω : Config) (a : CutStub (square center r))
    (hwindow : entranceTopWindow g side
      (entranceNormalize center r (a.dart.point (1 / 2))))
    (hfar : (1 : ℝ) / 25 ≤
      |(entranceNormalize center r ((LocalCounts.otherEnd a ω).dart.point (1 / 2))).1 -
        entranceGapCoordinate g|) :
    LocalCounts.spanTest (PackingExits.cutSquare center r) ((r + 1 / 2 : ℝ) / 100)
      (a.trace ω) := by
  let near := a.dart.point (1 / 2)
  let far := (LocalCounts.otherEnd a ω).dart.point (1 / 2)
  have hnearm : near ∈ LocalCounts.tracePoints (PackingExits.cutSquare center r) (a.trace ω) :=
    inward_midpoint_mem_tracePoints a ω
  have hfarm : far ∈ LocalCounts.tracePoints (PackingExits.cutSquare center r) (a.trace ω) := by
    have h := inward_midpoint_mem_tracePoints (LocalCounts.otherEnd a ω) ω
    rw [LocalCounts.trace_otherEnd, LocalCounts.tracePoints_reverse] at h
    exact h
  have hw : |(entranceNormalize center r near).1 - entranceGapCoordinate g| ≤
      (101 : ℝ) / 5000 + 0 := by
    have hn := hwindow.2
    change |(entranceNormalize center r near).1 -
      (entranceGapCoordinate g + if side then -(1 / 50) else 1 / 50)| ≤ 1 / 5000 at hn
    have hh := abs_sub_le (entranceNormalize center r near).1
      (entranceGapCoordinate g + if side then -(1 / 50) else 1 / 50) (entranceGapCoordinate g)
    have he : |(entranceGapCoordinate g + if side then -(1 / 50) else 1 / 50) -
        entranceGapCoordinate g| = (1 : ℝ) / 50 := by
      rw [add_sub_cancel_left]
      cases side <;> norm_num
    rw [he] at hh
    linarith
  have hs := entrance_leftover_horizontal_span g (entranceNormalize center r far).1
    (entranceNormalize center r near).1 0 hfar hw (by norm_num)
  have hR : (0 : ℝ) < (r : ℝ) + 1 / 2 := by positivity
  have hdiff : (entranceNormalize center r far).1 - (entranceNormalize center r near).1 =
      (far.1 - near.1) / ((r : ℝ) + 1 / 2) := by
    simp only [entranceNormalize]
    rw [← sub_div]
    congr 1
    ring
  rw [hdiff, abs_div, abs_of_pos hR, le_div_iff₀ hR] at hs
  refine ⟨far, hfarm, near, hnearm, ?_⟩
  have hu : |far.1 - near.1| ≤ euclideanDistance far near := by
    rw [← Real.sqrt_sq_eq_abs, euclideanDistance]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  exact (by linarith : ((r : ℝ) + 1 / 2) / 100 ≤ |far.1 - near.1|).trans hu

/-- The middle of the divider nearest the center of the selected gap. -/
noncomputable def entranceGapDivider (center : Vertex) (r : ℕ) (g : Fin 9) : ℤ :=
  ⌊(center.1 : ℝ) + ((r : ℝ) + 1 / 2) * entranceGapCoordinate g⌋

theorem entranceGapDivider_margin (center : Vertex) (r : ℕ) (g : Fin 9) (hr : 50 ≤ r) :
    |(entranceNormalize center r (((entranceGapDivider center r g : ℤ) : ℝ) + 1 / 2, 0)).1 -
      entranceGapCoordinate g| ≤ 0.01 := by
  let R : ℝ := (r : ℝ) + 1 / 2
  let z := (center.1 : ℝ) + R * entranceGapCoordinate g
  let i := entranceGapDivider center r g
  have hR : 0 < R := by dsimp [R]; positivity
  have hbig : (50 : ℝ) ≤ R := by
    have h : (50 : ℝ) ≤ r := by exact_mod_cast hr
    dsimp [R]
    linarith
  have hlow : (i : ℝ) ≤ z := Int.floor_le z
  have hhigh : z < (i : ℝ) + 1 := Int.lt_floor_add_one z
  change |((i : ℝ) + 1 / 2 - center.1) / R - entranceGapCoordinate g| ≤ _
  have he : ((i : ℝ) + 1 / 2 - center.1) / R - entranceGapCoordinate g =
      ((i : ℝ) + 1 / 2 - z) / R := by
    dsimp [z]
    field_simp [hR.ne']
    ring
  rw [he, abs_div, abs_of_pos hR, div_le_iff₀ hR]
  have hl : |(i : ℝ) + 1 / 2 - z| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- Inward darts in the top windows enter vertically, and their outside
tails are on the same top lattice row. -/
theorem entranceTopWindow_inward_tail {center : Vertex} {r : ℕ} {g : Fin 9}
    {side : Bool} (a : CutStub (square center r))
    (h : entranceTopWindow g side (entranceNormalize center r (a.dart.point (1 / 2)))) :
    a.dart.tail.2 = center.2 + (r : ℤ) + 1 ∧
      (a.dart.point (1 / 2)).1 = (a.dart.tail.1 : ℝ) := by
  have hmid := h.1
  have hp : (0 : ℝ) < (r : ℝ) + 1 / 2 := by positivity
  change ((a.dart.point (1 / 2)).2 - center.2) / ((r : ℝ) + 1 / 2) = 1 at hmid
  have hy : (a.dart.point (1 / 2)).2 = center.2 + (r : ℝ) + 1 / 2 := by
    have hh := (div_eq_iff hp.ne').mp hmid
    linarith
  have hyin := (mem_square _ _ _).mp a.head_inside |>.2.2.2
  have hyn : (a.dart.head.2 : ℝ) ≤ center.2 + (r : ℝ) := by exact_mod_cast hyin
  have q (e : Dart) (hy : (e.point (1 / 2)).2 = center.2 + (r : ℝ) + 1 / 2)
      (hin : (e.head.2 : ℝ) ≤ center.2 + (r : ℝ)) :
      e.tail.2 = center.2 + (r : ℤ) + 1 ∧ (e.point (1 / 2)).1 = (e.tail.1 : ℝ) := by
    have hx := Axis.coord_dart_point .horizontal e (1/2)
    have hz := Axis.coord_dart_point .vertical e (1/2)
    rcases e with ⟨⟨a,b⟩, dir⟩
    cases dir <;> simp [Dart.head, Direction.step, Axis.coord, Vertex.toPoint] at hin hx hz hy ⊢
    · linarith
    · linarith
    · linarith
    · have hh : (b : ℝ) = center.2 + (r : ℝ) + 1 := by linarith
      exact ⟨by exact_mod_cast hh, by linarith⟩
  exact q a.dart hy hyn

/-- The two actual clipped top-window endpoints lie on opposite sides
of the chosen integer gap divider. -/
theorem entranceTopWindows_straddle {center : Vertex} {r : ℕ} {g : Fin 9}
    (hr : 50 ≤ r) (left right : CutStub (square center r))
    (hl : entranceTopWindow g true (entranceNormalize center r (left.dart.point (1 / 2))))
    (hh : entranceTopWindow g false (entranceNormalize center r (right.dart.point (1 / 2)))) :
    left.dart.tail.1 ≤ entranceGapDivider center r g ∧
      entranceGapDivider center r g < right.dart.tail.1 := by
  let R : ℝ := (r : ℝ) + 1 / 2
  let X (x : ℝ) := (x - (center.1 : ℝ)) / R
  let d := entranceGapDivider center r g
  have hR : 0 < R := by dsimp [R]; positivity
  have hX : StrictMono X := fun _ _ h ↦ div_lt_div_of_pos_right (sub_lt_sub_right h _) hR
  have hd : |X ((d : ℝ) + 1 / 2) - entranceGapCoordinate g| ≤ 0.01 :=
    entranceGapDivider_margin center r g hr
  have hlu := hl.2
  have hru := hh.2
  simp only [ite_true] at hlu
  simp only [Bool.false_eq_true, ite_false] at hru
  change |X (left.dart.point (1 / 2)).1 - (entranceGapCoordinate g + -(1 / 50))| ≤ 1 / 5000 at hlu
  change |X (right.dart.point (1 / 2)).1 - (entranceGapCoordinate g + 1 / 50)| ≤ 1 / 5000 at hru
  rw [show (left.dart.point (1 / 2)).1 = (left.dart.tail.1 : ℝ) from
    (entranceTopWindow_inward_tail left hl).2] at hlu
  rw [show (right.dart.point (1 / 2)).1 = (right.dart.tail.1 : ℝ) from
    (entranceTopWindow_inward_tail right hh).2] at hru
  change |X left.dart.tail.1 - (entranceGapCoordinate g + -(1 / 50))| ≤ 1 / 5000 at hlu
  change |X right.dart.tail.1 - (entranceGapCoordinate g + 1 / 50)| ≤ 1 / 5000 at hru
  have hleft := hX.lt_iff_lt.mp
    (show X left.dart.tail.1 < X ((d : ℝ) + 1 / 2) by linarith [(abs_le.mp hlu).2, (abs_le.mp hd).1])
  have hright := hX.lt_iff_lt.mp
    (show X ((d : ℝ) + 1 / 2) < X right.dart.tail.1 by linarith [(abs_le.mp hru).1, (abs_le.mp hd).2])
  change left.dart.tail.1 ≤ d ∧ d < right.dart.tail.1
  constructor
  · by_contra! h
    have hc : (d : ℝ) + 1 ≤ left.dart.tail.1 := by exact_mod_cast (Int.add_one_le_iff.mpr h)
    linarith
  · by_contra! h
    have hc : (right.dart.tail.1 : ℝ) ≤ d := by exact_mod_cast h
    linarith

private theorem trace_midpoint_mem_tracePoints {center : Vertex} {r : ℕ}
    (a : CutStub (square center r)) (ω : Config) {e : Dart} (he : e ∈ a.trace ω) :
    e.point (1 / 2) ∈ LocalCounts.tracePoints (PackingExits.cutSquare center r) (a.trace ω) := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem he
  rw [a.trace_getElem] at heq
  cases i with
  | zero =>
    rw [iterate_zero_apply] at heq
    rw [← heq]
    exact inward_midpoint_mem_tracePoints a ω
  | succ i =>
    have hi' : i < a.exitIndex ω := by simpa using hi
    have ht : e.tail ∈ square center r := by
      rw [← heq, iterate_succ_apply', successor_tail]
      exact a.head_before_exitIndex ω hi'
    exact ⟨PackingExits.midpoint_mem_cutSquare ht, e, he, 1 / 2,
      by constructor <;> norm_num, rfl⟩

/-- The gap parity calculation applies to the exact directed darts of a
local terminal route. It also applies to its erased walk once that walk
retains the terminal endpoints and uses only darts of the route. -/
theorem entranceRoute_erasedWalk_parities {center : Vertex} {r : ℕ} (hr : 50 ≤ r)
    (g : Fin 9) (ω : Config) (a : CutStub (square center r)) (erased : List Dart)
    (hleft : entranceTopWindow g true (entranceNormalize center r (a.dart.point (1 / 2))))
    (hright : entranceTopWindow g false
      (entranceNormalize center r ((LocalCounts.otherEnd a ω).dart.point (1 / 2))))
    (htube : ∀ z ∈ LocalCounts.tracePoints (PackingExits.cutSquare center r) (a.trace ω),
      entranceRouteTube g (entranceNormalize center r z))
    (herased : EdgeWalk a.dart.tail erased (LocalCounts.otherEnd a ω).dart.tail)
    (hsub : erased ⊆ a.trace ω) (p q : Vertex)
    (hcoreX : |(entranceNormalize center r p.toPoint).1| ≤ 0.1)
    (hcoreY : |(entranceNormalize center r p.toPoint).2| ≤ 0.1)
    (hfar : 0.72 ≤ |(entranceNormalize center r q.toPoint).1| ∨
      0.72 ≤ |(entranceNormalize center r q.toPoint).2|)
    (hgap : 0.04 ≤ |(entranceNormalize center r q.toPoint).1 - entranceGapCoordinate g|) :
    (erased.map (leftRowCrossing p.1 p.2)).sum = 1 ∧
      (erased.map (leftRowCrossing q.1 q.2)).sum = 0 := by
  have hd := entranceTopWindows_straddle hr a (LocalCounts.otherEnd a ω) hleft hright
  have hl := (entranceTopWindow_inward_tail a hleft).1
  have hh := (entranceTopWindow_inward_tail (LocalCounts.otherEnd a ω) hright).1
  have hp : p.2 < a.dart.tail.2 := by
    have hc := (abs_le.mp hcoreY).2
    change ((p.2 : ℝ) - center.2) / ((r : ℝ) + 1 / 2) ≤ 0.1 at hc
    have hc' := (div_le_iff₀ (by positivity : (0 : ℝ) < r + 1 / 2)).mp hc
    rw [hl]
    have hr' : (50 : ℝ) ≤ r := by exact_mod_cast hr
    exact_mod_cast (show (p.2 : ℝ) < (center.2 : ℝ) + (r : ℝ) + 1 by linarith)
  have ht (d : Dart) (hd : d ∈ erased) :
      entranceRouteTube g (entranceNormalize center r (d.point (1 / 2))) :=
    htube _ (trace_midpoint_mem_tracePoints a ω (hsub hd))
  exact ⟨entranceRoute_core_parity herased center r (by omega) g (entranceGapDivider center r g)
    (entranceGapDivider_margin center r g hr) hcoreX hcoreY ⟨hd.1, hp⟩ hd.2 ht,
    entranceRoute_outer_parity herased center r (by omega) g hfar hgap (hl.trans hh.symm) ht⟩

private theorem exitArc_walk (ω : Config) (e : Dart) (start len : ℕ) :
    EdgeWalk ((successor ω)^[start] e).tail
      (List.ofFn (fun i : Fin len ↦ (successor ω)^[start + i.val] e))
      ((successor ω)^[start + len] e).tail := by
  induction len generalizing start with
  | zero => simpa using EdgeWalk.nil ((successor ω)^[start] e).tail
  | succ len ih =>
    rw [List.ofFn_succ]
    have hshift (i : Fin len) : start + i.succ.val = start + 1 + i.val := by
      rw [Fin.val_succ]
      omega
    simp only [Fin.val_zero, Nat.add_zero, hshift]
    rw [show start + (len + 1) = start + 1 + len by omega]
    have htail : ((successor ω)^[start + 1] e).tail = ((successor ω)^[start] e).head := by
      rw [iterate_succ_apply', successor_tail]
    exact EdgeWalk.cons (htail ▸ ih (start + 1))

/-- The last interior vertex of a local passage is an admissible exterior
reference for route parity, since its next bond crosses the cut. -/
theorem entranceExitReference_far {center : Vertex} {r : ℕ} (hr : 2 ≤ r)
    (a : CutStub (square center r)) (ω : Config) :
    let q := ((successor ω)^[a.exitIndex ω] a.dart).tail
    0.72 ≤ |(entranceNormalize center r q.toPoint).1| ∨
      0.72 ≤ |(entranceNormalize center r q.toPoint).2| := by
  let d := (successor ω)^[a.exitIndex ω] a.dart
  have htail : d.tail ∈ square center r :=
    Surgery.CutStub.iterate_tail_inside a ω _ (a.exitIndex_pos ω) le_rfl
  have hhead : d.head ∉ square center r := a.head_exitIndex ω
  have hb : |(d.tail.1 : ℝ) - center.1| = r ∨ |(d.tail.2 : ℝ) - center.2| = r := by
    rcases d with ⟨⟨x, y⟩, dir⟩
    have hc : x = center.1 - (r : ℤ) ∨ x = center.1 + (r : ℤ) ∨
        y = center.2 - (r : ℤ) ∨ y = center.2 + (r : ℤ) := by
      cases dir <;> simp [Dart.head, Direction.step] at htail hhead <;> omega
    have hr₀ : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
    rcases hc with h | h | h | h
    · left
      have h' : (x : ℝ) = center.1 - (r : ℝ) := by exact_mod_cast h
      simp only [show (x : ℝ) - center.1 = -(r : ℝ) by linarith, abs_neg, abs_of_nonneg hr₀]
    · left
      have h' : (x : ℝ) = center.1 + (r : ℝ) := by exact_mod_cast h
      simp only [show (x : ℝ) - center.1 = (r : ℝ) by linarith, abs_of_nonneg hr₀]
    · right
      have h' : (y : ℝ) = center.2 - (r : ℝ) := by exact_mod_cast h
      simp only [show (y : ℝ) - center.2 = -(r : ℝ) by linarith, abs_neg, abs_of_nonneg hr₀]
    · right
      have h' : (y : ℝ) = center.2 + (r : ℝ) := by exact_mod_cast h
      simp only [show (y : ℝ) - center.2 = (r : ℝ) by linarith, abs_of_nonneg hr₀]
  have hR : (0 : ℝ) < (r : ℝ) + 1 / 2 := by positivity
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  change 0.72 ≤ |(entranceNormalize center r d.tail.toPoint).1| ∨
    0.72 ≤ |(entranceNormalize center r d.tail.toPoint).2|
  simp only [entranceNormalize, Vertex.toPoint, abs_div, abs_of_pos hR]
  rcases hb with hh | hh
  · left; rw [hh, le_div_iff₀ hR]; linarith
  · right; rw [hh, le_div_iff₀ hR]; linarith

/-- An actual marked arrival supplies the arc to its last interior
vertex. Every intervening dart and both endpoints of each dart are
inside the test square. -/
theorem terminal_arc_to_exit {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    (j : ℕ) (hj : j < a.exitIndex ω) :
    ∃ arc : List Dart,
      EdgeWalk ((successor ω)^[j] a.dart).head arc ((successor ω)^[a.exitIndex ω] a.dart).tail ∧
      arc ⊆ a.trace ω ∧ ∀ d ∈ arc, d.tail ∈ inside ∧ d.head ∈ inside := by
  let len := a.exitIndex ω - (j + 1)
  let arc := List.ofFn (fun i : Fin len ↦ (successor ω)^[j + 1 + i.val] a.dart)
  have hab : j + 1 + len = a.exitIndex ω := by dsimp [len]; omega
  have htail : ((successor ω)^[j + 1] a.dart).tail = ((successor ω)^[j] a.dart).head := by
    rw [iterate_succ_apply', successor_tail]
  have hindices (d : Dart) (hd : d ∈ arc) :
      ∃ i, 0 < i ∧ i < a.exitIndex ω ∧ (successor ω)^[i] a.dart = d := by
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hd
    exact ⟨j + 1 + i.val, by omega, by have := i.isLt; omega, hi⟩
  refine ⟨arc, ?_, ?_, ?_⟩
  · simpa only [arc, htail, hab] using exitArc_walk ω a.dart (j + 1) len
  · intro d hd
    obtain ⟨i, _, hi, rfl⟩ := hindices d hd
    rw [← a.trace_getElem ω i (by simpa using hi.le)]
    exact List.getElem_mem _
  · intro d hd
    obtain ⟨i, hip, hi, rfl⟩ := hindices d hd
    exact ⟨Surgery.CutStub.iterate_tail_inside a ω i hip hi.le, a.head_before_exitIndex ω hi⟩

/-- Each gap tube is separated from the anchored core by over half the
cut radius in the sup metric. The estimate includes the end extensions. -/
theorem entranceRoute_dist_core {center : Vertex} {r : ℕ} {g : Fin 9} {x y : Point}
    (hx : |(entranceNormalize center r x).1| ≤ 0.1)
    (hy : |(entranceNormalize center r x).2| ≤ 0.1)
    (htube : entranceRouteTube g (entranceNormalize center r y)) :
    ((r : ℝ) + 1 / 2) / 2 ≤ dist x y := by
  let R : ℝ := (r : ℝ) + 1 / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have h := routeTube_cases htube
  have hy' : 0.62 ≤ |(entranceNormalize center r y).1| ∨ 0.62 ≤ |(entranceNormalize center r y).2| := by
    rcases h with h | h | h | h | h | h | h
    · exact Or.inr (le_abs.mpr (Or.inl h.2.1))
    · exact Or.inr (le_abs.mpr (Or.inl (by linarith [h.2.1])))
    · exact Or.inl (le_abs.mpr (Or.inr (by linarith [h.1.2])))
    · exact Or.inr (le_abs.mpr (Or.inr (by linarith [h.2.2])))
    · exact Or.inl (le_abs.mpr (Or.inl (by linarith [h.1.1])))
    · exact Or.inr (le_abs.mpr (Or.inl (by linarith [h.2.1])))
    · exact Or.inr (le_abs.mpr (Or.inl h.2.1))
  have hcoord (a b c : ℝ) (ha : |(a - c) / R| ≤ 0.1) (hb : 0.62 ≤ |(b - c) / R|) :
      R / 2 ≤ |a - b| := by
    have ha' := abs_le.mp ha
    have hl := (le_div_iff₀ hR).mp ha'.1
    have hh := (div_le_iff₀ hR).mp ha'.2
    rcases le_abs.mp hb with hb | hb
    · exact le_abs.mpr (Or.inr (by linarith [(le_div_iff₀ hR).mp hb]))
    · rw [← neg_div] at hb
      exact le_abs.mpr (Or.inl (by linarith [(le_div_iff₀ hR).mp hb]))
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases hy' with h | h
  · exact (hcoord x.1 y.1 center.1 hx h).trans (le_max_left _ _)
  · exact (hcoord x.2 y.2 center.2 hy h).trans (le_max_right _ _)

/-- A physical marked vertex in the centered `t/2` square obeys the
normalized core bounds used in the contact and separation arguments. -/
theorem entranceAnchorCore_normalized {center x : Vertex} {t : ℕ}
    (hx : x ∈ entranceAnchorCore center t) :
    |(entranceNormalize center (8 * t) x.toPoint).1| ≤ 0.1 ∧
    |(entranceNormalize center (8 * t) x.toPoint).2| ≤ 0.1 := by
  have hhalf : ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) / 2 := by
    have hnat := Nat.div_mul_le_self t 2
    have hreal : ((t / 2 : ℕ) : ℝ) * 2 ≤ (t : ℝ) := by exact_mod_cast hnat
    linarith
  have hcast : (center.1 : ℝ) - ((t / 2 : ℕ) : ℝ) ≤ x.1 ∧
      (x.1 : ℝ) ≤ center.1 + ((t / 2 : ℕ) : ℝ) ∧
      (center.2 : ℝ) - ((t / 2 : ℕ) : ℝ) ≤ x.2 ∧
      (x.2 : ℝ) ≤ center.2 + ((t / 2 : ℕ) : ℝ) := by
    simp only [entranceAnchorCore, mem_square] at hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [Int.cast_sub, Int.cast_natCast] using (Int.cast_le.mpr hx.1 : (_ : ℝ) ≤ _)
    · simpa only [Int.cast_add, Int.cast_natCast] using (Int.cast_le.mpr hx.2.1 : (_ : ℝ) ≤ _)
    · simpa only [Int.cast_sub, Int.cast_natCast] using (Int.cast_le.mpr hx.2.2.1 : (_ : ℝ) ≤ _)
    · simpa only [Int.cast_add, Int.cast_natCast] using (Int.cast_le.mpr hx.2.2.2 : (_ : ℝ) ≤ _)
  have hR : (0 : ℝ) < (((8 * t : ℕ) : ℝ) + 1 / 2) := by positivity
  simp only [entranceNormalize, Vertex.toPoint, abs_div, abs_of_pos hR]
  constructor <;> rw [div_le_iff₀ hR, abs_le] <;>
    push_cast <;> constructor <;> linarith [hcast.1, hcast.2.1, hcast.2.2.1, hcast.2.2.2]

/-- The actual clearing rule applies only to eligible centers within the
prescribed inspection margin of a changed pairing. The proximity input is
the distance to the nearest other potential center. -/
noncomputable def entranceClearedCenters {ι : Type*} [Fintype ι] (D : ClockTest ι)
    (clocks : ι ⊕ ι → ℝ) (centers : ι → Point) (proximity : ι → ℝ) (d : ℝ)
    (changes : Finset Vertex) : Finset ι :=
  open Classical in Finset.univ.filter fun i ↦
    Eligible (fun j ↦ clocks (.inl j)) D.distance D.threshold (fun j ↦ clocks (.inr j))
      D.start D.time i ∧
      ∃ y ∈ changes, dist (centers i) y.toPoint ≤
        2*d + 2 + D.alpha * min (D.threshold D.time) (proximity i)

/-- A marked core anchor survives changes at the actual route tube and
the associated nomination clearing. The strict margin is implied by the
source scale requirement on the tile and inspection radii. -/
theorem entranceAnchor_survives_route_switches {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (centers : ι → Point) (proximity : ι → ℝ)
    (center : Vertex) (t : ℕ) (g : Fin 9) (changes : Finset Vertex) (output : Config)
    (i : ι) {x : Vertex} {d : ℝ} (hx : x ∈ entranceAnchorCore center t)
    (hnom : D.nomination i = some x) (hmark : activeAnchorMask D clocks i = true)
    (hnear : dist (centers i) x.toPoint ≤ d) (hα : 0 ≤ D.alpha)
    (hg : 0 ≤ D.threshold D.time) (hz : 0 ≤ clocks (.inr i))
    (hsmall : 3*d + 2 + D.alpha * D.threshold D.time < (((8*t : ℕ) : ℝ) + 1/2) / 2)
    (htube : ∀ y ∈ changes, entranceRouteTube g (entranceNormalize center (8*t) y.toPoint))
    (hfield : ∀ y ∉ changes, output y = D.field y) :
    let cleared := entranceClearedCenters D clocks centers proximity d changes
    let nomination := fun j ↦ if j ∈ cleared then none else D.nomination j
    i ∉ cleared ∧ nomination i = some x ∧
      activeAnchorMask ({D with field := output, nomination := nomination} : ClockTest ι) clocks i = true := by
  classical
  let cleared := entranceClearedCenters D clocks centers proximity d changes
  have hd : 0 ≤ d := dist_nonneg.trans hnear
  obtain ⟨hx₁, hx₂⟩ := entranceAnchorCore_normalized hx
  have hgap (y : Vertex) (hy : y ∈ changes) :
      (((8*t : ℕ) : ℝ) + 1/2) / 2 ≤ dist x.toPoint y.toPoint :=
    entranceRoute_dist_core hx₁ hx₂ (htube y hy)
  have hi : i ∉ cleared := by
    intro hm
    obtain ⟨_, y, hy, hclose⟩ := (Finset.mem_filter.mp hm).2
    have htriangle := dist_triangle x.toPoint (centers i) y.toPoint
    rw [dist_comm x.toPoint (centers i)] at htriangle
    have hmul := mul_le_mul_of_nonneg_left (min_le_left (D.threshold D.time) (proximity i)) hα
    linarith [hgap y hy]
  have hradius : D.alpha * (D.threshold D.time * Real.exp (-clocks (.inr i))) ≤
      D.alpha * D.threshold D.time := by
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) hg).trans_eq (mul_one _)) hα
  have hmiss (y : Vertex) (hy : dist x.toPoint y.toPoint ≤
      D.alpha * (D.threshold D.time * Real.exp (-clocks (.inr i)))) : y ∉ changes :=
    fun h ↦ by linarith [hgap y h, hy.trans hradius]
  refine ⟨hi, by simp [cleared, hi, hnom], ?_⟩
  rw [activeAnchorMask_eq_true] at hmark ⊢
  obtain ⟨he, x', hx', hnom', hret⟩ := hmark
  rw [hnom, Option.some.injEq] at hnom'
  subst x'
  refine ⟨he, x, hx', by simp [cleared, hi, hnom], ?_⟩
  intro h
  apply hret
  rw [shortReturn_iff_in_ball D.field]
  rw [shortReturn_iff_in_ball output] at h
  exact (ReturnWithin.congr (fun y hy _ ↦ hfield y (hmiss y hy.2))).mp h

/-- The oriented long leftovers that the entrance decoder enumerates in
the actual modified field of a cell. -/
noncomputable def entranceLongStubs (center : Vertex) (step : ℕ) (output : Config) :
    Finset (CutStub (entranceTestSquare center step)) :=
  open Classical in Finset.univ.filter fun a ↦ LocalCounts.spanTest
    (PackingExits.cutSquare center (8 * step)) ((8 * (step : ℝ) + 1 / 2) / 100) (a.trace output)

theorem entranceLongStubs_card (center : Vertex) (step : ℕ) (output : Config) :
    (entranceLongStubs center step output).card = 2 * LocalCounts.longCount
      (entranceTestSquare center step) (PackingExits.cutSquare center (8 * step))
      ((8 * (step : ℝ) + 1 / 2) / 100) output :=
  LocalCounts.orientedLongCount_eq _ _ _ _

end Lorentz.Exposure
