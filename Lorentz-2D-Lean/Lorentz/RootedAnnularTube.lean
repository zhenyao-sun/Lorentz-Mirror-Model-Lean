module

public import Lorentz.RootedAnnularWitness

@[expose] public section

namespace Lorentz.Geometry

open Surgery

/-- Coarse containment implied by the seven pieces of the entrance
U-tube, with their endpoint extensions. The rectangle part is kept
away from the core, and the upper sleeve stays near both gap windows
while leaving the middle of the gap vacant. -/
def rootedAnnularTube (g X Y : ℝ) : Prop :=
  (|X| ≤ 63/100 ∧ |Y| ≤ 63/100 ∧
    (Y ≤ -(62/100) ∨ 62/100 ≤ |X| ∨ (62/100 ≤ Y ∧ 3/200 ≤ |X-g|))) ∨
  (62/100 ≤ Y ∧ 3/200 ≤ |X-g| ∧ |X-g| ≤ 1/40)

theorem rootedTube_extent {g X Y : ℝ} (hg : |g| ≤ 2/5) (h : rootedAnnularTube g X Y) :
    |X| ≤ 63/100 ∧ -(63/100) ≤ Y := by
  rcases h with ⟨hX,hY,_⟩ | ⟨hY,_,hX⟩
  · exact ⟨hX,(abs_le.mp hY).1⟩
  · have ha := abs_add_le (X-g) g
    rw [sub_add_cancel] at ha
    constructor <;> linarith

private theorem rootedTube_near_gap_above {g X Y : ℝ}
    (h : rootedAnnularTube g X Y) (hy : 63/100 < Y) : |X-g| ≤ 1/40 := by
  rcases h with ⟨_,hy',_⟩ | ⟨_,_,hX⟩
  · linarith [(abs_le.mp hy').2]
  · exact hX

private theorem rootedTube_mid_row {g X Y : ℝ}
    (h : rootedAnnularTube g X Y) (hy : -(62/100) < Y) (hy' : Y < 62/100) :
    62/100 ≤ |X| := by
  rcases h with ⟨_,_,h | h | h⟩ | ⟨h,_,_⟩
  · linarith
  · exact h
  · linarith [h.1]
  · linarith

private theorem rootedTube_no_bridge_above {g X Y : ℝ}
    (h : rootedAnnularTube g X Y) (hy : 0 ≤ Y) (hx : |X-g| < 3/200)
    (hX : |X| < 62/100) : False := by
  rcases h with ⟨_,_,h | h | h⟩ | ⟨_,h,_⟩
  · linarith
  · linarith
  · linarith [h.2]
  · linarith

private theorem midpoint_coords (d : Dart) :
    (d.point (1/2)).1 = ((d.tail.1 : ℝ) + d.head.1)/2 ∧
    (d.point (1/2)).2 = ((d.tail.2 : ℝ) + d.head.2)/2 := by
  constructor
  · change Axis.horizontal.coord (d.point (1/2)) = _
    rw [Axis.coord_dart_point .horizontal d]
    simp [Axis.coord,Vertex.toPoint]
    ring
  · change Axis.vertical.coord (d.point (1/2)) = _
    rw [Axis.coord_dart_point .vertical d]
    simp [Axis.coord,Vertex.toPoint]
    ring

private theorem rowCrossing_midpoint {y : ℤ} {d : Dart} (h : rowCrossing y d ≠ 0) :
    (d.point (1/2)).1 = d.tail.1 ∧ (d.point (1/2)).2 = (y : ℝ) + 1/2 := by
  have oneBit : rowCrossing y d = 0 ∨ rowCrossing y d = 1 := by
    generalize rowCrossing y d = t
    fin_cases t
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hb := (rowCrossing_eq_one_iff y d).mp (oneBit.resolve_left h)
  have hm := midpoint_coords d
  have hxy (dd : Dart) : dd.head = dd.tail + dd.direction.step := rfl
  rcases d with ⟨⟨x,t⟩,r⟩
  cases r <;> simp [hxy,Direction.step] at hb hm ⊢
  case north =>
    have he : t = y := by omega
    rw [hm.1,hm.2,he]
    constructor <;> ring
  case south =>
    have he : t = y+1 := by omega
    rw [hm.1,hm.2,he]
    push_cast
    constructor <;> ring
  all_goals omega

theorem horizontal_divider_midpoint {x : ℤ} {d : Dart}
    (h : d.tail.1 ≤ x ↔ ¬ d.head.1 ≤ x) :
    (d.point (1/2)).1 = (x : ℝ)+1/2 ∧ (d.point (1/2)).2 = d.tail.2 := by
  have hm := midpoint_coords d
  rcases d with ⟨⟨t,y⟩,r⟩
  cases r <;> simp [Dart.head,Direction.step] at h hm ⊢
  case east =>
    have he : t = x := by omega
    rw [hm.1,hm.2,he]
    constructor <;> ring
  case west =>
    have he : t = x+1 := by omega
    rw [hm.1,hm.2,he]
    push_cast
    constructor <;> ring
  all_goals omega

private def upperCornerLabel (x y : ℤ) (v : Vertex) : ZMod 2 :=
  if v.1 ≤ x ∧ y < v.2 then 1 else 0

private theorem leftRowCrossing_eq_upper_label (x y : ℤ) (d : Dart)
    (hbridge : (d.tail.1 ≤ x ↔ ¬ d.head.1 ≤ x) → d.tail.2 ≤ y) :
    leftRowCrossing x y d = upperCornerLabel x y d.tail + upperCornerLabel x y d.head := by
  by_cases ht : d.tail.1 ≤ x <;> by_cases hh : d.head.1 ≤ x
  · simp [leftRowCrossing,upperCornerLabel,ht,hh,rowCrossing,rowSide]
  · have hy := hbridge (by simp [ht,hh])
    have hs := dart_same_x_or_same_y d
    have he : d.tail.2 = d.head.2 := by rcases hs with hs | hs <;> omega
    simp [leftRowCrossing,upperCornerLabel,rowCrossing,rowSide,ht,hh,← he,not_lt_of_ge hy]
  · have hy := hbridge (by simp [ht,hh])
    have hs := dart_same_x_or_same_y d
    have he : d.tail.2 = d.head.2 := by rcases hs with hs | hs <;> omega
    simp [leftRowCrossing,upperCornerLabel,ht,hh,← he,not_lt_of_ge hy]
  · simp [leftRowCrossing,upperCornerLabel,ht,hh]

private theorem upperLabel_sum {u v : Vertex} {route : List Dart}
    (hwalk : EdgeWalk u route v) (x y : ℤ)
    (hbridge : ∀ d ∈ route, (d.tail.1 ≤ x ↔ ¬ d.head.1 ≤ x) → d.tail.2 ≤ y) :
    (route.map (leftRowCrossing x y)).sum = upperCornerLabel x y u + upperCornerLabel x y v := by
  induction hwalk with
  | nil => simp [zmodTwo_add_self]
  | @cons d l v h ih =>
    have h₁ := leftRowCrossing_eq_upper_label x y d (hbridge d (by simp))
    have h₂ := ih (fun a ha => hbridge a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,List.sum_cons,h₁,h₂]
    calc
      _ = upperCornerLabel x y d.tail +
        (upperCornerLabel x y d.head + upperCornerLabel x y d.head) + upperCornerLabel x y v := by abel
      _ = _ := by rw [zmodTwo_add_self,add_zero]

theorem route_left_row_parity_top_windows {u v : Vertex} {route : List Dart}
    (hwalk : EdgeWalk u route v) (x y : ℤ)
    (hu : u.1 ≤ x ∧ y < u.2) (hv : x < v.1)
    (hbridge : ∀ d ∈ route, (d.tail.1 ≤ x ↔ ¬ d.head.1 ≤ x) → d.tail.2 ≤ y) :
    (route.map (leftRowCrossing x y)).sum = 1 := by
  rw [upperLabel_sum hwalk x y hbridge]
  simp [upperCornerLabel,hu,not_le_of_gt hv]

theorem gap_abs_le (g : Fin 9) : |Exposure.entranceGapCoordinate g| ≤ 2/5 := by
  have hg : g.val ≤ 8 := by omega
  have h₁ : (0 : ℝ) ≤ g.val := by positivity
  have h₂ : (g.val : ℝ) ≤ 8 := by exact_mod_cast hg
  unfold Exposure.entranceGapCoordinate
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem horizontal_row_zero (y : ℤ) (d : Dart) (h : d.head.2 = d.tail.2) :
    rowCrossing y d = 0 := by
  by_cases h' : y < d.tail.2 <;> simp [rowCrossing,rowSide,h,h',zmodTwo_add_self]

theorem closing_row_zero (v : Vertex) (n : ℕ) (x y : ℤ) :
    ((westClosure v n).map (leftRowCrossing x y)).sum = 0 := by
  apply List.sum_eq_zero
  intro b hb
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
  obtain ⟨ht,hh⟩ := westClosure_same_row v n d hd
  simp [leftRowCrossing,horizontal_row_zero _ _ (hh.trans ht.symm)]

theorem le_div_cross {N : ℝ} (hN : 0 < N) {a b : ℤ} :
    (a : ℝ) / N ≤ (b : ℝ) / N ↔ a ≤ b := by
  rw [div_le_div_iff_of_pos_right hN]
  exact_mod_cast Iff.rfl

private theorem half_unit_div_small {N : ℝ} (hN : 128 ≤ N) : (1/2 : ℝ)/N < 1/100 := by
  apply (div_lt_iff₀ (show 0 < N by linarith)).mpr
  linarith

private theorem bridge_column_bound {N : ℝ} (hN : 128 ≤ N) {g : ℝ} {j : ℤ}
    (hg : |g| ≤ 2/5) (hJ : |((j : ℝ)+1/2)/N-g| ≤ 1/N) :
    |(j : ℝ)/N| < 62/100 ∧ |((j : ℝ)+1/2)/N| < 62/100 ∧
      |((j : ℝ)+1/2)/N-g| < 3/200 := by
  have hNp : 0 < N := by linarith
  have h₁ : (1 : ℝ)/N < 1/100 := (div_lt_iff₀ hNp).mpr (by linarith)
  have h₂ := half_unit_div_small hN
  have hMid := abs_add_le (((j : ℝ)+1/2)/N-g) g
  rw [sub_add_cancel] at hMid
  have h0 := abs_sub_le ((j : ℝ)/N) (((j : ℝ)+1/2)/N) (0 : ℝ)
  simp only [sub_zero] at h0
  rw [← sub_div,show (j : ℝ) - ((j : ℝ)+1/2) = -(1/2) by ring,
    neg_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ)/N)] at h0
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Evaluate the parity in the core. Use a vertical divider through
the top gap, where the route can cross the divider only below the row.
At row zero both sides of the original horizontal bond give the same
parity as this divider. -/
theorem rootedTube_core_parity {u w : Vertex} {route : List Dart} (W : EdgeWalk u route w)
    (N : ℝ) (hN : 128 ≤ N) (g : Fin 9) (j x : ℤ)
    (hJ : |((j : ℝ)+1/2)/N-Exposure.entranceGapCoordinate g| ≤ 1/N)
    (hX : |(x : ℝ)| ≤ 1)
    (hU : u.1 ≤ j ∧ 0 < u.2) (hW : j < w.1)
    (hTube : ∀ d ∈ route, rootedAnnularTube (Exposure.entranceGapCoordinate g)
      ((d.point (1/2)).1/N) ((d.point (1/2)).2/N)) :
    (route.map (leftRowCrossing x 0)).sum = 1 := by
  have hNp : 0 < N := by linarith
  obtain ⟨hj,hj',hj''⟩ := bridge_column_bound hN (gap_abs_le g) hJ
  have hbridge (d : Dart) (hd : d ∈ route)
      (h : d.tail.1 ≤ j ↔ ¬ d.head.1 ≤ j) : d.tail.2 ≤ 0 := by
    by_contra! hpos
    obtain ⟨hdx,hdy⟩ := horizontal_divider_midpoint h
    have ht := hTube d hd
    rw [hdx,hdy] at ht
    exact rootedTube_no_bridge_above ht (by positivity) hj'' hj'
  have hpar := route_left_row_parity_top_windows W j 0 hU hW hbridge
  have hx : |(x : ℝ)/N| < 62/100 := by
    rw [abs_div,abs_of_pos hNp]
    exact (div_lt_iff₀ hNp).mpr (by linarith)
  rw [← hpar]
  congr 1
  apply List.map_congr_left
  intro d hd
  by_cases hZ : rowCrossing 0 d = 0
  · simp [leftRowCrossing,hZ]
  · obtain ⟨hdx,hdy⟩ := rowCrossing_midpoint hZ
    have ht := hTube d hd
    rw [hdx,hdy,Int.cast_zero,zero_add] at ht
    have hnon : 0 ≤ (1/2 : ℝ)/N := by positivity
    have hlow : -(62/100 : ℝ) < (1/2)/N := by linarith only [hnon]
    have hAbs := rootedTube_mid_row ht hlow ((half_unit_div_small hN).trans (by norm_num))
    have hE : d.tail.1 ≤ x ↔ d.tail.1 ≤ j := by
      rw [← le_div_cross hNp,← le_div_cross hNp (a := d.tail.1) (b := j)]
      by_cases hNeg : (d.tail.1 : ℝ)/N ≤ 0
      · rw [abs_of_nonpos hNeg] at hAbs
        have hjl := (abs_lt.mp hj).1
        have hxl := (abs_lt.mp hx).1
        exact iff_of_true (by linarith) (by linarith)
      · rw [abs_of_nonneg (le_of_not_ge hNeg)] at hAbs
        have hjr := (abs_lt.mp hj).2
        have hxr := (abs_lt.mp hx).2
        exact iff_of_false (by linarith) (by linarith)
    exact if_congr hE rfl rfl

private theorem left_row_zero_of_one_side {u w p : Vertex} {route : List Dart}
    (W : EdgeWalk u route w) (hline : u.2 = w.2) (side : Bool)
    (hm : ∀ d ∈ route, rowCrossing p.2 d ≠ 0 → decide (d.tail.1 ≤ p.1) = side) :
    (route.map (leftRowCrossing p.1 p.2)).sum = 0 := by
  cases side with
  | false =>
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
    by_cases hz : rowCrossing p.2 d = 0
    · simp [leftRowCrossing,hz]
    · have h := of_decide_eq_false (hm d hd hz)
      simp [leftRowCrossing,h]
  | true =>
    have hx : route.map (leftRowCrossing p.1 p.2) = route.map (rowCrossing p.2) := by
      apply List.map_congr_left
      intro d hd
      by_cases hz : rowCrossing p.2 d = 0
      · simp [leftRowCrossing,hz]
      · have h := of_decide_eq_true (hm d hd hz)
        simp [leftRowCrossing,h]
    rw [hx,W.rowCrossing_sum_eq_zero_of_same (by rw [hline])]

/-- An arm point at normalized radius at least 0.71 has zero parity if
its horizontal coordinate avoids the gap by 0.04. At the row of the
point all possible crossings are on one side, or the row is vacant. -/
theorem rootedTube_far_parity {u w p : Vertex} {route : List Dart} (W : EdgeWalk u route w)
    (hline : u.2 = w.2) (N : ℝ) (hN : 128 ≤ N) (g : Fin 9)
    (hr : 71/100 ≤ max |(p.1 : ℝ)/N| |(p.2 : ℝ)/N|)
    (hGap : 1/25 ≤ |(p.1 : ℝ)/N-Exposure.entranceGapCoordinate g|)
    (ht : ∀ d ∈ route, rootedAnnularTube (Exposure.entranceGapCoordinate g)
      ((d.point (1/2)).1/N) ((d.point (1/2)).2/N)) :
    (route.map (leftRowCrossing p.1 p.2)).sum = 0 := by
  have hNp : 0 < N := by linarith
  have hsmall := half_unit_div_small hN
  let G := Exposure.entranceGapCoordinate g
  have hCross (d : Dart) (hd : d ∈ route) (hZ : rowCrossing p.2 d ≠ 0) :
      rootedAnnularTube G ((d.tail.1 : ℝ)/N) ((p.2+1/2 : ℝ)/N) := by
    obtain ⟨hx,hy⟩ := rowCrossing_midpoint hZ
    simpa only [hx,hy] using ht d hd
  rcases le_max_iff.mp hr with hX | hY
  · by_cases hsign : (p.1 : ℝ)/N ≤ 0
    · rw [abs_of_nonpos hsign] at hX
      apply left_row_zero_of_one_side W hline false
      intro d hd hz
      have hE := (rootedTube_extent (gap_abs_le g) (hCross d hd hz)).1
      apply decide_eq_false
      rw [← le_div_cross hNp]
      linarith [(abs_le.mp hE).1]
    · rw [abs_of_nonneg (le_of_not_ge hsign)] at hX
      apply left_row_zero_of_one_side W hline true
      intro d hd hz
      have hE := (rootedTube_extent (gap_abs_le g) (hCross d hd hz)).1
      apply decide_eq_true
      rw [← le_div_cross hNp]
      linarith [(abs_le.mp hE).2]
  · by_cases hy : (p.2 : ℝ)/N ≤ 0
    · rw [abs_of_nonpos hy] at hY
      apply left_row_zero_of_one_side W hline false
      intro d hd hz
      have hE := (rootedTube_extent (gap_abs_le g) (hCross d hd hz)).2
      rw [add_div] at hE
      exfalso
      linarith
    · rw [abs_of_nonneg (le_of_not_ge hy)] at hY
      have hRow : (63/100 : ℝ) < (p.2+1/2)/N := by
        rw [add_div]
        have h₀ : 0 ≤ (1/2 : ℝ)/N := by positivity
        linarith
      change 1/25 ≤ |(p.1 : ℝ)/N-G| at hGap
      by_cases hx : (p.1 : ℝ)/N - G ≤ 0
      · rw [abs_of_nonpos hx] at hGap
        apply left_row_zero_of_one_side W hline false
        intro d hd hz
        have hE := rootedTube_near_gap_above (hCross d hd hz) hRow
        apply decide_eq_false
        rw [← le_div_cross hNp]
        linarith [(abs_le.mp hE).1]
      · rw [abs_of_nonneg (le_of_not_ge hx)] at hGap
        apply left_row_zero_of_one_side W hline true
        intro d hd hz
        have hE := rootedTube_near_gap_above (hCross d hd hz) hRow
        apply decide_eq_true
        rw [← le_div_cross hNp]
        linarith [(abs_le.mp hE).2]

theorem midpoint_head_distance (d : Dart) :
    |(d.point (1/2)).1-(d.head.1 : ℝ)| ≤ 1/2 ∧
    |(d.point (1/2)).2-(d.head.2 : ℝ)| ≤ 1/2 := by
  have hm := midpoint_coords d
  rw [hm.1,hm.2]
  rcases d with ⟨⟨x,y⟩,r⟩
  cases r <;> simp [Dart.head,Direction.step] <;> push_cast <;>
    apply abs_le.mpr <;> constructor <;> linarith

private theorem rootedTube_midpoint_outer {g X Y : ℝ} (h : rootedAnnularTube g X Y) :
    62/100 ≤ max |X| |Y| := by
  rcases h with ⟨_,_,h | h | h⟩ | ⟨h,_,_⟩
  · exact (show (62/100 : ℝ) ≤ |Y| by linarith [neg_abs_le Y]).trans (le_max_right _ _)
  · exact h.trans (le_max_left _ _)
  · exact h.1.trans ((le_abs_self _).trans (le_max_right _ _))
  · exact h.trans ((le_abs_self _).trans (le_max_right _ _))

/-- The seven normalized tube rectangles for a top gap. Their
half-width is 0.0002; longitudinal allowance 0.0042 includes the
specified 0.004 extension and the transverse allowance at corners. -/
def rootedUTube (g X Y : ℝ) : Prop :=
  (|X-(g-1/50)| ≤ 1/5000 ∧ 5/8-21/5000 ≤ Y ∧ Y ≤ 1+21/5000) ∨
  (|Y-5/8| ≤ 1/5000 ∧ -(5/8)-21/5000 ≤ X ∧ X ≤ g-1/50+21/5000) ∨
  (|X+5/8| ≤ 1/5000 ∧ |Y| ≤ 5/8+21/5000) ∨
  (|Y+5/8| ≤ 1/5000 ∧ |X| ≤ 5/8+21/5000) ∨
  (|X-5/8| ≤ 1/5000 ∧ |Y| ≤ 5/8+21/5000) ∨
  (|Y-5/8| ≤ 1/5000 ∧ g+1/50-21/5000 ≤ X ∧ X ≤ 5/8+21/5000) ∨
  (|X-(g+1/50)| ≤ 1/5000 ∧ 5/8-21/5000 ≤ Y ∧ Y ≤ 1+21/5000)

theorem rootedUTube_subset_corridor {g X Y : ℝ} (hg : |g| ≤ 2/5)
    (h : rootedUTube g X Y) : rootedAnnularTube g X Y := by
  obtain ⟨hg₁,hg₂⟩ := abs_le.mp hg
  rcases h with ⟨hX,hY,_⟩ | ⟨hY,hX₁,hX₂⟩ | ⟨hX,hY⟩ | ⟨hY,hX⟩ |
    ⟨hX,hY⟩ | ⟨hY,hX₁,hX₂⟩ | ⟨hX,hY,_⟩
  · obtain ⟨h₁,h₂⟩ := abs_le.mp hX
    right
    refine ⟨by linarith,?_,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    rw [abs_of_nonpos (by linarith : X-g ≤ 0)]
    linarith
  · obtain ⟨h₁,h₂⟩ := abs_le.mp hY
    left
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,
      Or.inr (Or.inr ⟨by linarith,?_⟩)⟩
    rw [abs_of_nonpos (by linarith : X-g ≤ 0)]
    linarith
  · obtain ⟨h₁,h₂⟩ := abs_le.mp hX
    left
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hY.trans (by norm_num),Or.inr (Or.inl ?_)⟩
    rw [abs_of_nonpos (by linarith : X ≤ 0)]
    linarith
  · obtain ⟨h₁,h₂⟩ := abs_le.mp hY
    exact Or.inl ⟨hX.trans (by norm_num),abs_le.mpr ⟨by linarith,by linarith⟩,
      Or.inl (by linarith)⟩
  · obtain ⟨h₁,h₂⟩ := abs_le.mp hX
    left
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hY.trans (by norm_num),Or.inr (Or.inl ?_)⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ X)]
    linarith
  · obtain ⟨h₁,h₂⟩ := abs_le.mp hY
    left
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,
      Or.inr (Or.inr ⟨by linarith,?_⟩)⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ X-g)]
    linarith
  · obtain ⟨h₁,h₂⟩ := abs_le.mp hX
    right
    refine ⟨by linarith,?_,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ X-g)]
    linarith

/-- A captured terminal path in the selected top windows. The corridor
is checked on the original darts, so it also contains the erasure. -/
structure RootedCapturedRoute (v : ℕ) (ω : Config) (gap : Fin 9)
    (route : CutStub (square 0 (2^v-1))) : Prop where
  starts_top : route.dart.tail.2 = (2 : ℤ)^v
  ends_top : (reverseStub route ω).dart.tail.2 = (2 : ℤ)^v
  left_window :
    |(route.dart.tail.1 : ℝ)/(2 : ℝ)^v - (Exposure.entranceGapCoordinate gap-1/50)|
      ≤ 1/5000 + ((2 : ℝ)^v)⁻¹
  right_window :
    |((reverseStub route ω).dart.tail.1 : ℝ)/(2 : ℝ)^v - (Exposure.entranceGapCoordinate gap+1/50)|
      ≤ 1/5000 + ((2 : ℝ)^v)⁻¹
  tube : ∀ d ∈ route.trace ω, rootedUTube (Exposure.entranceGapCoordinate gap)
    ((d.point (1/2)).1/(2 : ℝ)^v) ((d.point (1/2)).2/(2 : ℝ)^v)

theorem reference_normalized_far {v : ℕ} (hv : 9 ≤ v) {x : Vertex}
    (h : supRadius 0 x = rootedArmRadius v) :
    71/100 ≤ max |(x.1 : ℝ)/(2 : ℝ)^v| |(x.2 : ℝ)/(2 : ℝ)^v| := by
  let N : ℝ := (2 : ℝ)^v
  have hNp : 0 < N := by positivity
  have hN : 512 ≤ N := by
    have h' : (512 : ℕ) ≤ 2^v := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hv
    dsimp [N]
    exact_mod_cast h'
  have hG : (rootedArmRadius v : ℝ) = max |(x.1 : ℝ)| |(x.2 : ℝ)| := by
    unfold supRadius at h
    simp only [Prod.fst_zero,Prod.snd_zero,sub_zero] at h
    exact_mod_cast h.symm
  have hLower := (rootedArmRadius_normalized v).1
  have hsmall : N⁻¹ < (1 : ℝ)/100 := by
    rw [← one_div]
    exact (div_lt_iff₀ hNp).mpr (by linarith)
  change 71/100 ≤ max |(x.1 : ℝ)/N| |(x.2 : ℝ)/N|
  rw [abs_div,abs_div,abs_of_pos hNp,max_div_div_right hNp.le,← hG]
  change 18/25 - N⁻¹ < (rootedArmRadius v : ℝ)/N at hLower
  linarith

theorem rootedTube_heads_outside_middle {i : ℕ} {d : Dart} {g : ℝ}
    (h : rootedAnnularTube g ((d.point (1/2)).1/(2 : ℝ)^(i+1))
      ((d.point (1/2)).2/(2 : ℝ)^(i+1))) :
    d.head ∉ square 0 (2^i-1) := by
  intro hm
  have hM := rootedTube_midpoint_outer h
  have hD := midpoint_head_distance d
  have hpow : (0 : ℕ) < 2^i := by positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (mem_square 0 d.head (2^i-1)).mp hm
  have hx : |(d.head.1 : ℝ)| ≤ (2 : ℝ)^i - 1 := by
    have hx' : |d.head.1| ≤ ((2^i-1 : ℕ) : ℤ) := by
      apply abs_le.mpr
      simpa using And.intro h₁ h₂
    rw [Nat.cast_sub (by omega)] at hx'
    exact_mod_cast hx'
  have hy : |(d.head.2 : ℝ)| ≤ (2 : ℝ)^i - 1 := by
    have hy' : |d.head.2| ≤ ((2^i-1 : ℕ) : ℤ) := by
      apply abs_le.mpr
      simpa using And.intro h₃ h₄
    rw [Nat.cast_sub (by omega)] at hy'
    exact_mod_cast hy'
  have hpx := abs_sub_le (d.point (1/2)).1 (d.head.1 : ℝ) 0
  have hpy := abs_sub_le (d.point (1/2)).2 (d.head.2 : ℝ) 0
  simp only [sub_zero] at hpx hpy
  rcases le_max_iff.mp hM with hM | hM
  · rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^(i+1))] at hM
    have hB := (le_div_iff₀ (by positivity : (0:ℝ)<2^(i+1))).mp hM
    rw [pow_succ] at hB
    linarith [hD.1,show (0:ℝ) ≤ 2^i by positivity]
  · rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^(i+1))] at hM
    have hB := (le_div_iff₀ (by positivity : (0:ℝ)<2^(i+1))).mp hM
    rw [pow_succ] at hB
    linarith [hD.2,show (0:ℝ) ≤ 2^i by positivity]

/-- The winding and annular exclusion used by the witness are consequences
of the captured route's actual top windows and the U-corridor. -/
noncomputable def rootedAnnularRouteEvidence_of_corridor {i : ℕ} (hi : 9 ≤ i+1) {ω : Config}
    {A : RootedAnnularArms (i+1) ω} {route : CutStub (square 0 (2^(i+1)-1))}
    (hStart : route.dart.tail.2 = (2 : ℤ)^(i+1))
    (hEnd : (reverseStub route ω).dart.tail.2 = (2 : ℤ)^(i+1))
    (hLeft : |(route.dart.tail.1 : ℝ)/(2 : ℝ)^(i+1) -
      (Exposure.entranceGapCoordinate A.gap-1/50)| ≤ 1/5000 + ((2 : ℝ)^(i+1))⁻¹)
    (hRight : |((reverseStub route ω).dart.tail.1 : ℝ)/(2 : ℝ)^(i+1) -
      (Exposure.entranceGapCoordinate A.gap+1/50)| ≤ 1/5000 + ((2 : ℝ)^(i+1))⁻¹)
    (hTube : ∀ d ∈ route.trace ω, rootedAnnularTube (Exposure.entranceGapCoordinate A.gap)
      ((d.point (1/2)).1/(2 : ℝ)^(i+1)) ((d.point (1/2)).2/(2 : ℝ)^(i+1))) :
    RootedAnnularRouteEvidence A route := by
  let N : ℝ := (2 : ℝ)^(i+1)
  let g := Exposure.entranceGapCoordinate A.gap
  let last := (reverseStub route ω).dart.reverse
  let u := route.dart.tail
  let w := last.head
  let j : ℤ := ⌊g*N⌋
  have hN : 512 ≤ N := by
    have h : (512 : ℕ) ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    dsimp [N]
    exact_mod_cast h
  have hNp : 0 < N := by linarith
  have hInv : (1:ℝ)/N ≤ 1/512 := by
    apply (div_le_iff₀ hNp).mpr
    linarith
  have hFloor : (j : ℝ) ≤ g*N ∧ g*N < (j : ℝ)+1 := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  have hJlo : g - 1/N < (j : ℝ)/N := by
    apply (lt_div_iff₀ hNp).mpr
    rw [sub_mul,div_mul_cancel₀ _ hNp.ne']
    linarith [hFloor.2]
  have hJhi : (j : ℝ)/N ≤ g := (div_le_iff₀ hNp).mpr hFloor.1
  have hJ : |((j : ℝ)+1/2)/N-g| ≤ 1/N := by
    have hE : ((j : ℝ)+1/2)/N-g = ((j : ℝ)+1/2-g*N)/N := by
      rw [sub_div,mul_div_cancel_right₀ g hNp.ne']
    rw [hE,abs_div,abs_of_pos hNp,div_le_div_iff_of_pos_right hNp]
    exact abs_le.mpr ⟨by linarith [hFloor.2],by linarith [hFloor.1]⟩
  have hwD : w = (reverseStub route ω).dart.tail := Dart.head_reverse _
  have hTopU : u.2 = (2 : ℤ)^(i+1) := hStart
  have hTopW : w.2 = (2 : ℤ)^(i+1) := hwD.symm ▸ hEnd
  have hl : |(u.1 : ℝ)/N-(g-1/50)| ≤ 1/5000 + 1/N := by
    simpa only [one_div] using hLeft
  have hr : |(w.1 : ℝ)/N-(g+1/50)| ≤ 1/5000 + 1/N := by
    simpa only [one_div,hwD] using hRight
  have hleft : u.1 ≤ j := (le_div_cross hNp).mp (by
    linarith [(abs_le.mp hl).2,hJlo])
  have hright : j < w.1 := lt_of_not_ge (fun hn => by
    have hn' := (le_div_cross hNp).mpr hn
    linarith [(abs_le.mp hr).1,hJhi])
  have hline : u.2 = w.2 := hTopU.trans hTopW.symm
  let n := (w.1-u.1).toNat
  let L := (eraseCutTrace route ω).map Arrival.dart ++ [last]
  let closing := westClosure w n
  have hlast : (route.trace ω).getLast? = some last := terminal_last?_eq_reverseStub ω route
  have hWalk : EdgeWalk u L w := CutStub.erasedCutTrace_edgeWalk route ω last hlast
  have hSub : L.Sublist (route.trace ω) := CutStub.erasedCutTrace_append_sublist route ω last hlast
  have hClose : EdgeWalk w closing u := by
    have hn : (n : ℤ) = w.1-u.1 := Int.toNat_of_nonneg (by omega)
    have he : (w.1-(n : ℤ),w.2) = u := Prod.ext (by omega) hline.symm
    exact he ▸ westClosure_walk w n
  have hOut : ∀ d ∈ closing, d.head ∉ square 0 (2^(i+1)-1) ∧
      d.tail ∉ square 0 (2^(i+1)-1) := by
    intro d hd
    obtain ⟨hdt,hdh⟩ := westClosure_same_row w n d hd
    have hpow : (0 : ℕ) < 2^(i+1) := by positivity
    have out (x : Vertex) (hx : x.2 = (2 : ℤ)^(i+1)) : x ∉ square 0 (2^(i+1)-1) := by
      intro hm
      have hm' := (mem_square _ _ _).mp hm
      have hcalc : (((2^(i+1)-1 : ℕ)) : ℤ) = (2 : ℤ)^(i+1)-1 := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ (2:ℕ)^(i+1))]
        rfl
      have h := hm'.2.2.2
      simp only [Prod.snd_zero,zero_add,hx,hcalc] at h
      omega
    exact ⟨out _ (hdh.trans hTopW),out _ (hdt.trans hTopW)⟩
  have ht (d : Dart) (hd : d ∈ L) : rootedAnnularTube g
      ((d.point (1/2)).1/N) ((d.point (1/2)).2/N) :=
    hTube d (hSub.subset hd)
  have hcore (x : ℤ) (hx : |(x : ℝ)| ≤ 1) : contourParity (L ++ closing) (x,0) = 1 := by
    unfold contourParity
    rw [List.map_append,List.sum_append,closing_row_zero,add_zero]
    exact rootedTube_core_parity hWalk N (by linarith) A.gap j x hJ hx
      ⟨hleft,by rw [hTopU]; positivity⟩ hright ht
  have hfar (x : Vertex) (hx : supRadius 0 x = rootedArmRadius (i+1))
      (hg : (1:ℝ)/25 ≤ |(x.1 : ℝ)/N-g|) : contourParity (L ++ closing) x = 0 := by
    unfold contourParity
    rw [List.map_append,List.sum_append,closing_row_zero,add_zero]
    exact rootedTube_far_parity hWalk hline N (by linarith) A.gap
      (reference_normalized_far hi hx) hg ht
  have hlAbs : |(u.1 : ℝ)/N-g| ≤ 101/5000 + N⁻¹ := by
    have h := abs_sub_le ((u.1 : ℝ)/N) (g-1/50) g
    have h' : |(g-1/50)-g| = (1 : ℝ)/50 := by rw [show g-1/50-g = -(1/50) by ring]; norm_num
    rw [h'] at h
    rw [← one_div]
    linarith only [h,hl]
  have hrAbs : |(w.1 : ℝ)/N-g| ≤ 101/5000 + N⁻¹ := by
    have h := abs_sub_le ((w.1 : ℝ)/N) (g+1/50) g
    have h' : |(g+1/50)-g| = (1 : ℝ)/50 := by rw [show g+1/50-g = 1/50 by ring]; norm_num
    rw [h'] at h
    rw [← one_div]
    linarith only [h,hr]
  refine ⟨last,hlast,closing,hClose,hOut,?_,?_,?_,hlAbs,by rwa [hwD] at hrAbs⟩
  · change contourParity (L ++ closing) A.referenceLeft ≠ contourParity (L ++ closing) (0,0)
    rw [hfar A.referenceLeft A.left_radius (A.gap_avoids 2)]
    rw [hcore 0 (by norm_num)]
    decide
  · change contourParity (L ++ closing) A.referenceRight ≠ contourParity (L ++ closing) (1,0)
    rw [hfar A.referenceRight A.right_radius (A.gap_avoids 3)]
    rw [hcore 1 (by norm_num)]
    decide
  · intro a ha
    exact rootedTube_heads_outside_middle (ht a.dart
      (List.mem_append_left _ (List.mem_map_of_mem ha)))

noncomputable def RootedCapturedRoute.evidence {i : ℕ} (hi : 9 ≤ i+1) {ω : Config}
    {A : RootedAnnularArms (i+1) ω} {route : CutStub (square 0 (2^(i+1)-1))}
    (H : RootedCapturedRoute (i+1) ω A.gap route) : RootedAnnularRouteEvidence A route :=
  rootedAnnularRouteEvidence_of_corridor hi H.starts_top H.ends_top H.left_window H.right_window
    (fun d hd => rootedUTube_subset_corridor (gap_abs_le A.gap) (H.tube d hd))

end Lorentz.Geometry
