module

public import Lorentz.ScalePieces
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ForwardPacking

open Function Lorentz.Geometry Lorentz.Surgery

private theorem distance_le_coordinate_sum (p q : Point) :
    euclideanDistance p q ≤ |p.1 - q.1| + |p.2 - q.2| := by
  unfold euclideanDistance
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · have hx := sq_abs (p.1 - q.1)
    have hy := sq_abs (p.2 - q.2)
    nlinarith only [hx, hy, mul_nonneg (abs_nonneg (p.1 - q.1)) (abs_nonneg (p.2 - q.2))]

private theorem depthProfile_toPoint (axis : Axis) (ω : Config) (e : Dart) (i : ℕ) :
    axis.coord (Vertex.toPoint ((successor ω)^[i] e).tail) = (depthProfile axis ω e i : ℝ) := by
  cases axis <;> rfl

/-- Each clipped point projects between two vertex depths of the complete dart list. -/
private theorem coordinate_between_vertex_depths (ω : Config) (e : Dart) (l : List Dart)
    (hfirst : l.head? = some e) (hf : TraceSegment.follows ω l)
    (axis : Axis) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    {p : Point} (hp : p ∈ TraceSegment.trimmedPoints l a b) :
    (∃ i ≤ l.length, (depthProfile axis ω e i : ℝ) ≤ axis.coord p) ∧
      (∃ j ≤ l.length, axis.coord p ≤ (depthProfile axis ω e j : ℝ)) := by
  obtain ⟨i, t, ht, rfl⟩ := hp
  have hf' := follows_getElem_iterate ω e l hfirst hf i.val i.isLt
  have hlo : 0 ≤ TraceSegment.lower a i := by
    unfold TraceSegment.lower
    split <;> simp [ha.1]
  have hhi : TraceSegment.upper b l.length i ≤ 1 := by
    unfold TraceSegment.upper
    split <;> simp [hb.2]
  have ht₀ := hlo.trans ht.1
  have ht₁ := ht.2.trans hhi
  have hcoord :
      axis.coord ((l.get i).point t) =
        (1 - t) * (depthProfile axis ω e i.val : ℝ) +
          t * (depthProfile axis ω e (i.val + 1) : ℝ) := by
    rw [List.get_eq_getElem, hf', Axis.coord_dart_point, depthProfile_toPoint,
      ← successor_tail, ← iterate_succ_apply' (successor ω) i.val e, depthProfile_toPoint]
  by_cases h : (depthProfile axis ω e i.val : ℝ) ≤ depthProfile axis ω e (i.val + 1)
  · refine ⟨⟨i.val, i.isLt.le, ?_⟩, ⟨i.val + 1, i.isLt, ?_⟩⟩
    · rw [hcoord]
      nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr h)]
    · rw [hcoord]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr h)]
  · have h' : (depthProfile axis ω e (i.val + 1) : ℝ) ≤ depthProfile axis ω e i.val :=
      le_of_lt (lt_of_not_ge h)
    refine ⟨⟨i.val + 1, i.isLt, ?_⟩, ⟨i.val, i.isLt.le, ?_⟩⟩
    · rw [hcoord]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr h')]
    · rw [hcoord]
      nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr h')]

private theorem opposite_vertices_of_span (ω : Config) (e : Dart) (l : List Dart)
    (hfirst : l.head? = some e) (hf : TraceSegment.follows ω l)
    {a b span : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    {p q : Point} (hp : p ∈ TraceSegment.trimmedPoints l a b)
    (hq : q ∈ TraceSegment.trimmedPoints l a b) (hdiam : span ≤ euclideanDistance p q) :
    ∃ axis : Axis, ∃ i ≤ l.length, ∃ j ≤ l.length,
      span / 2 ≤ (depthProfile axis ω e j : ℝ) - (depthProfile axis ω e i : ℝ) := by
  have hsum := hdiam.trans (distance_le_coordinate_sum p q)
  have haxis : ∃ axis : Axis, span / 2 ≤ |axis.coord p - axis.coord q| := by
    by_cases hx : span / 2 ≤ |p.1 - q.1|
    · exact ⟨.horizontal, hx⟩
    · refine ⟨.vertical, ?_⟩
      change span / 2 ≤ |p.2 - q.2|
      linarith only [hsum, lt_of_not_ge hx]
  obtain ⟨axis, hax⟩ := haxis
  have hP := coordinate_between_vertex_depths ω e l hfirst hf axis ha hb hp
  have hQ := coordinate_between_vertex_depths ω e l hfirst hf axis ha hb hq
  by_cases hpq : axis.coord p ≤ axis.coord q
  · obtain ⟨i, hi, hlow⟩ := hP.1
    obtain ⟨j, hj, hhigh⟩ := hQ.2
    refine ⟨axis, i, hi, j, hj, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hpq)] at hax
    linarith only [hax, hlow, hhigh]
  · obtain ⟨i, hi, hlow⟩ := hQ.1
    obtain ⟨j, hj, hhigh⟩ := hP.2
    refine ⟨axis, i, hi, j, hj, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hpq))] at hax
    linarith only [hax, hlow, hhigh]

private theorem interval_sublist (l : List Dart) (i j : ℕ) :
    (dartInterval l i j).Sublist l :=
  (List.take_prefix _ _).sublist.trans (List.drop_sublist _ _)

private theorem interval_tail_endpoint (ω : Config) (e : Dart) (l : List Dart)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ l.length) :
    (successor ω)^[(dartInterval l i j).length] ((successor ω)^[i] e) = (successor ω)^[j] e := by
  rw [dartInterval_length _ hj, ← iterate_add_apply, Nat.sub_add_cancel hij]

private theorem last_head_eq_tail_after (ω : Config) (e : Dart) (l : List Dart)
    (hfirst : l.head? = some e) (hf : TraceSegment.follows ω l) (hn : 0 < l.length) :
    (l[l.length - 1]'(by omega)).head = ((successor ω)^[l.length] e).tail := by
  rw [follows_getElem_iterate ω e l hfirst hf]
  nth_rewrite 2 [show l.length = l.length - 1 + 1 by omega]
  rw [iterate_succ_apply', successor_tail]

private theorem support_sublist {l m : List Dart} (h : l.Sublist m) :
    TraceSegment.support l ⊆ TraceSegment.support m := by
  intro e he
  exact List.mem_toFinset.mpr ((h.map Dart.bond).subset (List.mem_toFinset.mp he))

private theorem reverse_bond_list (l : List Dart) :
    (l.reverse.map Dart.reverse).map Dart.bond = (l.map Dart.bond).reverse := by
  simp [List.map_map, Function.comp_def, List.map_reverse]

/-- Reversal exchanges the initial tail and final head of a followed interval. -/
private theorem reversed_path_endpoints (ω : Config) (e : Dart) (l : List Dart)
    (hfirst : l.head? = some e) (hf : TraceSegment.follows ω l) (hn : 0 < l.length) :
    ∃ e' : Dart,
      (l.reverse.map Dart.reverse).head? = some e' ∧
      e'.tail = ((successor ω)^[l.length] e).tail ∧
      ((successor ω)^[l.length] e').tail = e.tail := by
  let e' := (l[l.length - 1]'(by omega)).reverse
  have hstart : (l.reverse.map Dart.reverse).head? = some e' := by
    rw [List.head?_map, List.head?_reverse, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega)]
    rfl
  refine ⟨e', hstart, last_head_eq_tail_after ω e l hfirst hf hn, ?_⟩
  have hn' : 0 < (l.reverse.map Dart.reverse).length := by simpa using hn
  have h := last_head_eq_tail_after ω e' (l.reverse.map Dart.reverse) hstart
    (follows_reverse ω l hf) hn'
  have h0 : l[0]'hn = e := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hn] at hfirst
    exact Option.some.inj hfirst
  rw [List.getElem_map, List.getElem_reverse, Dart.head_reverse] at h
  have hidx : l.length - 1 - (l.length - 1) = 0 := Nat.sub_self _
  simpa only [List.length_map, List.length_reverse, hidx, h0] using h.symm

/-- The diameter of a clipped interval supplies positively oriented depth on a followed
subinterval, possibly reversed. Its physical support remains inside the original support. -/
theorem exists_oriented_depth (ω : Config) {l : List Dart} {region : Set Point}
    {span : ℝ} (hadm : TraceSegment.admissible ω region span l)
    (k r : ℕ) (hkr : 0 < k * r) (hspan : (k : ℝ) * r ≤ span / 2) :
    ∃ (path : List Dart) (start : Dart) (axis : Axis),
      path.head? = some start ∧ TraceSegment.follows ω path ∧
      (path.map Dart.bond).Nodup ∧ TraceSegment.support path ⊆ TraceSegment.support l ∧
      ∃ n ≤ path.length,
        depthProfile axis ω start 0 + (k : ℤ) * r ≤ depthProfile axis ω start n := by
  obtain ⟨hn, hnd, hf, a, b, ha, hb, _, _, p, hp, q, hq, hpq⟩ := hadm
  have hlen : 0 < l.length := List.length_pos_iff.mpr hn
  let e := l[0]'hlen
  have he : l.head? = some e := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]
  obtain ⟨axis, i, hi, j, hj, hd⟩ := opposite_vertices_of_span ω e l he hf ha hb hp hq hpq
  have hD : depthProfile axis ω e i + (k : ℤ) * r ≤ depthProfile axis ω e j := by
    exact_mod_cast (show (depthProfile axis ω e i : ℝ) + (k : ℝ) * r ≤ depthProfile axis ω e j by
      linarith only [hspan, hd])
  have hkri : 0 < (k : ℤ) * r := by exact_mod_cast hkr
  have hne : i ≠ j := by intro h; subst j; linarith only [hD, hkri]
  rcases lt_or_gt_of_ne hne with hij | hij
  · let path := dartInterval l i j
    let start := (successor ω)^[i] e
    refine ⟨path, start, axis, dartInterval_head?_eq ω e l he hf hij hj,
      follows_dartInterval ω hf i j, dartInterval_bond_nodup hnd i j,
      support_sublist (interval_sublist l i j), path.length, le_rfl, ?_⟩
    have hEnd := interval_tail_endpoint ω e l hij.le hj
    cases axis <;> simpa only [depthProfile, path, start, iterate_zero_apply, hEnd] using hD
  · let path := dartInterval l j i
    let start := (successor ω)^[j] e
    have hstart := dartInterval_head?_eq ω e l he hf hij hi
    have hfollow := follows_dartInterval ω hf j i
    have hpos : 0 < path.length := by
      change 0 < (dartInterval l j i).length
      rw [dartInterval_length _ hi]
      omega
    obtain ⟨e', he', heTail, heEnd⟩ :=
      reversed_path_endpoints ω start path hstart hfollow hpos
    refine ⟨path.reverse.map Dart.reverse, e', axis, he', follows_reverse ω path hfollow, ?_, ?_,
      path.length, by simp, ?_⟩
    · rw [reverse_bond_list, List.nodup_reverse]
      exact dartInterval_bond_nodup hnd j i
    · unfold TraceSegment.support
      rw [reverse_bond_list, List.toFinset_reverse]
      exact support_sublist (interval_sublist l j i)
    · have heTail' : e'.tail = ((successor ω)^[i] e).tail :=
        heTail.trans (congrArg Dart.tail (interval_tail_endpoint ω e l hij.le hi))
      cases axis <;>
        simpa only [depthProfile, iterate_zero_apply, heTail', heEnd, start] using hD

end Lorentz.ForwardPacking
