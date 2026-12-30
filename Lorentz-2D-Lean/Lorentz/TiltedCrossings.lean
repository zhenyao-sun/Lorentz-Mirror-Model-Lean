module

public import Lorentz.RectangleSeparation
public import Lorentz.SupportLine

@[expose] public section

namespace Lorentz.Geometry

open unitInterval

private theorem convex_average_between (x y : ℝ) (t : I) :
    (1-(t:ℝ))*x + (t:ℝ)*y ∈ Set.Icc (min x y) (max x y) := by
  have h₀ := t.property.1
  have h₁ := sub_nonneg.mpr t.property.2
  exact ⟨by nlinarith [mul_nonneg h₁ (sub_nonneg.mpr (min_le_left x y)),
    mul_nonneg h₀ (sub_nonneg.mpr (min_le_right x y))],
    by nlinarith [mul_nonneg h₁ (sub_nonneg.mpr (le_max_left x y)),
      mul_nonneg h₀ (sub_nonneg.mpr (le_max_right x y))]⟩

private theorem integer_intervals_overlap (a b c d : ℤ) (r : ℝ)
    (h₁ : r ∈ Set.Icc (min (a : ℝ) b) (max (a : ℝ) b))
    (h₂ : r ∈ Set.Icc (min (c : ℝ) d) (max (c : ℝ) d)) :
    ∃ x : ℤ, x ∈ Set.Icc (min a b) (max a b) ∧ x ∈ Set.Icc (min c d) (max c d) := by
  refine ⟨max (min a b) (min c d), ⟨le_max_left _ _, ?_⟩, le_max_right _ _, ?_⟩
  · apply max_le (min_le_max)
    exact_mod_cast h₂.1.trans h₁.2
  · refine max_le ?_ min_le_max
    exact_mod_cast h₁.1.trans h₂.2

private theorem endpoint_of_in_dart_box (e : Dart) (v : Vertex)
    (hx : v.1 ∈ Set.Icc (min e.tail.1 e.head.1) (max e.tail.1 e.head.1))
    (hy : v.2 ∈ Set.Icc (min e.tail.2 e.head.2) (max e.tail.2 e.head.2)) :
    v = e.tail ∨ v = e.head := by
  rcases e with ⟨⟨i,j⟩,d⟩
  rcases v with ⟨x,y⟩
  cases d <;> simp [Dart.head, Direction.step, Set.mem_Icc] at hx hy ⊢ <;> omega

/-- Two lattice segments that meet in the real embedding share a lattice
endpoint. Interior overlaps and reverse orientations are allowed. -/
theorem dart_point_eq_common_endpoint (a b : Dart) (s t : I) (h : a.point s = b.point t) :
    ∃ x : Vertex, (a.tail = x ∨ a.head = x) ∧ (b.tail = x ∨ b.head = x) := by
  have hx (d : Dart) (r : I) : (d.point r).1 ∈ Set.Icc
      (min (d.tail.1 : ℝ) d.head.1) (max (d.tail.1 : ℝ) d.head.1) :=
    convex_average_between _ _ r
  have hy (d : Dart) (r : I) : (d.point r).2 ∈ Set.Icc
      (min (d.tail.2 : ℝ) d.head.2) (max (d.tail.2 : ℝ) d.head.2) :=
    convex_average_between _ _ r
  obtain ⟨x, hxa, hxb⟩ := integer_intervals_overlap _ _ _ _ _ (hx a s) (h ▸ hx b t)
  obtain ⟨y, hya, hyb⟩ := integer_intervals_overlap _ _ _ _ _ (hy a s) (h ▸ hy b t)
  exact ⟨(x,y), (endpoint_of_in_dart_box a (x,y) hxa hya).imp Eq.symm Eq.symm,
    (endpoint_of_in_dart_box b (x,y) hxb hyb).imp Eq.symm Eq.symm⟩

private def dartPath (d : Dart) : Path d.tail.toPoint d.head.toPoint where
  toFun t := d.point t
  continuous_toFun := by unfold Dart.point; fun_prop
  source' := by simp [Dart.point]
  target' := by simp [Dart.point]

private theorem EdgeWalk.nil_endpoints {u v : Vertex} (h : EdgeWalk u [] v) : u = v := by
  cases h
  rfl

/-- A nonempty lattice edge walk has a polygonal parametrization, with no
extra points outside its original bonds. -/
theorem EdgeWalk.exists_polygonalPath {l : List Dart} {a b : Vertex} (h : EdgeWalk a l b)
    (hne : l ≠ []) : ∃ P : Path a.toPoint b.toPoint,
      ∀ t : I, ∃ d ∈ l, ∃ s : I, P t = d.point s := by
  induction h with
  | nil _ => exact (hne rfl).elim
  | @cons d l b h ih =>
    by_cases he : l = []
    · subst l
      exact ⟨(dartPath d).cast rfl (congrArg Vertex.toPoint h.nil_endpoints.symm), fun t ↦ ⟨d, by simp, t, rfl⟩⟩
    · obtain ⟨P, hP⟩ := ih he
      refine ⟨(dartPath d).trans P, fun t ↦ ?_⟩
      have hr : ((dartPath d).trans P) t ∈ Set.range (dartPath d) ∪ Set.range P := by
        rw [← Path.trans_range]
        exact Set.mem_range_self t
      rcases hr with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact ⟨d, by simp, s, hs.symm⟩
      · obtain ⟨e, he, p, hp⟩ := hP s
        exact ⟨e, List.mem_cons_of_mem _ he, p, hs.symm.trans hp⟩

/-- Two finite, nonempty lattice walks meet when their projected endpoints
bracket one another in two independent real coordinates. An injective frame
permits grid-aligned, rotated or oblique coordinates. -/
theorem tilted_strip_walks_meet {l m : List Dart} {a b c d : Vertex}
    (hP : EdgeWalk a l b) (hQ : EdgeWalk c m d) (hl : l ≠ []) (hm : m ≠ [])
    (frame : C(Point, ℂ)) (hinj : Function.Injective frame)
    (hX : ∀ e ∈ m, ∀ t : I, (frame a.toPoint).re ≤ (frame (e.point t)).re ∧
      (frame (e.point t)).re ≤ (frame b.toPoint).re)
    (hY : ∀ e ∈ l, ∀ t : I, (frame c.toPoint).im ≤ (frame (e.point t)).im ∧
      (frame (e.point t)).im ≤ (frame d.toPoint).im) :
    ∃ p ∈ l, ∃ q ∈ m, ∃ x : Vertex, (p.tail = x ∨ p.head = x) ∧ (q.tail = x ∨ q.head = x) := by
  obtain ⟨P,hPt⟩ := hP.exists_polygonalPath hl
  obtain ⟨Q,hQt⟩ := hQ.exists_polygonalPath hm
  obtain ⟨s,t,hst⟩ := continuous_strip_crossings_meet (frame.comp P.toContinuousMap)
    (frame.comp Q.toContinuousMap)
    (fun t ↦ by
      obtain ⟨e,he,r,hr⟩ := hQt t
      simpa only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, P.source, P.target, hr] using hX e he r)
    (fun t ↦ by
      obtain ⟨e,he,r,hr⟩ := hPt t
      simpa only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, Q.source, Q.target, hr] using hY e he r)
  obtain ⟨p,hp,s',hs⟩ := hPt s
  obtain ⟨q,hq,t',ht⟩ := hQt t
  exact ⟨p,hp,q,hq,dart_point_eq_common_endpoint p q s' t' (hs.symm.trans ((hinj hst).trans ht))⟩

end Lorentz.Geometry
