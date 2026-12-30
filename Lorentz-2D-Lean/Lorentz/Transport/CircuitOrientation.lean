module

public import Lorentz.Transport.CircuitGeometry
public import Lorentz.CollisionSupport

@[expose] public section

namespace Lorentz.Transport

open Geometry Surgery Function
open scoped Classical

/-- Rotating the actual physical field and the marked start conjugates
the directed circuit, including its canonical trace length. -/
theorem circuitTrace_rotate_of_periodic {ω : Config} {tag : Dart} (hp : Periodic ω tag) :
    Periodic (rotateConfig ω) tag.rotate ∧
      circuitTrace (rotateConfig ω) tag.rotate = (circuitTrace ω tag).map Dart.rotate := by
  let p := minimalPeriod (successor ω) tag
  have hp₀ : 0 < p := periodic_minimalPeriod_pos hp
  have h (i : ℕ) : ((successor (rotateConfig ω))^[i] tag.rotate) =
      ((successor ω)^[i] tag).rotate := ((rotate_successor ω).iterate_right i tag).symm
  have hc : IsPeriodicPt (successor (rotateConfig ω)) p tag.rotate :=
    (h p).trans (congrArg Dart.rotate iterate_minimalPeriod)
  let t := minimalPeriod (successor (rotateConfig ω)) tag.rotate
  have ht₀ : 0 < t := hc.minimalPeriod_pos hp₀
  have hclose : IsPeriodicPt (successor ω) t tag := by
    apply rotateDart_injective
    exact (h t).symm.trans iterate_minimalPeriod
  have he : t = p := (hc.minimalPeriod_le hp₀).antisymm (hclose.minimalPeriod_le ht₀)
  refine ⟨⟨p,hp₀,hc⟩,?_⟩
  unfold circuitTrace
  change (List.range t).map _ = _
  rw [he,List.map_map]
  exact List.map_congr_left (fun i _ ↦ h i)

/-- All four oriented charts preserve the physical circuit orbit by
coordinate rotation, with no additional traversal choice. -/
theorem circuitTrace_rotate_iterate_of_periodic {ω : Config} {tag : Dart} (hp : Periodic ω tag)
    (k : ℕ) :
    Periodic ((rotateConfig^[k]) ω) ((Dart.rotate^[k]) tag) ∧
      circuitTrace ((rotateConfig^[k]) ω) ((Dart.rotate^[k]) tag) =
        (circuitTrace ω tag).map (Dart.rotate^[k]) := by
  induction k with
  | zero => exact ⟨hp,by simp⟩
  | succ k ih =>
    obtain ⟨hp',he⟩ := circuitTrace_rotate_of_periodic ih.1
    rw [ih.2,List.map_map] at he
    simpa only [iterate_succ_apply',iterate_succ'] using (And.intro hp' he)


private theorem abs_coord_large_of_euclidean {p q : Point} {D : ℝ} (hD : 0 < D)
    (h : D ≤ euclideanDistance p q) :
    ∃ a : Axis, 2*D/3 ≤ |a.coord p - a.coord q| := by
  by_contra! hn
  have hX : |p.1-q.1| < 2*D/3 := hn .horizontal
  have hY : |p.2-q.2| < 2*D/3 := hn .vertical
  have hx := pow_lt_pow_left₀ hX (abs_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)
  have hy := pow_lt_pow_left₀ hY (abs_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)
  rw [sq_abs] at hx hy
  have hE := pow_le_pow_left₀ hD.le h 2
  rw [euclideanDistance_sq] at hE
  nlinarith only [hx,hy,hE,sq_nonneg D]

private theorem walkVertices_rotate_iterate (x : Vertex) (L : List Dart) (k : ℕ) :
    walkVertices ((rotateVertex^[k]) x) (L.map (Dart.rotate^[k])) =
      (walkVertices x L).map (rotateVertex^[k]) := by
  simp only [walkVertices,List.map_cons,List.map_map]
  congr 2
  funext z
  exact iterated_rotatedDart_head z k

private theorem rotation_lower_axis (a : Axis) (reverse : Bool) :
    ∃ k : Fin 4, ∀ x : Vertex, ((rotateVertex^[k.val]) x).2 =
      if reverse then -latticeCoordinate a x else latticeCoordinate a x := by
  cases a <;> cases reverse
  · exact ⟨1,fun _ ↦ rfl⟩
  · exact ⟨3,fun _ ↦ rfl⟩
  · exact ⟨0,fun _ ↦ rfl⟩
  · exact ⟨2,fun _ ↦ rfl⟩

/-- Once a supporting axis is chosen, either of its extremes admits
the concrete lower-row chart of the same physical circuit. Choosing the
farther extreme from the marked vertex leaves a third of the diameter
as separation, before the small tube offset. -/
theorem circuitInBin_rotated_support_far_from {ω : Config} {tag : Dart} (hp : Periodic ω tag)
    {v : ℕ} (hv : circuitInBin (circuitTrace ω tag) v) (x : Vertex)
    :
    ∃ (k : Fin 4) (near far : Vertex) (walk : List Dart),
      let Ω := (rotateConfig^[k.val]) ω
      let e := (Dart.rotate^[k.val]) tag
      let L := circuitTrace Ω e
      near ∈ walkVertices e.tail L ∧ far ∈ walkVertices e.tail L ∧
      EdgeWalk near walk far ∧ (∀ d ∈ walk, d ∈ L) ∧
      (∀ d ∈ L, near.2 ≤ d.tail.2 ∧ near.2 ≤ d.head.2) ∧
      (near.2 : ℝ) + 2*(2 : ℝ)^v/3 ≤ far.2 ∧
      (near.2 : ℝ) + (2 : ℝ)^v/3 ≤ ((rotateVertex^[k.val]) x).2 := by
  classical
  obtain ⟨p,hp',z,hz,hDiam⟩ := hv.1
  obtain ⟨a,hA⟩ := abs_coord_large_of_euclidean (pow_pos (by norm_num) _) hDiam
  obtain ⟨lo,hi,hlo,hhi,hbound,hP⟩ := circuit_axis_extrema hp a
  have hspan : 2*(2 : ℝ)^v/3 ≤ a.coord hi.toPoint - a.coord lo.toPoint := by
    exact hA.trans (abs_le.mpr ⟨by linarith only [(hP p hp').1,(hP z hz).2],
      by linarith only [(hP p hp').2,(hP z hz).1]⟩)
  have hspan' : 2*(2 : ℝ)^v/3 ≤ (latticeCoordinate a hi : ℝ) - latticeCoordinate a lo := by
    simpa only [coord_at_vertex] using hspan
  have hsep : ((latticeCoordinate a lo : ℝ) + (2 : ℝ)^v/3 ≤ latticeCoordinate a x) ∨
      ((latticeCoordinate a x : ℝ) + (2 : ℝ)^v/3 ≤ latticeCoordinate a hi) := by
    by_contra! hn
    linarith only [hspan',hn.1,hn.2]
  let rev : Bool := decide ¬ ((latticeCoordinate a lo : ℝ) + (2 : ℝ)^v/3 ≤ latticeCoordinate a x)
  let near₀ := if rev then hi else lo
  let far₀ := if rev then lo else hi
  obtain ⟨k,hk⟩ := rotation_lower_axis a rev
  let V := rotateVertex^[k.val]
  let e := (Dart.rotate^[k.val]) tag
  let Ω := (rotateConfig^[k.val]) ω
  let L := circuitTrace Ω e
  let near := V near₀
  let far := V far₀
  obtain ⟨hper,he⟩ := circuitTrace_rotate_iterate_of_periodic hp k.val
  have hmap : walkVertices e.tail L = (walkVertices tag.tail (circuitTrace ω tag)).map V := by
    change walkVertices e.tail (circuitTrace ((rotateConfig^[k.val]) ω) e) = _
    rw [he,show e.tail = V tag.tail from iterated_rotatedDart_tail tag k.val]
    exact walkVertices_rotate_iterate _ _ _
  have hNear : near ∈ walkVertices e.tail L := by
    rw [hmap]
    exact List.mem_map_of_mem (by cases hrev : rev <;> first | simpa [near₀,hrev] using hlo | simpa [near₀,hrev] using hhi)
  have hFar : far ∈ walkVertices e.tail L := by
    rw [hmap]
    exact List.mem_map_of_mem (by cases hrev : rev <;> first | simpa [far₀,hrev] using hhi | simpa [far₀,hrev] using hlo)
  have hmin (y : Vertex) (hy : y ∈ walkVertices e.tail L) : near.2 ≤ y.2 := by
    obtain ⟨z,hz',rfl⟩ := List.mem_map.mp (hmap ▸ hy)
    have hh := hbound z hz'
    change (V near₀).2 ≤ (V z).2
    rw [hk near₀,hk z]
    cases hrev : rev
    · simpa [near₀,hrev] using hh.1
    · simpa [near₀,hrev] using hh.2
  obtain ⟨walk,hw,hsub,_⟩ := (circuitTrace_walk hper).closed_supporting_arc Prod.snd near far
    hNear hFar hmin
  refine ⟨k,near,far,walk,hNear,hFar,hw,hsub,?_,?_,?_⟩
  · intro d hd
    exact ((circuitTrace_walk hper).dart_endpoints_mem_walkVertices hd).imp (hmin _) (hmin _)
  · change ((V near₀).2 : ℝ) + 2*(2:ℝ)^v/3 ≤ (V far₀).2
    rw [hk near₀,hk far₀]
    cases hrev : rev <;> simp [near₀,far₀,hrev] <;> linarith only [hspan']
  · change ((V near₀).2 : ℝ) + (2:ℝ)^v/3 ≤ (V x).2
    rw [hk near₀,hk x]
    cases hrev : rev
    · have h := of_not_not (by simpa only [rev,decide_eq_false_iff_not] using hrev)
      simpa [near₀,hrev] using h
    · have h := (decide_eq_true_iff.mp hrev)
      have hh := hsep.resolve_left h
      simp [near₀,hrev]
      linarith only [hh]


/-- The actual contact in a rounded return tube is far enough from the
mark for the small-circuit threshold translation. The offset of the
return tube fits inside the gap from one third to one quarter. -/
theorem chosenRotatedContact_far_from_mark {v : ℕ} (hv : 530 ≤ v) (k : Fin 256)
    (near x : Vertex) (hsep : (near.2 : ℝ) + (2 : ℝ)^v/3 ≤ x.2)
    (e : Dart) (htube : supportTube (transportRouteUnit v k : ℝ)
      (e.point (1/2) - lowerSupportOrigin near (transportRouteUnit v k))) :
    (2 : ℝ)^v/4 ≤ dist x.toPoint e.head.toPoint := by
  have hu : 0 < transportRouteUnit v k := by unfold transportRouteUnit; positivity
  have hrad := (roundedReturn_vertex_radius hu htube
    (show e.head = e.tail ∨ e.head = e.head from Or.inr rfl)).2
  have hdist : dist e.head.toPoint near.toPoint ≤ (17/2 : ℝ) * transportRouteUnit v k := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact hrad
  have hx : (2 : ℝ)^v/3 ≤ dist x.toPoint near.toPoint := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact (show (2 : ℝ)^v/3 ≤ |(x.2 : ℝ) - near.2| by
      exact (show (2 : ℝ)^v/3 ≤ (x.2 : ℝ)-near.2 by linarith only [hsep]).trans (le_abs_self _)).trans
        (le_max_right _ _)
  have hsmall := transportCircuit_unit_le_span v hv k
  have hm : (17/2 : ℝ) * transportRouteUnit v k ≤ (2 : ℝ)^v/12 := by
    have hPow : (transportRouteUnit v k : ℝ) ≤ (2 : ℝ)^v/128 := by
      rw [transportRouteUnit_eq v k hv,Nat.cast_pow,Nat.cast_ofNat,le_div_iff₀ (by norm_num)]
      rw [show (128 : ℝ) = 2^7 by norm_num,← pow_add]
      have hk := k.isLt
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [hPow,show (0 : ℝ) ≤ 2^v by positivity]
  have ht := dist_triangle x.toPoint e.head.toPoint near.toPoint
  linarith only [hx,ht,hdist,hm]

end Lorentz.Transport
