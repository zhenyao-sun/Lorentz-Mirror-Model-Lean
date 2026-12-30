module

public import Lorentz.CanonicalCollisionArc
public import Lorentz.ExtremalWalk

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.BackwardMoments

theorem rotateDart_reverse (d : Dart) : d.reverse.rotate = d.rotate.reverse := by
  rcases d with ⟨⟨x,y⟩,k⟩
  cases k <;> simp [Dart.rotate, Dart.reverse, Dart.head, rotateVertex,
    Direction.quarterTurn, Direction.opposite, Direction.step, add_comm]

theorem rotateDart_bond_eq {d e : Dart} (h : d.bond = e.bond) : d.rotate.bond = e.rotate.bond := by
  rcases (Dart.bond_eq_iff _ _).mp h with rfl | rfl
  · rfl
  · rw [rotateDart_reverse, Dart.bond_reverse]

theorem iterated_rotateDart_bond_eq {d e : Dart} (h : d.bond = e.bond) (n : ℕ) :
    ((Dart.rotate^[n]) d).bond = ((Dart.rotate^[n]) e).bond := by
  induction n with
  | zero => exact h
  | succ k ih => simpa only [iterate_succ_apply'] using rotateDart_bond_eq ih

theorem iterated_rotatedDart_head (d : Dart) (n : ℕ) :
    ((Dart.rotate^[n]) d).head = (rotateVertex^[n]) d.head := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', rotated_dart_head, ih]

theorem iterated_rotatedDart_tail (d : Dart) (n : ℕ) :
    ((Dart.rotate^[n]) d).tail = (rotateVertex^[n]) d.tail := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    change rotateVertex ((Dart.rotate^[k]) d).tail = _
    rw [ih]

theorem iterated_rotateVertex_mem_centered_square (v : Vertex) (r n : ℕ) :
    (rotateVertex^[n]) v ∈ square 0 r ↔ v ∈ square 0 r := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', rotateVertex_mem_centered_square, ih]

theorem rotate_follows (ω : Config) (l : List Dart) (h : TraceSegment.follows ω l) :
    TraceSegment.follows (rotateConfig ω) (l.map Dart.rotate) := by
  unfold TraceSegment.follows at h ⊢
  rw [List.isChain_map]
  exact h.imp (fun d e he ↦ ((rotate_successor ω) d).symm.trans (congrArg Dart.rotate he))

theorem iterated_rotate_follows (ω : Config) (l : List Dart) (h : TraceSegment.follows ω l) (n : ℕ) :
    TraceSegment.follows ((rotateConfig^[n]) ω) (l.map (Dart.rotate^[n])) := by
  induction n with
  | zero => simpa using h
  | succ k ih =>
    simpa only [List.map_map, iterate_succ_apply', iterate_succ'] using
      rotate_follows ((rotateConfig^[k]) ω) (l.map (Dart.rotate^[k])) ih

theorem EdgeWalk.iterated_rotate {u v : Vertex} {l : List Dart} (h : EdgeWalk u l v) (n : ℕ) :
    EdgeWalk ((rotateVertex^[n]) u) (l.map (Dart.rotate^[n])) ((rotateVertex^[n]) v) := by
  induction n with
  | zero => simpa using h
  | succ k ih => simpa only [List.map_map, iterate_succ_apply', iterate_succ'] using ih.rotate

/-- A point outside the middle square moves strictly below its lower edge
under one of the four quarter-turn orientations. -/
theorem exists_lower_orientation {v : Vertex} {r : ℕ} (h : v ∉ square 0 r) :
    ∃ n : Fin 4, ((rotateVertex^[n.val]) v).2 < -(r : ℤ) := by
  have he := (mem_square 0 v r).not.mp h
  simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at he
  have hsplit : v.1 < -(r : ℤ) ∨ (r : ℤ) < v.1 ∨ v.2 < -(r : ℤ) ∨ (r : ℤ) < v.2 := by omega
  rcases hsplit with hx | hx | hy | hy
  · exact ⟨1,hx⟩
  · refine ⟨3,?_⟩
    change -v.1 < -(r : ℤ)
    omega
  · exact ⟨0,hy⟩
  · refine ⟨2,?_⟩
    change -v.2 < -(r : ℤ)
    omega

/-- Actual geometry of a canonical collision once its outer extremum faces
a lower supporting line. The mark order is unchanged by the rotation. -/
structure LowerCollisionSupport (u v cap : ℕ) (ω : Config) (i j : Fin cap) where
  arc : CanonicalCollisionArc u v cap ω i j
  turn : Fin 4
  near : Vertex
  nearOuter : near ∈ outerCut v
  nearLow : near.2 < -((2^u : ℕ) : ℤ)
  farSmall : ((Dart.rotate^[turn.val]) arc.last).tail ∈ smallCut u
  walk : List Dart
  walkFollows : EdgeWalk near walk ((Dart.rotate^[turn.val]) arc.last).tail
  walkOnArc : ∀ d ∈ walk, d ∈ (arc.first :: arc.middle).map (Dart.rotate^[turn.val])
  arcInner : ∀ d ∈ (arc.first :: arc.middle ++ [arc.last]).map (Dart.rotate^[turn.val]),
    near.2 ≤ d.tail.2 ∧ near.2 ≤ d.head.2

/-- Select the supporting extremum of the actual marked collision arc.
The portion from that extremum to the second tag stays on its inner side. -/
theorem exists_lowerCollisionSupport {u v cap : ℕ} {ω : Config} {i j : Fin cap}
    (hu : 1 ≤ (2 ^ u / 8 : ℕ)) (huv : u ≤ v) (hne : i ≠ j)
    (hCollision : ω ∈ rankCollision u v cap i j) : Nonempty (LowerCollisionSupport u v cap ω i j) := by
  obtain ⟨A⟩ := exists_canonicalCollisionArc hu huv hne hCollision
  let l := A.first :: A.middle
  have hFull : EdgeWalk A.first.tail (l ++ [A.last]) A.last.head :=
    edgeWalk_of_followed A.follows (by simp [l]) (by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl)
  have hwalk := hFull.split_last.1
  obtain ⟨d,hd,hout⟩ := A.leaves
  have hsmallCut : smallCut u ⊆ middleCut u := square_mono _ (Nat.div_le_self _ _)
  have hd' : d ∈ l := by
    change d ∈ l ++ [A.last] at hd
    rcases List.mem_append.mp hd with h | h
    · exact h
    · have he := List.mem_singleton.mp h
      subst d
      exact (hout.elim (fun hn ↦ hn (hsmallCut A.lastSmall.1))
        (fun hn ↦ hn (hsmallCut A.lastSmall.2))).elim
  obtain ⟨p,hp,hpout⟩ : ∃ p ∈ walkVertices A.first.tail l, p ∉ middleCut u := by
    have hm := hwalk.dart_endpoints_mem_walkVertices hd'
    exact hout.elim (fun h ↦ ⟨d.tail,hm.1,h⟩) (fun h ↦ ⟨d.head,hm.2,h⟩)
  obtain ⟨n,hn⟩ := exists_lower_orientation hpout
  let V := rotateVertex^[n.val]
  let E := Dart.rotate^[n.val]
  have hwalk' := hwalk.iterated_rotate n.val
  have hp' : V p ∈ walkVertices (V A.first.tail) (l.map E) := by
    have hmap : walkVertices (V A.first.tail) (l.map E) = (walkVertices A.first.tail l).map V := by
      simp only [walkVertices, List.map_cons, List.map_map]
      congr 2
      funext d
      exact iterated_rotatedDart_head d n.val
    rw [hmap]
    exact List.mem_map_of_mem hp
  obtain ⟨near,hNear,after,hsub,ha,hmin,hinner⟩ := hwalk'.min_coordinate_suffix Prod.snd
  have hLow : near.2 < -((2^u : ℕ) : ℤ) := (hmin (V p) hp').trans_lt hn
  have hNearOut : near ∈ outerCut v := by
    rcases List.mem_cons.mp hNear with h | h
    · rw [h]
      exact (iterated_rotateVertex_mem_centered_square _ _ _).mpr (A.confined A.first (by simp)).1
    · obtain ⟨a,ha,he⟩ := List.mem_map.mp h
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      rw [← he, iterated_rotatedDart_head]
      exact (iterated_rotateVertex_mem_centered_square _ _ _).mpr
        (A.confined b (List.mem_append_left _ hb)).2
  have hfar : (E A.last).tail ∈ smallCut u := by
    rw [iterated_rotatedDart_tail]
    exact (iterated_rotateVertex_mem_centered_square _ _ _).mpr A.lastSmall.1
  refine ⟨⟨A,n,near,hNearOut,hLow,hfar,after,?_,?_,?_⟩⟩
  · rwa [iterated_rotatedDart_tail]
  · exact fun _ h ↦ hsub.subset h
  · intro d hd
    rw [show A.first :: A.middle ++ [A.last] = l ++ [A.last] by rfl, List.map_append, List.map_singleton] at hd
    rcases List.mem_append.mp hd with h | h
    · exact (hwalk'.dart_endpoints_mem_walkVertices h).imp (hmin _) (hmin _)
    · obtain rfl := List.mem_singleton.mp h
      rw [iterated_rotatedDart_tail, iterated_rotatedDart_head]
      refine ⟨hmin _ hwalk'.end_mem_walkVertices,?_⟩
      have hh : V A.last.head ∈ smallCut u :=
        (iterated_rotateVertex_mem_centered_square _ _ _).mpr A.lastSmall.2
      simp only [V, smallCut, mem_square, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at hh
      have hpow : ((2^u/8 : ℕ) : ℤ) ≤ ((2^u : ℕ) : ℤ) := by exact_mod_cast (Nat.div_le_self (2^u) 8)
      exact hLow.le.trans (by omega)

/-- The choices of supporting arc and orientation can be replayed from the
finite field on the canonical outer cut. -/
def LowerCollisionSupport.of_agree {u v cap : ℕ} {ω ω' : Config} {i j : Fin cap}
    (A : LowerCollisionSupport u v cap ω i j) (huv : u ≤ v)
    (h : ∀ x ∈ outerCut v, ω x = ω' x) : LowerCollisionSupport u v cap ω' i j := by
  have hp : (2^u : ℕ) ≤ 2^v := Nat.pow_le_pow_right (by norm_num) huv
  have hs : smallCut u ⊆ outerCut v := square_mono _ ((Nat.div_le_self _ _).trans (by omega))
  have htagI : rankTag u cap ω' i = some A.arc.tagI := by
    rw [← rankTag_congr i (fun x hx ↦ h x (hs hx)), A.arc.rankI]
  have htagJ : rankTag u cap ω' j = some A.arc.tagJ := by
    rw [← rankTag_congr j (fun x hx ↦ h x (hs hx)), A.arc.rankJ]
  have hf : TraceSegment.follows ω' (A.arc.first :: A.arc.middle ++ [A.arc.last]) := by
    let l := A.arc.first :: A.arc.middle ++ [A.arc.last]
    have hf₀ : TraceSegment.follows ω l := A.arc.follows
    unfold TraceSegment.follows at hf₀ ⊢
    rw [List.isChain_iff_getElem] at hf₀ ⊢
    intro k hk
    change k+1 < l.length at hk
    let d := l[k]'(by omega)
    have hm : d ∈ l := List.getElem_mem _
    have hw := h _ (A.arc.confined _ hm).2
    change successor ω' d = l[k+1]
    rw [← hf₀ k hk]
    change (⟨d.head, (ω' d.head).mate d.direction.opposite⟩ : Dart) =
      ⟨d.head, (ω d.head).mate d.direction.opposite⟩
    rw [hw]
  let arc : CanonicalCollisionArc u v cap ω' i j :=
    ⟨A.arc.tagI,A.arc.tagJ,htagI,htagJ,A.arc.first,A.arc.last,A.arc.tags,A.arc.middle,hf,
      A.arc.firstSmall,A.arc.lastSmall,A.arc.confined,A.arc.leaves⟩
  exact ⟨arc,A.turn,A.near,A.nearOuter,A.nearLow,A.farSmall,A.walk,A.walkFollows,A.walkOnArc,A.arcInner⟩

end Lorentz.Geometry
