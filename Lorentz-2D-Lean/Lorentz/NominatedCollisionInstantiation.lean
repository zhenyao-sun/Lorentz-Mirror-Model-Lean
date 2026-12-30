module

public import Lorentz.NominatedFirstLossGeometry
public import Lorentz.NominatedCollisionScale

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Geometry Exposure Surgery Function
open scoped Classical

private theorem nominated_mem_square_of_separation {x y : Vertex} {r : ℕ}
    (h : latticeSeparation x y ≤ r) : y ∈ square x r := by
  obtain ⟨hx,hy⟩ := max_le_iff.mp h
  exact (mem_square _ _ _).mpr ⟨by omega, by omega, by omega, by omega⟩

private theorem walkVertices_eq_tails {u v : Vertex} {l : List Dart} (W : EdgeWalk u l v) :
    walkVertices u l = l.map Dart.tail ++ [v] := by
  induction W with
  | nil => rfl
  | @cons d l v W ih =>
    change d.tail :: walkVertices d.head l = d.tail :: (l.map Dart.tail ++ [v])
    rw [ih]

private theorem NominatedArcSegment.follows {inside : Finset Vertex} {ω : Config}
    {a : CutStub inside} {x y : Vertex} (S : NominatedArcSegment ω a x y) :
    TraceSegment.follows ω (S.first :: S.middle ++ [S.second]) := by
  let l := S.first :: S.middle ++ [S.second]
  have h : TraceSegment.follows ω (S.lead ++ l ++ S.rest) := by
    rw [← (show a.trace ω = S.lead ++ l ++ S.rest by
      simpa [l, List.cons_append, List.append_assoc] using S.split)]
    exact a.trace_follows ω
  have h₁ : TraceSegment.follows ω (S.lead ++ l) := (List.isChain_append.mp h).1
  exact (List.isChain_append.mp h₁).2.1

private theorem NominatedArcSegment.mem_vertices_iff_mem_walkVertices
    {inside : Finset Vertex} {ω : Config} {a : CutStub inside} {x y z : Vertex}
    (S : NominatedArcSegment ω a x y) :
    z ∈ S.vertices ↔ z ∈ walkVertices S.first.tail (S.first :: S.middle) := by
  have W : EdgeWalk S.first.tail ((S.first :: S.middle) ++ [S.second]) S.second.head :=
    edgeWalk_of_followed S.follows (by simp) (by rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl)
  rw [walkVertices_eq_tails W.split_last.1]
  unfold NominatedArcSegment.vertices
  change z ∈ (((S.first :: S.middle) ++ [S.second]).toFinset.image Dart.tail) ↔ _
  have hm : ((S.first :: S.middle) ++ [S.second]).map Dart.tail =
      (S.first :: S.middle).map Dart.tail ++ [S.second.tail] := by simp
  rw [← hm]
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]

/-- A marked segment of scale (k) supplies a lower support after a
quarter-turn, with depth sufficient for all three exact meshes. -/
theorem nominated_collision_normalized_geometry
    {inside : Finset Vertex} {ω : Config} {A : CutStub inside} {x y : Vertex}
    (S : NominatedArcSegment ω A x y) (a : Vertex) (b k : ℕ)
    (hGap : b + 24 ≤ k) (hk : 30 ≤ k) (hx : x ∈ square a (2 ^ b))
    (hlo : 2 ^ k ≤ S.diameter) (hhi : S.diameter < 2 ^ (k + 1)) :
    ∃ (n : Fin 4) (near : Vertex) (first last : Dart) (middle walk : List Dart),
      let Ω := nominatedFrameField a n.val ω
      let X := nominatedFrameSite a n.val x
      let Y := nominatedFrameSite a n.val y
      first = nominatedFrameDart a n.val S.first ∧ last = nominatedFrameDart a n.val S.second ∧
      (first.tail = X ∧ last.tail = Y ∨ first.tail = Y ∧ last.tail = X) ∧
      TraceSegment.follows Ω (first :: middle ++ [last]) ∧
      near ∈ square 0 (2 ^ (k + 2)) ∧
      (∀ d ∈ first :: middle ++ [last],
        (d.tail ∈ square 0 (2 ^ (k + 2)) ∧ near.2 ≤ d.tail.2) ∧
        (d.head ∈ square 0 (2 ^ (k + 2)) ∧ near.2 ≤ d.head.2)) ∧
      EdgeWalk near walk last.tail ∧ (∀ d ∈ walk, d ∈ first :: middle) ∧
      near.2 + 8 * (16 * (2 : ℤ) ^ (k - 24)) ≤ last.tail.2 := by
  let l := S.first :: S.middle ++ [S.second]
  have W : EdgeWalk S.first.tail l S.second.head := edgeWalk_of_followed S.follows
    (by simp [l]) (by
      change (((S.first :: S.middle) ++ [S.second]).getLast?) = some S.second
      rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl)
  have hfirst : S.first.tail ∈ S.vertices := by simp [NominatedArcSegment.vertices]
  have hlast : S.second.tail ∈ S.vertices := by simp [NominatedArcSegment.vertices]
  have hxS : x ∈ S.vertices := by
    rcases S.endpoints with h | h
    · simpa [h.1] using hfirst
    · simpa [h.2] using hlast
  let r := 2 ^ (k - 1) - 1
  have hFar : ∃ p ∈ walkVertices S.first.tail (S.first :: S.middle), p ∉ square S.second.tail r := by
    by_contra! h
    have hwide : S.diameter ≤ r + r := by
      apply Finset.sup_le
      intro p hp
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
      exact separation_le_of_mem_square (h _ (S.mem_vertices_iff_mem_walkVertices.mp h₁))
        (h _ (S.mem_vertices_iff_mem_walkVertices.mp h₂))
    have hh : 2 ^ k = 2 ^ (k - 1) * 2 := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hh] at hlo
    have hp : (0 : ℕ) < 2 ^ (k - 1) := by positivity
    dsimp [r] at hwide
    omega
  have hrad : 1 ≤ r := by
    have h : (2 : ℕ)^1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [r]
    omega
  let T := Dart.translate (-a)
  have ht (d : Dart) : (T d).tail = d.tail - a := rfl
  have hh (d : Dart) : (T d).head = d.head - a := by
    simp [T, Dart.head, Dart.translate, sub_eq_add_neg, add_right_comm]
  have hTranslated : TraceSegment.follows (translateConfig a ω)
      (T S.first :: S.middle.map T ++ [T S.second]) := by
    have he : l.map T = T S.first :: S.middle.map T ++ [T S.second] := by simp [l]
    rw [← he, TraceSegment.follows, List.isChain_map]
    have sem := nominatedFrame_successor a 0 ω
    rw [nominatedFrameField_eq] at sem
    exact S.follows.imp fun d e hd ↦
      ((sem d).symm.trans (congrArg T hd))
  have hFar' : ∃ p ∈ walkVertices (T S.first).tail (T S.first :: S.middle.map T),
      p ∉ square (T S.second).tail r := by
    obtain ⟨p,hp,hout⟩ := hFar
    refine ⟨p-a, ?_, fun h ↦ hout ((nominatedFrame_mem_square_iff a S.second.tail p 0 r).mp h)⟩
    have hMap : walkVertices (T S.first).tail (T S.first :: S.middle.map T) =
        (walkVertices S.first.tail (S.first :: S.middle)).map (· - a) := by
      simp [walkVertices, ht, hh, List.map_map, comp_def]
    rw [hMap]
    exact List.mem_map_of_mem hp
  obtain ⟨n,near,walk,hNear,hWalk,hOn,hDepth,hMin⟩ := markedInterval_exists_rotated_extreme
    (T S.first) (T S.second) (S.middle.map T) hTranslated r hrad hFar'
  let E := nominatedFrameDart a n.val
  have he : l.map E = E S.first :: S.middle.map E ++ [E S.second] := by simp [l]
  have hMap : (T S.first :: S.middle.map T ++ [T S.second]).map (Dart.rotate^[n.val]) = l.map E := by
    simp [l, E, T, nominatedFrameDart, List.map_map, comp_def]
  have hBound (z : Vertex) (hz : z ∈ S.vertices) : z ∈ square x (2 ^ (k + 1) - 1) := by
    apply nominated_mem_square_of_separation
    exact Nat.le_sub_one_of_lt ((Finset.le_sup (f := fun p : Vertex × Vertex ↦
      latticeSeparation p.1 p.2) (b := (x,z)) (Finset.mem_product.mpr ⟨hxS,hz⟩)).trans_lt hhi)
  have hHead (d : Dart) : d.head ∈ square d.tail 1 := by
    rcases d with ⟨⟨α,β⟩,e⟩
    cases e <;> simp [Dart.head, Direction.step] <;> omega
  have hWide : square x (2 ^ (k + 1)) ⊆ square a (2 ^ (k + 2)) :=
    (square_subset_add_radii hx).trans (square_mono _ (by
      have h : (2 : ℕ)^b ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [show k+2 = (k+1)+1 by omega, pow_succ]
      omega))
  have hRaw (d : Dart) (hd : d ∈ l) :
      (E d).tail ∈ square 0 (2 ^ (k + 2)) ∧ (E d).head ∈ square 0 (2 ^ (k + 2)) := by
    rw [show (E d).tail = nominatedFrameSite a n.val d.tail from nominatedFrameDart_tail _ _ _,
      show (E d).head = nominatedFrameSite a n.val d.head from nominatedFrameDart_head _ _ _,
      nominatedFrame_square_zero_iff, nominatedFrame_square_zero_iff]
    have hTail := hBound d.tail (Finset.mem_image.mpr ⟨d, List.mem_toFinset.mpr hd, rfl⟩)
    refine ⟨hWide (square_mono _ (by omega) hTail), hWide ?_⟩
    exact square_mono _ (by
      have hp : (0 : ℕ) < 2 ^ (k + 1) := by positivity
      omega) (square_subset_add_radii hTail (hHead d))
  have hDepth' : near.2 + 8 * (16 * (2 : ℤ) ^ (k - 24)) ≤ (E S.second).tail.2 := by
    have hh : 8 * (16 * (2 : ℤ) ^ (k - 24)) ≤ ((r : ℕ) : ℤ) + 1 := by
      have h : (2 : ℕ)^((k-24)+7) ≤ 2^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_add] at h
      have hp : (0 : ℕ) < 2 ^ (k - 1) := by positivity
      dsimp [r]
      rw [Nat.cast_sub (by omega)]
      push_cast
      norm_num at h ⊢
      have h' : (8 * (16 * (2 : ℕ) ^ (k - 24))) ≤ 2 ^ (k - 1) := by omega
      exact_mod_cast h'
    change near.2 + 8 * (16 * (2 : ℤ) ^ (k - 24)) ≤ ((Dart.rotate^[n.val]) (T S.second)).tail.2
    omega
  have hNear' : near ∈ square 0 (2 ^ (k + 2)) := by
    have hm : (T S.first :: S.middle.map T).map (Dart.rotate^[n.val]) =
        (S.first :: S.middle).map E := by
      simp only [List.map_cons, List.map_map]
      rfl
    rw [hm] at hNear
    change near ∈ walkVertices (E S.first).tail ((S.first :: S.middle).map E) at hNear
    simp only [walkVertices, List.mem_cons] at hNear
    rcases hNear with h | h
    · exact h ▸ (hRaw S.first (by simp [l])).1
    · obtain ⟨d,hd,h⟩ := List.mem_map.mp h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
      exact h ▸ (hRaw e (List.mem_append_left _ he)).2
  refine ⟨n,near,E S.first,E S.second,S.middle.map E,walk,rfl,rfl,?_,?_,hNear',?_,?_,?_,hDepth'⟩
  · simp only [E, nominatedFrameDart_tail]
    rcases S.endpoints with h | h
    · exact Or.inl ⟨congrArg _ h.1, congrArg _ h.2⟩
    · exact Or.inr ⟨congrArg _ h.1, congrArg _ h.2⟩
  · rw [nominatedFrameField_eq, ← he, ← hMap]
    exact iterated_rotate_follows _ _ hTranslated _
  · intro d hd
    rw [← he] at hd
    have hm := hMin d (hMap.symm ▸ hd)
    obtain ⟨e,he',rfl⟩ := List.mem_map.mp hd
    exact ⟨⟨(hRaw e he').1,hm.1⟩,⟨(hRaw e he').2,hm.2⟩⟩
  · exact hWalk
  · simpa [E, T, nominatedFrameDart, List.map_map, comp_def] using hOn

end Lorentz.ArmCollisionSums
