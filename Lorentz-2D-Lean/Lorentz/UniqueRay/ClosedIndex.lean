module

public import Lorentz.UniqueRay.Enclosure

@[expose] public section

namespace Lorentz.UniqueRay

open Geometry
open scoped Classical

/-- Ray crossing contribution of a dart to the face with this lower-left
vertex. Horizontal darts contribute zero. -/
def eastRayTerm (f : Vertex) (d : Dart) : ZMod 2 :=
  if f.1 < d.tail.1 then rowCrossing f.2 d else 0

def eastRayIndex (walk : List Dart) (f : Vertex) : ZMod 2 :=
  (walk.map (eastRayTerm f)).sum

def eastDualTerm (f : Vertex) (d : Dart) : ZMod 2 :=
  if d.tail.1 = f.1 + 1 then rowCrossing f.2 d else 0

def northDualTerm (f : Vertex) (d : Dart) : ZMod 2 :=
  if d.tail.2 = f.2 + 1 then
    (if f.1 < d.tail.1 then 1 else 0) + (if f.1 < d.head.1 then 1 else 0)
  else 0

private def northBand (f : Vertex) (v : Vertex) : ZMod 2 :=
  if f.1 < v.1 ∧ v.2 = f.2 + 1 then 1 else 0

private theorem eastRayTerm_east (f : Vertex) (d : Dart) :
    eastRayTerm (f + Direction.east.step) d + eastRayTerm f d = eastDualTerm f d := by
  simp only [eastRayTerm, eastDualTerm, Direction.step, Prod.fst_add, Prod.snd_add, add_zero]
  by_cases h₁ : f.1 + 1 < d.tail.1
  · have h₂ : f.1 < d.tail.1 := by omega
    have h₃ : d.tail.1 ≠ f.1 + 1 := by omega
    rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_right h₃, zmodTwo_add_self]
  · by_cases h₂ : f.1 < d.tail.1
    · have h₃ : d.tail.1 = f.1 + 1 := by omega
      rw [ite_eq_right h₁, ite_eq_left h₂, ite_eq_left h₃, zero_add]
    · have h₃ : d.tail.1 ≠ f.1 + 1 := by omega
      rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, zero_add]

set_option maxHeartbeats 2500000 in
private theorem eastRayTerm_north (f : Vertex) (d : Dart) :
    eastRayTerm (f + Direction.north.step) d + eastRayTerm f d =
      northDualTerm f d + (northBand f d.tail + northBand f d.head) := by
  rcases f with ⟨a, b⟩
  rcases d with ⟨⟨x, y⟩, dir⟩
  cases dir
  · by_cases h : y = b + 1 <;> simp [eastRayTerm, northDualTerm, northBand, rowCrossing, rowSide,
      Dart.head, Direction.step, h, zmodTwo_add_self]
  · by_cases hx : a < x <;>
      simp only [eastRayTerm, northDualTerm, northBand, rowCrossing, rowSide, Dart.head, Direction.step,
        Prod.mk_add_mk, add_zero, hx, ite_true, ite_false, true_and, false_and, zmodTwo_add_self] <;> split_ifs <;> first | omega | decide
  · by_cases h : y = b + 1 <;> simp [eastRayTerm, northDualTerm, northBand, rowCrossing, rowSide,
      Dart.head, Direction.step, h, zmodTwo_add_self]
  · by_cases hx : a < x <;>
      simp only [eastRayTerm, northDualTerm, northBand, rowCrossing, rowSide, Dart.head, Direction.step,
        Prod.mk_add_mk, add_zero, hx, ite_true, ite_false, true_and, false_and, zmodTwo_add_self] <;> split_ifs <;> first | omega | decide

private theorem sum_map_pair (walk : List Dart) (a b : Dart → ZMod 2) :
    (walk.map a).sum + (walk.map b).sum = (walk.map fun d ↦ a d + b d).sum := by
  induction walk with
  | nil => simp
  | cons d rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    abel

private theorem edgeWalk_sum_band {u v : Vertex} {walk : List Dart}
    (h : EdgeWalk u walk v) (f : Vertex) :
    (walk.map fun d ↦ northBand f d.tail + northBand f d.head).sum =
      northBand f u + northBand f v := by
  induction h with
  | nil => simp [zmodTwo_add_self]
  | cons h ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← add_assoc, add_assoc (northBand f _), zmodTwo_add_self, add_zero]

theorem eastRayIndex_east (walk : List Dart) (f : Vertex) :
    eastRayIndex walk (f + Direction.east.step) + eastRayIndex walk f =
      (walk.map (eastDualTerm f)).sum := by
  rw [eastRayIndex, eastRayIndex, sum_map_pair]
  simp only [eastRayTerm_east]

theorem eastRayIndex_north {walk : List Dart} {v : Vertex} (h : EdgeWalk v walk v) (f : Vertex) :
    eastRayIndex walk (f + Direction.north.step) + eastRayIndex walk f =
      (walk.map (northDualTerm f)).sum := by
  rw [eastRayIndex, eastRayIndex, sum_map_pair]
  simp only [eastRayTerm_north]
  rw [← sum_map_pair, edgeWalk_sum_band h f, zmodTwo_add_self, add_zero]

private theorem eastDualTerm_eq_zero_of_away (f : Vertex) (d : Dart)
    (h₁ : f + Direction.east.step ≠ d.tail) (h₂ : f + Direction.east.step ≠ d.head) :
    eastDualTerm f d = 0 := by
  rcases f with ⟨u, v⟩
  rcases d with ⟨⟨x, y⟩, dir⟩
  cases dir <;> simp only [eastDualTerm, rowCrossing, rowSide, Dart.head, Direction.step,
    Prod.mk_add_mk, add_zero]
  all_goals split_ifs <;> first
    | omega
    | decide
    | (exfalso; apply h₁; apply Prod.ext <;> simp [Direction.step] <;> omega)
    | (exfalso; apply h₂; apply Prod.ext <;> simp [Direction.step, Dart.head] <;> omega)

private theorem northDualTerm_eq_zero_of_away (f : Vertex) (d : Dart)
    (h₁ : f + Direction.north.step ≠ d.tail) (h₂ : f + Direction.north.step ≠ d.head) :
    northDualTerm f d = 0 := by
  rcases f with ⟨u, v⟩
  rcases d with ⟨⟨x, y⟩, dir⟩
  cases dir <;> simp only [northDualTerm, Dart.head, Direction.step,
    Prod.mk_add_mk, add_zero]
  all_goals split_ifs <;> first
    | omega
    | decide
    | (exfalso; apply h₁; apply Prod.ext <;> simp [Direction.step] <;> omega)
    | (exfalso; apply h₂; apply Prod.ext <;> simp [Direction.step, Dart.head] <;> omega)

/-- Vertices incident to any traversed bond of a finite contour. -/
def walkVertices (walk : List Dart) : Finset Vertex :=
  (walk.map Dart.tail).toFinset ∪ (walk.map Dart.head).toFinset

private theorem eastRayIndex_east_eq_of_away (walk : List Dart) (f : Vertex)
    (hout : f + Direction.east.step ∉ walkVertices walk) :
    eastRayIndex walk (f + Direction.east.step) = eastRayIndex walk f := by
  have hzero : (walk.map (eastDualTerm f)).sum = 0 := by
    apply List.sum_eq_zero
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact eastDualTerm_eq_zero_of_away f d
      (fun h ↦ hout (Finset.mem_union_left _ (List.mem_toFinset.mpr (h.symm ▸ List.mem_map_of_mem hd))))
      (fun h ↦ hout (Finset.mem_union_right _ (List.mem_toFinset.mpr (h.symm ▸ List.mem_map_of_mem hd))))
  have hh := eastRayIndex_east walk f
  rw [hzero] at hh
  exact add_right_cancel (hh.trans (zmodTwo_add_self _).symm)

private theorem eastRayIndex_north_eq_of_away {walk : List Dart} {v : Vertex}
    (h : EdgeWalk v walk v) (f : Vertex)
    (hout : f + Direction.north.step ∉ walkVertices walk) :
    eastRayIndex walk (f + Direction.north.step) = eastRayIndex walk f := by
  have hzero : (walk.map (northDualTerm f)).sum = 0 := by
    apply List.sum_eq_zero
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact northDualTerm_eq_zero_of_away f d
      (fun h ↦ hout (Finset.mem_union_left _ (List.mem_toFinset.mpr (h.symm ▸ List.mem_map_of_mem hd))))
      (fun h ↦ hout (Finset.mem_union_right _ (List.mem_toFinset.mpr (h.symm ▸ List.mem_map_of_mem hd))))
  have hh := eastRayIndex_north h f
  rw [hzero] at hh
  exact add_right_cancel (hh.trans (zmodTwo_add_self _).symm)

/-- The face index of a closed walk is constant along a primal step
whose endpoints avoid every vertex of that walk. -/
theorem eastRayIndex_eq_of_dart_away {walk : List Dart} {v : Vertex} (h : EdgeWalk v walk v)
    (d : Dart) (hTail : d.tail ∉ walkVertices walk) (hHead : d.head ∉ walkVertices walk) :
    eastRayIndex walk d.tail = eastRayIndex walk d.head := by
  rcases d with ⟨x, dir⟩
  cases dir
  · exact (eastRayIndex_east_eq_of_away walk x hHead).symm
  · exact (eastRayIndex_north_eq_of_away h x hHead).symm
  · have hOpp : x + Direction.west.step + Direction.east.step = x := by
      ext <;> simp [Direction.step]
    have hOpen := eastRayIndex_east_eq_of_away walk
      (x + Direction.west.step) (by rwa [hOpp])
    simpa only [hOpp, Dart.head] using hOpen
  · have hOpp : x + Direction.south.step + Direction.north.step = x := by
      ext <;> simp [Direction.step]
    have hOpen := eastRayIndex_north_eq_of_away h
      (x + Direction.south.step) (by rwa [hOpp])
    simpa only [hOpp, Dart.head] using hOpen


/-- The ray index of a finite closed walk has finite support. To the
left of the whole walk the ray counts every row crossing, which sums
to zero because the walk closes. -/
theorem finite_support_eastRayIndex {walk : List Dart} {v : Vertex} (h : EdgeWalk v walk v) :
    (Function.support (eastRayIndex walk)).Finite := by
  let r := (walkVertices walk).sup fun x ↦ (Geometry.supRadius 0 x).toNat
  have hV : walkVertices walk ⊆ square 0 r := by
    intro x hx
    rw [← Geometry.supRadius_le_iff_mem_square]
    have hr : (Geometry.supRadius 0 x).toNat ≤ r :=
      Finset.le_sup (f := fun x ↦ (Geometry.supRadius 0 x).toNat) hx
    omega
  have ht (d : Dart) (hd : d ∈ walk) : d.tail ∈ square 0 r :=
    hV (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hd)))
  have hh (d : Dart) (hd : d ∈ walk) : d.head ∈ square 0 r :=
    hV (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hd)))
  refine (square 0 r).finite_toSet.subset ?_
  intro f hf
  apply Classical.byContradiction
  intro hf'
  change eastRayIndex walk f ≠ 0 at hf
  apply hf
  have hn : f ∉ square 0 r := hf'
  simp only [mem_square, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at hn
  have hbad : f.1 < -(r : ℤ) ∨ (r : ℤ) < f.1 ∨ f.2 < -(r : ℤ) ∨ (r : ℤ) < f.2 := by
    omega
  rcases hbad with hL | hR | hD | hU
  · have he : walk.map (eastRayTerm f) = walk.map (rowCrossing f.2) := by
      apply List.map_congr_left
      intro d hd
      have hh' := ht d hd
      simp only [mem_square, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at hh'
      exact ite_eq_left (by omega)
    rw [eastRayIndex, he, h.rowCrossing_sum, Geometry.zmodTwo_add_self]
  · apply List.sum_eq_zero
    intro a ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    have h' := ht d hd
    simp only [mem_square, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at h'
    exact ite_eq_right (by omega)
  · apply List.sum_eq_zero
    intro a ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    have ht' := ht d hd
    have hh' := hh d hd
    simp only [mem_square, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at ht' hh'
    have hl₁ : f.2 < d.tail.2 := by omega
    have hl₂ : f.2 < d.head.2 := by omega
    simp [eastRayTerm, rowCrossing, rowSide, hl₁, hl₂, Geometry.zmodTwo_add_self]
  · apply List.sum_eq_zero
    intro a ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    have ht' := ht d hd
    have hh' := hh d hd
    simp only [mem_square, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at ht' hh'
    have hl₁ : ¬ f.2 < d.tail.2 := by omega
    have hl₂ : ¬ f.2 < d.head.2 := by omega
    simp [eastRayTerm, rowCrossing, rowSide, hl₁, hl₂]

theorem LastRayHypotheses.ae_remote_closedWalk_index_zero {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) (e : Dart) :
    ∀ᵐ ω ∂iidLaw q hq, ¬ Periodic ω e →
      ∃ r : ℕ, ∀ (walk : List Dart) (v : Vertex), EdgeWalk v walk v →
        (↑(walkVertices walk) : Set Vertex) ⊆ futureVertices ω e 1 →
        Disjoint (walkVertices walk) (square 0 r) → eastRayIndex walk e.tail = 0 := by
  filter_upwards [h.ae_no_remote_contour_on_future e] with ω hω he
  obtain ⟨r, hR⟩ := hω he
  exact ⟨r, fun walk v hwalk hsub hdis ↦
    hR (walkVertices walk) (eastRayIndex walk) hsub hdis (finite_support_eastRayIndex hwalk)
      (eastRayIndex_eq_of_dart_away hwalk)⟩


private theorem eq_along_integer_interval {α : Type*} (f : ℤ → α) {a b : ℤ}
    (hab : a ≤ b) (h : ∀ i, a ≤ i → i < b → f (i + 1) = f i) : f b = f a := by
  let len := (b - a).toNat
  have hlen : (len : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  have hi (k : ℕ) (hk : k ≤ len) : f (a + (k : ℤ)) = f a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, h (a + (k : ℤ)) (by omega) (by omega)]
      exact ih (by omega)
  simpa [hlen] using hi len le_rfl

/-- All faces indexed in a square have the same closed-walk parity
when the closed walk has no vertex in the square. -/
theorem eastRayIndex_eq_on_square {walk : List Dart} {v : Vertex} (h : EdgeWalk v walk v)
    {r : ℕ} (hDis : Disjoint (walkVertices walk) (square 0 r))
    {a b : Vertex} (ha : a ∈ square 0 r) (hb : b ∈ square 0 r) :
    eastRayIndex walk a = eastRayIndex walk b := by
  have bounds (x : Vertex) (hx : x ∈ square 0 r) :
      -(r : ℤ) ≤ x.1 ∧ x.1 ≤ r ∧ -(r : ℤ) ≤ x.2 ∧ x.2 ≤ r := by
    simpa [mem_square] using hx
  obtain ⟨ax₀, ax₁, ay₀, ay₁⟩ := bounds a ha
  obtain ⟨bx₀, bx₁, by₀, by₁⟩ := bounds b hb
  have hHorizontal (u v y : ℤ) (hu : -(r : ℤ) ≤ u) (hv : v ≤ r) (huv : u ≤ v)
      (hy₀ : -(r : ℤ) ≤ y) (hy₁ : y ≤ r) :
      eastRayIndex walk (v, y) = eastRayIndex walk (u, y) := by
    apply eq_along_integer_interval (fun x ↦ eastRayIndex walk (x, y)) huv
    intro x hx hx'
    have hAway : (x, y) + Direction.east.step ∉ walkVertices walk := by
      intro h'
      refine Finset.disjoint_left.mp hDis h' ?_
      simp only [mem_square, Direction.step, Prod.mk_add_mk, Prod.fst_zero, Prod.snd_zero,
        zero_sub, zero_add, add_zero]
      omega
    simpa [Direction.step] using eastRayIndex_east_eq_of_away walk (x, y) hAway
  have hVertical (u v x : ℤ) (hu : -(r : ℤ) ≤ u) (hv : v ≤ r) (huv : u ≤ v)
      (hx₀ : -(r : ℤ) ≤ x) (hx₁ : x ≤ r) :
      eastRayIndex walk (x, v) = eastRayIndex walk (x, u) := by
    apply eq_along_integer_interval (fun y ↦ eastRayIndex walk (x, y)) huv
    intro y hy hy'
    have hAway : (x, y) + Direction.north.step ∉ walkVertices walk := by
      intro h'
      refine Finset.disjoint_left.mp hDis h' ?_
      simp only [mem_square, Direction.step, Prod.mk_add_mk, Prod.fst_zero, Prod.snd_zero,
        zero_sub, zero_add, add_zero]
      omega
    simpa [Direction.step] using eastRayIndex_north_eq_of_away h (x, y) hAway
  have h₁ : eastRayIndex walk a = eastRayIndex walk (b.1, a.2) := by
    rcases le_total a.1 b.1 with hx | hx
    · exact (hHorizontal a.1 b.1 a.2 ax₀ bx₁ hx ay₀ ay₁).symm
    · exact hHorizontal b.1 a.1 a.2 bx₀ ax₁ hx ay₀ ay₁
  have h₂ : eastRayIndex walk (b.1, a.2) = eastRayIndex walk b := by
    rcases le_total a.2 b.2 with hy | hy
    · exact (hVertical a.2 b.2 b.1 ay₀ by₁ hy bx₀ bx₁).symm
    · exact hVertical b.2 a.2 b.1 by₀ ay₁ hy bx₀ bx₁
  exact h₁.trans h₂

/-- No sufficiently remote closed subwalk on the opposite half can have
odd winding at any prescribed face. -/
theorem LastRayHypotheses.ae_remote_closedWalk_index_zero_at {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) (e : Dart) (f : Vertex) :
    ∀ᵐ ω ∂iidLaw q hq, ¬ Periodic ω e →
      ∃ r : ℕ, ∀ (walk : List Dart) (v : Vertex), EdgeWalk v walk v →
        (↑(walkVertices walk) : Set Vertex) ⊆ futureVertices ω e 1 →
        Disjoint (walkVertices walk) (square 0 r) → eastRayIndex walk f = 0 := by
  filter_upwards [h.ae_remote_closedWalk_index_zero e] with ω hω he
  obtain ⟨r, hR⟩ := hω he
  let R := max r (max (Geometry.supRadius 0 e.tail).toNat (Geometry.supRadius 0 f).toNat)
  have h₀ : square 0 r ⊆ square 0 R := by
    intro x hx
    rw [← Geometry.supRadius_le_iff_mem_square] at hx ⊢
    have hle : r ≤ R := le_max_left _ _
    omega
  have h₁ : e.tail ∈ square 0 R := by
    rw [← Geometry.supRadius_le_iff_mem_square]
    have hle : (Geometry.supRadius 0 e.tail).toNat ≤ R :=
      (le_max_left _ _).trans (le_max_right _ _)
    omega
  have h₂ : f ∈ square 0 R := by
    rw [← Geometry.supRadius_le_iff_mem_square]
    have hle : (Geometry.supRadius 0 f).toNat ≤ R :=
      (le_max_right _ _).trans (le_max_right _ _)
    omega
  exact ⟨R, fun walk v hwalk hFuture hDis ↦
    (eastRayIndex_eq_on_square hwalk hDis h₂ h₁).trans
      (hR walk v hwalk hFuture (hDis.mono_right h₀))⟩


def orbitWalk (ω : Config) (e : Dart) (start : ℤ) (n : ℕ) : List Dart :=
  (List.range n).map fun j : ℕ ↦ orbit ω e (start + (j : ℤ))

theorem orbitWalk_isEdgeWalk (ω : Config) (e : Dart) (start : ℤ) (n : ℕ) :
    EdgeWalk (orbit ω e start).tail (orbitWalk ω e start n) (orbit ω e (start + n)).tail := by
  induction n generalizing start with
  | zero => simpa [orbitWalk] using EdgeWalk.nil (orbit ω e start).tail
  | succ n ih =>
    have hnext := ih (start + 1)
    have hhead : (orbit ω e (start + 1)).tail = (orbit ω e start).head := by
      rw [orbit_add_one, successor_tail]
    rw [hhead, show start + 1 + (n : ℤ) = start + ((n + 1 : ℕ) : ℤ) by omega] at hnext
    have hList : orbitWalk ω e start (n + 1) =
        orbit ω e start :: orbitWalk ω e (start + 1) n := by
      simp only [orbitWalk, List.range_succ_eq_map, List.map_cons, Nat.cast_zero, add_zero,
        List.map_map, Function.comp_def, Nat.cast_succ]
      congr 2
      funext j
      congr 1
      omega
    rw [hList]
    exact EdgeWalk.cons hnext

theorem mem_orbitWalk_vertices_iff {ω : Config} {e : Dart} {start : ℤ} {n : ℕ}
    (hn : 0 < n) {x : Vertex} :
    x ∈ walkVertices (orbitWalk ω e start n) ↔
      ∃ j : ℤ, start ≤ j ∧ j ≤ start + (n : ℤ) ∧ (orbit ω e j).tail = x := by
  constructor
  · intro h
    rw [walkVertices, Finset.mem_union, List.mem_toFinset, List.mem_toFinset,
      List.mem_map, List.mem_map] at h
    rcases h with ⟨d, hd, ht⟩ | ⟨d, hd, ht⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
      have hj' := List.mem_range.mp hj
      exact ⟨start + (j : ℤ), by omega, by omega, ht⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
      have hj' := List.mem_range.mp hj
      exact ⟨start + (j : ℤ) + 1, by omega, by omega, by rw [orbit_add_one, successor_tail, ht]⟩
  · rintro ⟨j, hj₁, hj₂, rfl⟩
    by_cases hj : j < start + (n : ℤ)
    · let t := (j - start).toNat
      have ht : (t : ℤ) = j - start := Int.toNat_of_nonneg (by omega)
      have hm : orbit ω e j ∈ orbitWalk ω e start n :=
        List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), by rw [show start + (t : ℤ) = j by omega]⟩
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hm))
    · let t := n - 1
      have ht : (t : ℤ) = (n : ℤ) - 1 := by dsimp [t]; omega
      have hm : orbit ω e (start + (t : ℤ)) ∈ orbitWalk ω e start n :=
        List.mem_map_of_mem (List.mem_range.mpr (by omega : t < n))
      have hh : (orbit ω e j).tail = (orbit ω e (start + (t : ℤ))).head := by
        rw [← successor_tail ω, ← orbit_add_one, show start + (t : ℤ) + 1 = j by omega]
      rw [hh]
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hm))

/-- A remote actual closed trajectory interval has zero index at any
fixed face. The cut forces such an interval onto one original half. -/
theorem LastRayHypotheses.ae_remote_orbitWalk_index_zero {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) (e : Dart) (f : Vertex) :
    ∀ᵐ ω ∂iidLaw q hq, ¬ Periodic ω e →
      ∃ r : ℕ, ∀ (i : ℤ) (n : ℕ), (orbit ω e i).tail = (orbit ω e (i + n)).tail →
        Disjoint (walkVertices (orbitWalk ω e i n)) (square 0 r) →
        eastRayIndex (orbitWalk ω e i n) f = 0 := by
  filter_upwards [h.ae_remote_closedWalk_index_zero_at e f,
    h.ae_remote_closedWalk_index_zero_at e.reverse f] with ω hf hb he
  obtain ⟨r₁, h₁⟩ := hf he
  obtain ⟨r₂, h₂⟩ := hb (fun hp ↦ he ((periodic_reverse ω e).mp hp))
  let r := max (max r₁ r₂) (Geometry.supRadius 0 e.tail).toNat
  have htail : e.tail ∈ square 0 r := by
    rw [← Geometry.supRadius_le_iff_mem_square]
    have hle : (Geometry.supRadius 0 e.tail).toNat ≤ r := le_max_right _ _
    omega
  have hsub (s : ℕ) (hs : s ≤ r) : square 0 s ⊆ square 0 r := by
    intro x hx
    rw [← Geometry.supRadius_le_iff_mem_square] at hx ⊢
    omega
  refine ⟨r, fun i n hclose hDis ↦ ?_⟩
  by_cases hn : n = 0
  · simp [hn, orbitWalk, eastRayIndex]
  let walk := orbitWalk ω e i n
  have hWalk : EdgeWalk (orbit ω e i).tail walk (orbit ω e i).tail :=
    hclose.symm ▸ orbitWalk_isEdgeWalk ω e i n
  by_cases hi : 1 ≤ i
  · refine h₁ walk _ hWalk ?_ (hDis.mono_right (hsub _ ((le_max_left _ _).trans (le_max_left _ _))))
    intro x hx
    obtain ⟨j, hj, _, hEq⟩ := (mem_orbitWalk_vertices_iff (Nat.pos_of_ne_zero hn)).mp hx
    exact ⟨j, hi.trans hj, hEq⟩
  · have hEnd : i + (n : ℤ) ≤ 0 := by
      by_contra! hq'
      have hm : (orbit ω e 0).tail ∈ walkVertices walk :=
        (mem_orbitWalk_vertices_iff (Nat.pos_of_ne_zero hn)).mpr ⟨0, by omega, by omega, rfl⟩
      exact Finset.disjoint_left.mp hDis (by simpa [orbit] using hm) htail
    refine h₂ walk _ hWalk ?_ (hDis.mono_right (hsub _ ((le_max_right _ _).trans (le_max_left _ _))))
    intro x hx
    obtain ⟨j, _, hj, hEq⟩ := (mem_orbitWalk_vertices_iff (Nat.pos_of_ne_zero hn)).mp hx
    refine ⟨1 - j, by omega, ?_⟩
    rw [orbit_of_reverse]
    change (orbit ω e (-(1 - j))).head = x
    rw [← successor_tail ω, ← orbit_add_one, show -(1 - j) + 1 = j by omega]
    exact hEq

end Lorentz.UniqueRay
