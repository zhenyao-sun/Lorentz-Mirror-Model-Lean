module

public import Lorentz.SupportLine

@[expose] public section

namespace Lorentz.Geometry

/-- A face is indexed by its lower-left vertex. -/
noncomputable def dualFaceCenter (f : Vertex) : Point := ((f.1 : ℝ) + 1/2, (f.2 : ℝ) + 1/2)

/-- The primal dart crossing a dual unit step, oriented by a fixed convention. -/
def dualCrossing (f : Vertex) : Direction → Dart
  | .east => ⟨(f.1 + 1, f.2), .north⟩
  | .west => ⟨f, .north⟩
  | .north => ⟨(f.1, f.2 + 1), .east⟩
  | .south => ⟨f, .east⟩

/-- The bit seen by the horizontal dual ray running east from a face. -/
def eastFaceBit (f : Vertex) (e : Dart) : ZMod 2 :=
  if f.1 < e.tail.1 then rowCrossing f.2 e else 0

def bondBit (target e : Dart) : ZMod 2 :=
  if e.bond = target.bond then 1 else 0

def trailFaceIndex (l : List Dart) (f : Vertex) : ZMod 2 :=
  (l.map (eastFaceBit f)).sum

/-- A closed physical trail can revisit vertices, including at crossings. -/
structure ClosedBondTrail where
  base : Vertex
  darts : List Dart
  closed : EdgeWalk base darts base
  bondSimple : (darts.map Dart.bond).Nodup

def ClosedBondTrail.bonds (C : ClosedBondTrail) : Finset (Finset Dart) :=
  TraceSegment.support C.darts

def ClosedBondTrail.vertices (C : ClosedBondTrail) : Finset Vertex :=
  (C.darts.map Dart.tail ++ C.darts.map Dart.head).toFinset

def ClosedBondTrail.index (C : ClosedBondTrail) : Vertex → ZMod 2 :=
  trailFaceIndex C.darts

private theorem eastFaceBit_reverse (f : Vertex) (e : Dart) :
    eastFaceBit f e.reverse = eastFaceBit f e := by
  rw [eastFaceBit, rowCrossing_reverse]
  rcases e with ⟨⟨x,y⟩, dir⟩
  cases dir <;>
    simp [eastFaceBit, Dart.reverse, Dart.head, Direction.step, rowCrossing, rowSide,
      zmodTwo_add_self]

private theorem bondBit_reverse (target e : Dart) :
    bondBit target e.reverse = bondBit target e := by simp [bondBit]

private def vertexCap (f : Vertex) (v : Vertex) : ZMod 2 :=
  if f.1 < v.1 ∧ v.2 = f.2 + 1 then 1 else 0

private theorem eastFaceBit_step_east (f : Vertex) (e : Dart) :
    eastFaceBit (f + Direction.east.step) e + eastFaceBit f e =
      bondBit (dualCrossing f .east) e := by
  rcases f with ⟨a,b⟩
  rcases e with ⟨⟨x,y⟩, dir⟩
  cases dir with
  | east | west =>
    simp [eastFaceBit, Direction.step, Dart.head, rowCrossing, rowSide, zmodTwo_add_self,
      bondBit, dualCrossing, Dart.bond_eq_iff, Dart.reverse, Direction.opposite]
  | north =>
    simp only [eastFaceBit, Direction.step, Prod.fst_add, Prod.snd_add, add_zero,
      rowCrossing, Dart.head, Prod.mk.injEq, rowSide, bondBit, dualCrossing,
      Dart.bond_eq_iff, Dart.reverse, Direction.opposite, Dart.mk.injEq,
      reduceCtorEq, and_false, or_false]
    by_cases hx : a + 1 < x <;> by_cases ha : a < x <;>
      by_cases hy : b < y <;> by_cases hz : b < y + 1 <;>
      by_cases he : x = a + 1 ∧ y = b <;>
      simp [hx, ha, hy, hz, he, zmodTwo_add_self] <;> omega
  | south =>
    rw [← eastFaceBit_reverse _ (⟨(x,y), .south⟩ : Dart),
      ← eastFaceBit_reverse _ (⟨(x,y), .south⟩ : Dart),
      ← bondBit_reverse _ (⟨(x,y), .south⟩ : Dart)]
    simp only [Dart.reverse, Dart.head, Direction.step, Direction.opposite, Prod.mk_add_mk, add_zero]
    simp only [eastFaceBit, Direction.step, Prod.snd_add,
      rowCrossing, Dart.head, Prod.mk.injEq, rowSide, bondBit, dualCrossing,
      Dart.bond_eq_iff, Dart.reverse, Direction.opposite, Dart.mk.injEq,
      reduceCtorEq, and_false, or_false]
    by_cases hx : a + 1 < x <;> by_cases ha : a < x <;>
      by_cases hy : b < y + -1 <;> by_cases hz : b < y <;>
      by_cases he : x = a + 1 ∧ y + -1 = b <;>
      simp [hx, ha, hy, hz, he, zmodTwo_add_self] <;> omega

private theorem eastFaceBit_step_north (f : Vertex) (e : Dart) :
    eastFaceBit (f + Direction.north.step) e + eastFaceBit f e =
      bondBit (dualCrossing f .north) e + (vertexCap f e.tail + vertexCap f e.head) := by
  rcases f with ⟨a,b⟩
  rcases e with ⟨⟨x,y⟩, dir⟩
  cases dir with
  | east =>
    simp only [eastFaceBit, Direction.step, Prod.fst_add, Prod.snd_add, add_zero,
      rowCrossing, Dart.head, Prod.mk.injEq, rowSide, bondBit, dualCrossing, vertexCap,
      Dart.bond_eq_iff, Dart.reverse, Direction.opposite, Dart.mk.injEq,
      reduceCtorEq, and_false, or_false, zmodTwo_add_self, ite_self]
    by_cases hx : a < x <;> by_cases hx' : a < x + 1 <;>
      by_cases hy : y = b + 1 <;> by_cases he : x = a ∧ y = b + 1 <;>
      simp [hx, hx', hy, he, zmodTwo_add_self] <;> first | exact zmodTwo_add_self _ | tauto | omega
  | west =>
    simp only [eastFaceBit, Direction.step, Prod.fst_add, Prod.snd_add, add_zero,
      rowCrossing, Dart.head, Prod.mk.injEq, rowSide, bondBit, dualCrossing, vertexCap,
      Dart.bond_eq_iff, Dart.reverse, Direction.opposite, Dart.mk.injEq,
      reduceCtorEq, and_false, false_or, zmodTwo_add_self, ite_self]
    by_cases hx : a < x <;> by_cases hx' : a < x + -1 <;>
      by_cases hy : y = b + 1 <;> by_cases he : x = a + 1 ∧ y = b + 1 <;>
      simp [hx, hx', hy, he, zmodTwo_add_self] <;> first | exact zmodTwo_add_self _ | tauto | omega
  | north =>
    simp only [eastFaceBit, Direction.step, Prod.fst_add, Prod.snd_add, add_zero,
      rowCrossing, Dart.head, Prod.mk.injEq, rowSide, bondBit, dualCrossing, vertexCap,
      Dart.bond_eq_iff, Dart.reverse, Direction.opposite, Dart.mk.injEq,
      reduceCtorEq, and_false, false_or, ite_false, zero_add]
    by_cases hx : a < x <;> by_cases ha : b < y <;> by_cases hb : b < y+1 <;>
      by_cases hc : b+1 < y <;> by_cases hd : b+1 < y+1 <;>
      by_cases he : y = b+1 <;> by_cases hg : y+1 = b+1 <;>
      simp [hx, ha, hb, hc, hd, he, hg, zmodTwo_add_self] <;> omega
  | south =>
    simp only [eastFaceBit, Direction.step, Prod.fst_add, Prod.snd_add, add_zero,
      rowCrossing, Dart.head, Prod.mk.injEq, rowSide, bondBit, dualCrossing, vertexCap,
      Dart.bond_eq_iff, Dart.reverse, Direction.opposite, Dart.mk.injEq,
      reduceCtorEq, and_false, false_or, ite_false, zero_add]
    by_cases hx : a < x <;> by_cases ha : b < y <;> by_cases hb : b < y + -1 <;>
      by_cases hc : b+1 < y <;> by_cases hd : b+1 < y + -1 <;>
      by_cases he : y = b+1 <;> by_cases hg : y + -1 = b+1 <;>
      simp [hx, ha, hb, hc, hd, he, hg, zmodTwo_add_self] <;> omega

private theorem EdgeWalk.vertexPair_sum {u v : Vertex} {l : List Dart}
    (walk : EdgeWalk u l v) (a : Vertex → ZMod 2) :
    (l.map (fun e => a e.tail + a e.head)).sum = a u + a v := by
  induction walk with
  | nil => simp [zmodTwo_add_self]
  | @cons e _ _ _ ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [add_assoc, ← add_assoc (a e.head), zmodTwo_add_self, zero_add]

private theorem list_sum_pair {α : Type*} (l : List α) (f g : α → ZMod 2) :
    (l.map f).sum + (l.map g).sum = (l.map fun a => f a + g a).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    abel

private theorem bondBit_sum {l : List Dart} (h : (l.map Dart.bond).Nodup) (e : Dart) :
    (l.map (bondBit e)).sum = (if e.bond ∈ TraceSegment.support l then 1 else 0) := by
  induction l with
  | nil => simp [TraceSegment.support]
  | cons d l ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [List.map_cons, List.sum_cons, ih h.2, bondBit, TraceSegment.support,
      List.toFinset_cons, Finset.mem_insert]
    by_cases he : d.bond = e.bond
    · simp [← he, show d.bond ∉ (l.map Dart.bond).toFinset from by simpa using h.1]
    · simp [he, Ne.symm he]

private theorem ClosedBondTrail.index_pair_east (C : ClosedBondTrail) (f : Vertex) :
    C.index (f + Direction.east.step) + C.index f =
      (if (dualCrossing f .east).bond ∈ C.bonds then 1 else 0) := by
  unfold ClosedBondTrail.index trailFaceIndex
  rw [list_sum_pair]
  simp_rw [eastFaceBit_step_east]
  exact bondBit_sum C.bondSimple _

private theorem ClosedBondTrail.index_pair_north (C : ClosedBondTrail) (f : Vertex) :
    C.index (f + Direction.north.step) + C.index f =
      (if (dualCrossing f .north).bond ∈ C.bonds then 1 else 0) := by
  unfold ClosedBondTrail.index trailFaceIndex
  rw [list_sum_pair]
  simp_rw [eastFaceBit_step_north]
  rw [← list_sum_pair, C.closed.vertexPair_sum, zmodTwo_add_self, add_zero]
  exact bondBit_sum C.bondSimple _

/-- The dual edge reads exactly the indicator of its crossed primal bond. -/
theorem ClosedBondTrail.index_pair_step (C : ClosedBondTrail) (f : Vertex) (dir : Direction) :
    C.index (f + dir.step) + C.index f =
      (if (dualCrossing f dir).bond ∈ C.bonds then 1 else 0) := by
  rcases f with ⟨x,y⟩
  cases dir with
  | east => exact C.index_pair_east _
  | north => exact C.index_pair_north _
  | west =>
    have h := C.index_pair_east (x - 1,y)
    simp only [Direction.step, Prod.mk_add_mk, sub_add_cancel, add_zero, dualCrossing] at h ⊢
    rw [add_comm]
    convert h using 1 <;> rfl
  | south =>
    have h := C.index_pair_north (x,y - 1)
    simp only [Direction.step, Prod.mk_add_mk, sub_add_cancel, add_zero, dualCrossing] at h ⊢
    rw [add_comm]
    convert h using 1 <;> rfl

theorem ClosedBondTrail.index_step (C : ClosedBondTrail) (f : Vertex) (dir : Direction) :
    C.index (f + dir.step) =
      C.index f + (if (dualCrossing f dir).bond ∈ C.bonds then 1 else 0) := by
  rw [← C.index_pair_step, ← add_assoc, add_comm (C.index f) (C.index (f + dir.step)),
    add_assoc, zmodTwo_add_self, add_zero]

theorem ClosedBondTrail.index_step_iff (C : ClosedBondTrail) (f : Vertex) (dir : Direction) :
    C.index (f + dir.step) ≠ C.index f ↔ (dualCrossing f dir).bond ∈ C.bonds := by
  rw [C.index_step]
  by_cases h : (dualCrossing f dir).bond ∈ C.bonds <;> simp [h]

theorem ClosedBondTrail.tail_mem_vertices (C : ClosedBondTrail) {e : Dart} (he : e ∈ C.darts) :
    e.tail ∈ C.vertices := by
  exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem he))

theorem ClosedBondTrail.head_mem_vertices (C : ClosedBondTrail) {e : Dart} (he : e ∈ C.darts) :
    e.head ∈ C.vertices := by
  exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem he))

theorem ClosedBondTrail.endpoints_mem_vertices (C : ClosedBondTrail) {e : Dart}
    (he : e.bond ∈ C.bonds) : e.tail ∈ C.vertices ∧ e.head ∈ C.vertices := by
  obtain ⟨d, hd, hde⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  rcases (Dart.bond_eq_iff d e).mp hde with rfl | rfl
  · exact ⟨C.tail_mem_vertices hd, C.head_mem_vertices hd⟩
  · exact ⟨by simpa using C.head_mem_vertices hd, C.tail_mem_vertices hd⟩

/-- Outside any bounding rectangle of the actual trail, the east-ray
count vanishes. To the west it reads the whole row cut, which is even. -/
theorem ClosedBondTrail.index_zero_outside_rectangle (C : ClosedBondTrail)
    {lo hi f : Vertex}
    (hbox : ∀ v ∈ C.vertices, lo.1 ≤ v.1 ∧ v.1 ≤ hi.1 ∧ lo.2 ≤ v.2 ∧ v.2 ≤ hi.2)
    (hf : f.1 < lo.1 ∨ hi.1 ≤ f.1 ∨ f.2 < lo.2 ∨ hi.2 ≤ f.2) :
    C.index f = 0 := by
  unfold ClosedBondTrail.index trailFaceIndex
  rcases hf with hwest | heast | hsouth | hnorth
  · have he : C.darts.map (eastFaceBit f) = C.darts.map (rowCrossing f.2) := by
      apply List.map_congr_left
      intro e he
      simp [eastFaceBit, hwest.trans_le (hbox _ (C.tail_mem_vertices he)).1]
    rw [he, C.closed.rowCrossing_sum, zmodTwo_add_self]
  · have he : C.darts.map (eastFaceBit f) = C.darts.map (fun _ => 0) := by
      apply List.map_congr_left
      intro e he
      simp [eastFaceBit, not_lt_of_ge ((hbox _ (C.tail_mem_vertices he)).2.1.trans heast)]
    simp [he]
  · have he : C.darts.map (eastFaceBit f) = C.darts.map (fun _ => 0) := by
      apply List.map_congr_left
      intro e he
      simp [eastFaceBit, rowCrossing, rowSide, hsouth.trans_le (hbox _ (C.tail_mem_vertices he)).2.2.1,
        hsouth.trans_le (hbox _ (C.head_mem_vertices he)).2.2.1, zmodTwo_add_self]
    simp [he]
  · have he : C.darts.map (eastFaceBit f) = C.darts.map (fun _ => 0) := by
      apply List.map_congr_left
      intro e he
      simp [eastFaceBit, rowCrossing, rowSide,
        not_lt_of_ge ((hbox _ (C.tail_mem_vertices he)).2.2.2.trans hnorth),
        not_lt_of_ge ((hbox _ (C.head_mem_vertices he)).2.2.2.trans hnorth)]
    simp [he]

theorem ClosedBondTrail.index_finite_support (C : ClosedBondTrail) :
    (Function.support C.index).Finite := by
  let n := C.vertices.sup (fun v => max v.1.natAbs v.2.natAbs)
  have hbox (v : Vertex) (hv : v ∈ C.vertices) :
      -(n : ℤ) ≤ v.1 ∧ v.1 ≤ n ∧ -(n : ℤ) ≤ v.2 ∧ v.2 ≤ n := by
    have hn := Finset.le_sup (s := C.vertices) (f := fun v => max v.1.natAbs v.2.natAbs) hv
    have h₁ : v.1.natAbs ≤ n := (le_max_left _ _).trans hn
    have h₂ : v.2.natAbs ≤ n := (le_max_right _ _).trans hn
    omega
  apply (square 0 n).finite_toSet.subset
  intro f hf
  by_contra hnot
  have h := C.index_zero_outside_rectangle (lo := (-(n : ℤ), -(n : ℤ)))
    (hi := ((n : ℤ), (n : ℤ))) hbox (f := f)
  simp only [Finset.mem_coe, mem_square, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at hnot
  exact hf (h (by omega))

/-- A northeast-face push-off of a primal step is open whenever both
primal endpoints miss the trail. The crossed bond touches an endpoint
of the primal step even when it is perpendicular to that step. -/
theorem ClosedBondTrail.index_eq_of_dart_avoids (C : ClosedBondTrail) (e : Dart)
    (ht : e.tail ∉ C.vertices) (hh : e.head ∉ C.vertices) :
    C.index e.head = C.index e.tail := by
  apply not_not.mp
  intro hn
  have hp := C.endpoints_mem_vertices ((C.index_step_iff e.tail e.direction).mp hn)
  rcases e with ⟨⟨x,y⟩, dir⟩
  cases dir with
  | east => exact hh (by simpa only [Dart.head, dualCrossing, Direction.step, Prod.mk_add_mk, add_zero] using hp.1)
  | north => exact hh (by simpa only [Dart.head, dualCrossing, Direction.step, Prod.mk_add_mk, add_zero] using hp.1)
  | west => exact ht hp.1
  | south => exact ht hp.1

/-- A dual walk reads the sum of the bonds it crosses. -/
theorem ClosedBondTrail.dual_walk_intersection (C : ClosedBondTrail) {u v : Vertex}
    {l : List Dart} (walk : EdgeWalk u l v) :
    C.index u + C.index v =
      (l.map fun e => if (dualCrossing e.tail e.direction).bond ∈ C.bonds then 1 else 0).sum := by
  induction walk with
  | nil => simp [zmodTwo_add_self]
  | @cons e _ v _ ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih, ← C.index_pair_step]
    change C.index e.tail + C.index v =
      (C.index e.head + C.index e.tail) + (C.index e.head + C.index v)
    calc
      _ = (C.index e.head + C.index e.tail) + (C.index e.head + C.index v) := by
        have hz := zmodTwo_add_self (C.index e.head)
        calc
          _ = C.index e.tail + C.index v + (C.index e.head + C.index e.head) := by rw [hz, add_zero]
          _ = _ := by abel

/-- A followed physical circuit with a bond-simple trace defines the
same contour as its cyclic physical walk. -/
def ClosedBondTrail.ofFollowed {ω : Config} (l : List Dart) {first last : Dart}
    (hf : TraceSegment.follows ω l) (hfirst : l.head? = some first)
    (hlast : l.getLast? = some last) (hclosed : last.head = first.tail)
    (hnodup : (l.map Dart.bond).Nodup) : ClosedBondTrail :=
  ⟨first.tail, l, hclosed ▸ edgeWalk_of_followed hf hfirst hlast, hnodup⟩

/-- The closed-trail index is additive over a finite family, even when
different trails share vertices or their boundaries cancel mod two. -/
def contourFamilyIndex {ι : Type*} (I : Finset ι) (trail : ι → ClosedBondTrail)
    (f : Vertex) : ZMod 2 := ∑ c ∈ I, (trail c).index f

theorem contourFamilyIndex_step {ι : Type*} (I : Finset ι) (trail : ι → ClosedBondTrail)
    (f : Vertex) (dir : Direction) :
    contourFamilyIndex I trail (f + dir.step) = contourFamilyIndex I trail f +
      ∑ c ∈ I, (if (dualCrossing f dir).bond ∈ (trail c).bonds then 1 else 0) := by
  simp only [contourFamilyIndex, ClosedBondTrail.index_step, Finset.sum_add_distrib]

theorem contourFamilyIndex_finite_support {ι : Type*} (I : Finset ι) (trail : ι → ClosedBondTrail) :
    (Function.support (contourFamilyIndex I trail)).Finite := by
  classical
  let B := I.biUnion (fun c => (trail c).index_finite_support.toFinset)
  apply B.finite_toSet.subset
  intro f hf
  by_contra hn
  apply hf
  apply Finset.sum_eq_zero
  intro c hc
  by_contra h
  exact hn (Finset.mem_biUnion.mpr ⟨c, hc, (trail c).index_finite_support.mem_toFinset.mpr h⟩)

end Lorentz.Geometry
