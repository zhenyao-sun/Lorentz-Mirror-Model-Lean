module

public import Lorentz.UniqueRay
public import Lorentz.SupportLine

@[expose] public section

namespace Lorentz.UniqueRay

/-- The horizontal dual ray from the center of the indexed face crosses
north-oriented primal bonds strictly east of the face's lower-left vertex. -/
def EastRayCrosses (face : Vertex) (bond : Finset Dart) : Prop :=
  ∃ x : ℤ, face.1 < x ∧ bond = (⟨(x, face.2), .north⟩ : Dart).bond

def eastNeighbor (face : Vertex) : Vertex := (face.1 + 1, face.2)

def eastFaceBond (face : Vertex) : Finset Dart :=
  (⟨eastNeighbor face, .north⟩ : Dart).bond

theorem eastRayCrosses_iff (face : Vertex) (bond : Finset Dart) :
    EastRayCrosses face bond ↔ EastRayCrosses (eastNeighbor face) bond ∨ bond = eastFaceBond face := by
  constructor
  · rintro ⟨x, hx, heq⟩
    by_cases hn : face.1 + 1 < x
    · exact Or.inl ⟨x, hn, heq⟩
    · right
      have h := show x = face.1 + 1 by omega
      simpa [eastFaceBond, eastNeighbor, h] using heq
  · rintro (⟨x, hx, heq⟩ | heq)
    · exact ⟨x, by change face.1 + 1 < x at hx; omega, heq⟩
    · exact ⟨face.1 + 1, by omega, heq⟩

theorem not_eastRayCrosses_eastFaceBond (face : Vertex) :
    ¬ EastRayCrosses (eastNeighbor face) (eastFaceBond face) := by
  rintro ⟨x, hx, hb⟩
  change face.1 + 1 < x at hx
  rcases (Dart.bond_eq_iff _ _).mp hb with h | h
  · have he : face.1 + 1 = x := congrArg (fun e : Dart ↦ e.tail.1) h
    omega
  · have hd := congrArg Dart.direction h
    change Direction.north = Direction.south at hd
    contradiction

open scoped Classical in
noncomputable def eastRayCrossings (face : Vertex) (support : Finset (Finset Dart)) : ℕ :=
  (support.filter (EastRayCrosses face)).card

theorem eastRayCrossings_eq (face : Vertex) (support : Finset (Finset Dart)) :
    eastRayCrossings face support =
      eastRayCrossings (eastNeighbor face) support + if eastFaceBond face ∈ support then 1 else 0 := by
  classical
  have hfilter : support.filter (EastRayCrosses face) =
      support.filter (EastRayCrosses (eastNeighbor face)) ∪
        support.filter (fun b ↦ b = eastFaceBond face) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_union]
    rw [eastRayCrosses_iff face b]
    tauto
  have hdis : Disjoint (support.filter (EastRayCrosses (eastNeighbor face)))
      (support.filter (fun b ↦ b = eastFaceBond face)) := by
    apply Finset.disjoint_left.mpr
    intro b h₁ h₂
    have hb := (Finset.mem_filter.mp h₂).2
    subst b
    exact not_eastRayCrosses_eastFaceBond face (Finset.mem_filter.mp h₁).2
  rw [eastRayCrossings, hfilter, Finset.card_union_of_disjoint hdis, eastRayCrossings]
  rw [Finset.filter_eq']
  split <;> simp

open scoped Classical in
noncomputable def eastRayFaceSign (face : Vertex) (closedSupport : Finset (Finset Dart)) : ℝ :=
  checkerboard face * (-1 : ℝ) ^ eastRayCrossings face closedSupport

/-- Across a horizontal dual step the checkerboard-corrected crossing
sign flips precisely when the intervening primal bond is absent from the
given closed-bond support. -/
theorem eastRayFaceSign_eastNeighbor (face : Vertex) (closedSupport : Finset (Finset Dart)) :
    eastRayFaceSign (eastNeighbor face) closedSupport =
      if eastFaceBond face ∈ closedSupport then eastRayFaceSign face closedSupport
      else -eastRayFaceSign face closedSupport := by
  have hboard : checkerboard (eastNeighbor face) = -checkerboard face := by
    have he : eastNeighbor face = face + Direction.east.step := by
      ext <;> simp [eastNeighbor, Direction.step]
    rw [he, checkerboard_add_step]
  unfold eastRayFaceSign
  rw [hboard, eastRayCrossings_eq face closedSupport]
  by_cases hf : eastFaceBond face ∈ closedSupport <;> simp [hf, pow_succ]

def sideBit (inside : Vertex → Bool) (x : Vertex) : ZMod 2 :=
  if inside x then 1 else 0

/-- The parity of the number of changes of side along a vertex path.
The starting vertex is separate from the subsequent vertices. -/
def cutCrossingParity (inside : Vertex → Bool) (start : Vertex) : List Vertex → ZMod 2
  | [] => 0
  | x :: xs => (if inside start = inside x then 0 else 1) + cutCrossingParity inside x xs

private theorem side_change_eq (inside : Vertex → Bool) (x y : Vertex) :
    (if inside x = inside y then (0 : ZMod 2) else 1) = sideBit inside x + sideBit inside y := by
  unfold sideBit
  cases inside x <;> cases inside y <;> decide

private theorem side_bit_add_self (inside : Vertex → Bool) (x : Vertex) :
    sideBit inside x + sideBit inside x = 0 := by
  unfold sideBit
  cases inside x <;> decide

/-- The parity of crossings of a cut depends only on the endpoint sides. -/
theorem cutCrossingParity_eq_ends (inside : Vertex → Bool) (start : Vertex)
    (visits : List Vertex) :
    cutCrossingParity inside start visits =
      sideBit inside start + sideBit inside (visits.getLast?.getD start) := by
  induction visits generalizing start with
  | nil => simp [cutCrossingParity, side_bit_add_self]
  | cons head tail ih =>
    rw [cutCrossingParity, side_change_eq, ih, List.getLast?_cons]
    simp only [Option.getD_some, ← add_assoc]
    rw [add_assoc (sideBit inside start), side_bit_add_self, add_zero]

theorem cutCrossingParity_closed (inside : Vertex → Bool) {start : Vertex}
    {visits : List Vertex} (hclosed : visits.getLast?.getD start = start) :
    cutCrossingParity inside start visits = 0 := by
  rw [cutCrossingParity_eq_ends, hclosed, side_bit_add_self]

def paritySign (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

theorem paritySign_add (a b : ZMod 2) : paritySign (a + b) = paritySign a * paritySign b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have bit (z : ZMod 2) : z = 0 ∨ z = 1 := by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases bit a with rfl | rfl <;> rcases bit b with rfl | rfl <;> simp [paritySign, h11, h10]

/-- The checkerboard-corrected winding sign for a contour satisfying the
integrated even-edge condition. -/
def contourFaceSign (edges : Geometry.EvenEdges) (x : ℕ) (y : ℤ) : ℝ :=
  checkerboard ((x : ℤ), y) * paritySign (edges.parity x y)

theorem contourFaceSign_step_east (edges : Geometry.EvenEdges) (x : ℕ) (y : ℤ) :
    contourFaceSign edges (x + 1) y =
      if edges.vertical (x + 1) y = 0 then -contourFaceSign edges x y
      else contourFaceSign edges x y := by
  have hboard : checkerboard (((x + 1 : ℕ) : ℤ), y) = -checkerboard ((x : ℤ), y) := by
    convert checkerboard_add_step ((x : ℤ), y) .east using 2
    simp [Direction.step]
  rw [contourFaceSign, hboard, edges.parity_step_east, paritySign_add]
  by_cases h : edges.vertical (x + 1) y = 0 <;> by_cases hpar : edges.parity x y = 0 <;>
    simp [contourFaceSign, paritySign, h, hpar]

theorem contourFaceSign_step_north (edges : Geometry.EvenEdges) (x : ℕ) (y : ℤ) :
    contourFaceSign edges x (y + 1) =
      if edges.horizontal x (y + 1) = 0 then -contourFaceSign edges x y
      else contourFaceSign edges x y := by
  have hboard : checkerboard ((x : ℤ), y + 1) = -checkerboard ((x : ℤ), y) := by
    convert checkerboard_add_step ((x : ℤ), y) .north using 2
    simp [Direction.step]
  rw [contourFaceSign, hboard, edges.parity_step_north, paritySign_add]
  by_cases h : edges.horizontal x (y + 1) = 0 <;> by_cases hpar : edges.parity x y = 0 <;>
    simp [contourFaceSign, paritySign, h, hpar]


/-- Sum the closed-trail parities that contribute at this face. The
finiteness of the nonzero contributions is a geometric obligation. -/
noncomputable def windingFaceSign {ι : Type*} (index : ι → Vertex → ZMod 2) (x : Vertex) : ℝ :=
  checkerboard x * paritySign (∑ᶠ c, index c x)

open scoped Classical in
/-- Across one dual edge, the term from the unique closed trail that
owns the crossing bond cancels the checkerboard flip. With no such
owner the checkerboard flip remains. -/
theorem windingFaceSign_step {ι : Type*} (index : ι → Vertex → ZMod 2) (x : Vertex)
    (dir : Direction) (owner : ι → Prop)
    (hfinite : (Function.support fun c ↦ index c x).Finite)
    (hunique : {c | owner c}.Subsingleton)
    (hstep : ∀ c, index c (x + dir.step) = index c x +
      (if owner c then 1 else 0)) :
    windingFaceSign index (x + dir.step) =
      if ∃ c, owner c then windingFaceSign index x else -windingFaceSign index x := by
  classical
  let bit (c : ι) : ZMod 2 := if owner c then 1 else 0
  have he : Function.support bit = {c | owner c} := by
    ext c
    by_cases h : owner c <;> simp [Function.support, bit, h]
  have hsum : (∑ᶠ c, index c (x + dir.step)) =
      (∑ᶠ c, index c x) + ∑ᶠ c, bit c := by
    have hfun : (fun c ↦ index c (x + dir.step)) = fun c ↦ index c x + bit c := funext hstep
    rw [hfun]
    exact finsum_add_distrib hfinite (he.symm ▸ hunique.finite : (Function.support bit).Finite)
  rw [windingFaceSign, checkerboard_add_step, hsum, paritySign_add]
  by_cases hc : ∃ c, owner c
  · obtain ⟨c, hc'⟩ := hc
    have hb : ∑ᶠ d, bit d = 1 := by
      rw [finsum_eq_single bit c]
      · simp [bit, hc']
      · intro d hd
        exact by simp [bit, show ¬owner d from fun h ↦ hd (hunique h hc')]
    rw [ite_eq_left ⟨c, hc'⟩, hb, show paritySign 1 = -1 by simp [paritySign], windingFaceSign]
    ring
  · have hb : bit = 0 := by
      funext c
      simp [bit, show ¬owner c from fun h ↦ hc ⟨c, h⟩]
    have hz : ∑ᶠ c, bit c = 0 := by rw [hb]; simp
    rw [ite_eq_right hc, hz, show paritySign 0 = 1 by simp [paritySign], windingFaceSign]
    ring

end Lorentz.UniqueRay
