module

public import Lorentz.ClosedTrailFaceIndex

@[expose] public section

namespace Lorentz.Geometry

open Filter

/-- The face immediately counterclockwise from the specified outgoing port. -/
def portFace (v : Vertex) : Direction → Vertex
  | .east => v
  | .north => (v.1 - 1, v.2)
  | .west => (v.1 - 1, v.2 - 1)
  | .south => (v.1, v.2 - 1)

def leftDualFace (e : Dart) : Vertex := portFace e.tail e.direction

def clockwise (p : Direction) : Direction := p.quarterTurn.opposite

def ClosedBondTrail.portBit (C : ClosedBondTrail) (v : Vertex) (p : Direction) : ZMod 2 :=
  if (⟨v,p⟩ : Dart).bond ∈ C.bonds then 1 else 0

theorem leftDualFace_incoming (v : Vertex) (p : Direction) :
    leftDualFace (⟨v,p⟩ : Dart).reverse = portFace v (clockwise p) := by
  rcases v with ⟨x,y⟩
  cases p <;>
    simp [leftDualFace, Dart.reverse, Dart.head, clockwise, portFace, Direction.step,
      Direction.quarterTurn, Direction.opposite] <;> omega

/-- The two faces bordering the given port differ by exactly that port's
bond bit. -/
theorem ClosedBondTrail.index_pair_port (C : ClosedBondTrail) (v : Vertex) (p : Direction) :
    C.index (portFace v p) + C.index (portFace v (clockwise p)) = C.portBit v p := by
  rcases v with ⟨x,y⟩
  cases p with
  | east =>
    have h := C.index_pair_step (x,y-1) .north
    simpa [portFace, clockwise, ClosedBondTrail.portBit, Direction.quarterTurn,
      Direction.opposite, Direction.step, dualCrossing] using h
  | north =>
    have h := C.index_pair_step (x,y) .west
    simp only [portFace, clockwise, ClosedBondTrail.portBit, Direction.quarterTurn,
      Direction.opposite, Direction.step, dualCrossing, Prod.mk_add_mk, add_zero] at h ⊢
    convert h using 1 <;> rfl
  | west =>
    have hb : (⟨(x-1,y), .east⟩ : Dart).bond = (⟨(x,y), .west⟩ : Dart).bond := by
      apply (Dart.bond_eq_iff _ _).mpr
      right
      simp [Dart.reverse, Dart.head, Direction.step, Direction.opposite, sub_eq_add_neg]
    have h := C.index_pair_step (x-1,y) .south
    simp only [portFace, clockwise, ClosedBondTrail.portBit, Direction.quarterTurn,
      Direction.opposite, Direction.step, dualCrossing, Prod.mk_add_mk, add_zero, hb] at h ⊢
    convert h using 1; rfl
  | south =>
    have hb : (⟨(x,y-1), .north⟩ : Dart).bond = (⟨(x,y), .south⟩ : Dart).bond := by
      apply (Dart.bond_eq_iff _ _).mpr
      right
      simp [Dart.reverse, Dart.head, Direction.step, Direction.opposite, sub_eq_add_neg]
    have h := C.index_pair_step (x-1,y-1) .east
    have ht : x - 1 + 1 = x := by omega
    simp only [portFace, clockwise, ClosedBondTrail.portBit, Direction.quarterTurn,
      Direction.opposite, Direction.step, dualCrossing, Prod.mk_add_mk, add_zero, ht, hb] at h ⊢
    convert h using 1

theorem ClosedBondTrail.index_left_reverse (C : ClosedBondTrail) (e : Dart) :
    C.index (leftDualFace e) + C.index (leftDualFace e.reverse) =
      (if e.bond ∈ C.bonds then 1 else 0) := by
  rcases e with ⟨v,p⟩
  rw [leftDualFace_incoming]
  exact C.index_pair_port v p

private theorem clockwise_quarterTurn (p : Direction) : clockwise p.quarterTurn = p := by
  cases p <;> rfl

private theorem clockwise_twice (p : Direction) : clockwise (clockwise p) = p.opposite := by
  cases p <;> rfl

private theorem port_cases {p q : Direction} (hne : q ≠ p) :
    q = clockwise p ∨ q = p.quarterTurn ∨ q = p.opposite := by
  cases p <;> cases q <;> simp_all [clockwise, Direction.opposite, Direction.quarterTurn]

theorem ClosedBondTrail.port_balance (C : ClosedBondTrail) (v : Vertex) (p : Direction) :
    C.portBit v p + C.portBit v p.quarterTurn +
      (C.portBit v p.opposite + C.portBit v (clockwise p)) = 0 := by
  have h₁ : clockwise p.opposite = p.quarterTurn := by cases p <;> rfl
  rw [← C.index_pair_port v p, ← C.index_pair_port v p.quarterTurn,
    ← C.index_pair_port v p.opposite, ← C.index_pair_port v (clockwise p),
    clockwise_quarterTurn, clockwise_twice, h₁]
  have hzero (q : Direction) := zmodTwo_add_self (C.index (portFace v q))
  calc
    _ = (C.index (portFace v p) + C.index (portFace v p)) +
        (C.index (portFace v (clockwise p)) + C.index (portFace v (clockwise p))) +
        ((C.index (portFace v p.quarterTurn) + C.index (portFace v p.quarterTurn)) +
        (C.index (portFace v p.opposite) + C.index (portFace v p.opposite))) := by abel
    _ = _ := by simp only [hzero, add_zero]

/-- If a straight walk uses neither bond of a closed contour at its
two ports, the remaining ports of the contour occur together. Thus
the detected straight-through contact has four alternating ports. -/
theorem ClosedBondTrail.straight_passage_transverse_ports (C : ClosedBondTrail) (v : Vertex)
    (p : Direction) (hp : (⟨v,p⟩ : Dart).bond ∉ C.bonds)
    (ho : (⟨v,p.opposite⟩ : Dart).bond ∉ C.bonds) :
    (⟨v,clockwise p⟩ : Dart).bond ∈ C.bonds ↔
      (⟨v,p.quarterTurn⟩ : Dart).bond ∈ C.bonds := by
  have h := C.port_balance v p
  unfold ClosedBondTrail.portBit at h
  rw [ite_eq_right hp, ite_eq_right ho, zero_add, zero_add] at h
  by_cases h₁ : (⟨v,clockwise p⟩ : Dart).bond ∈ C.bonds <;>
    by_cases h₂ : (⟨v,p.quarterTurn⟩ : Dart).bond ∈ C.bonds <;>
    simp_all

/-- A passage using two bonds disjoint from the closed trail changes
its left-face index exactly when it is straight and the transverse
left port belongs to the trail. A turn has zero parity even if both
of its spare ports belong to the trail. -/
theorem ClosedBondTrail.index_pair_passage (C : ClosedBondTrail) (v : Vertex)
    (p q : Direction) (hne : q ≠ p)
    (hp : (⟨v,p⟩ : Dart).bond ∉ C.bonds) (hq : (⟨v,q⟩ : Dart).bond ∉ C.bonds) :
    C.index (portFace v (clockwise p)) + C.index (portFace v q) =
      if q = p.opposite then C.portBit v (clockwise p) else 0 := by
  rcases port_cases hne with rfl | rfl | rfl
  · have hd : clockwise p ≠ p.opposite := by cases p <;> decide
    rw [ite_eq_right hd, zmodTwo_add_self]
  · have hd : p.quarterTurn ≠ p.opposite := by cases p <;> decide
    rw [ite_eq_right hd]
    have h₁ := C.index_pair_port v p
    have h₂ := C.index_pair_port v p.quarterTurn
    rw [clockwise_quarterTurn] at h₂
    simp only [ClosedBondTrail.portBit, hp, hq, ite_false] at h₁ h₂
    calc
      _ = (C.index (portFace v p) + C.index (portFace v (clockwise p))) +
          (C.index (portFace v p.quarterTurn) + C.index (portFace v p)) := by
        have hz := zmodTwo_add_self (C.index (portFace v p))
        calc
          _ = _ + (C.index (portFace v p) + C.index (portFace v p)) := by rw [hz, add_zero]
          _ = _ := by abel
      _ = 0 := by rw [h₁, h₂, add_zero]
  · rw [ite_eq_left rfl, ← clockwise_twice p, C.index_pair_port]

/-- The outgoing and incoming orientations use the same local port test.
In the straight case the clockwise port of the reversed arrival is the
transverse port on the left of the walk. -/
theorem ClosedBondTrail.index_pair_walk_step (C : ClosedBondTrail) {e f : Dart}
    (hjoin : e.head = f.tail) (hne : f.direction ≠ e.direction.opposite)
    (he : e.bond ∉ C.bonds) (hf : f.bond ∉ C.bonds) :
    C.index (leftDualFace e) + C.index (leftDualFace f) =
      if f.direction = e.direction then C.portBit f.tail e.direction.quarterTurn else 0 := by
  have hr : (⟨f.tail,e.direction.opposite⟩ : Dart) = e.reverse := by
    rw [← hjoin]
    rfl
  have h := C.index_pair_passage f.tail e.direction.opposite f.direction hne
    (by rw [hr, Dart.bond_reverse]; exact he) (by simpa using hf)
  have hl : portFace f.tail (clockwise e.direction.opposite) = leftDualFace e := by
    rw [← leftDualFace_incoming, hr, Dart.reverse_reverse]
  have hq : clockwise e.direction.opposite = e.direction.quarterTurn := by
    cases e.direction <;> rfl
  rw [hl, hq, Direction.opposite_opposite] at h
  exact h

/-- Proper escape of a physical dart walk is measured by its tail
vertices. The left-face push-off remains at bounded distance. -/
def EscapingDartWalk (path : ℕ → Dart) : Prop :=
  ∀ sites : Finset Vertex, ∀ᶠ n in atTop, (path n).tail ∉ sites

theorem EscapingDartWalk.leftFace {path : ℕ → Dart} (h : EscapingDartWalk path)
    (sites : Finset Vertex) : ∀ᶠ n in atTop, leftDualFace (path n) ∉ sites := by
  let tails := ((sites ×ˢ (Finset.univ : Finset Direction)).image
    (fun p => p.1 - portFace 0 p.2))
  filter_upwards [h tails] with n hn
  intro hmem
  apply hn
  refine Finset.mem_image.mpr ⟨(leftDualFace (path n), (path n).direction),
    Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩, ?_⟩
  rcases path n with ⟨⟨x,y⟩,p⟩
  change portFace (x,y) p - portFace 0 p = (x,y)
  cases p <;> simp [portFace, Prod.mk_sub_mk]

/-- A reverse-oriented subsequence of a proper physical two-sided
orbit is proper when its occurrence indices run strictly into the past.
This is the orientation of the retained past leaving the cut. -/
theorem escaping_reverse_subsequence {orbit : ℤ → Dart} {idx : ℕ → ℤ}
    (hvisits : ∀ sites : Finset Vertex, {j : ℤ | (orbit j).tail ∈ sites}.Finite)
    (hhead : ∀ j, (orbit j).head = (orbit (j + 1)).tail)
    (hdec : ∀ n, idx (n + 1) < idx n) :
    EscapingDartWalk (fun n => (orbit (idx n)).reverse) := by
  have hle (n : ℕ) : idx n ≤ idx 0 - (n : ℤ) := by
    induction n with
    | zero => simp
    | succ n ih => have := hdec n; omega
  intro sites
  obtain ⟨a, ha⟩ := (hvisits sites).bddBelow
  filter_upwards [eventually_ge_atTop (idx 0 - a + 2).toNat] with n hn
  intro h
  have hh : (orbit (idx n + 1)).tail ∈ sites := by
    rw [← hhead]
    exact h
  have hb : a ≤ idx n + 1 := ha hh
  have hc := hle n
  omega

/-- The straight-through transverse intersection bit, counted after an
incoming dart and before the next dart of the escaping walk. -/
def ClosedBondTrail.passageCross (C : ClosedBondTrail) (e f : Dart) : ZMod 2 :=
  if f.direction = e.direction then C.portBit f.tail e.direction.quarterTurn else 0

theorem ClosedBondTrail.prefix_intersections (C : ClosedBondTrail) (p : ℕ → Dart)
    (hjoin : ∀ n, (p n).head = (p (n+1)).tail)
    (hne : ∀ n, (p (n+1)).direction ≠ (p n).direction.opposite)
    (hdis : ∀ n, (p n).bond ∉ C.bonds) (n : ℕ) :
    (∑ j ∈ Finset.range n, C.passageCross (p j) (p (j+1))) =
      C.index (leftDualFace (p 0)) + C.index (leftDualFace (p n)) := by
  induction n with
  | zero => simp [zmodTwo_add_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := C.index_pair_walk_step (hjoin n) (hne n) (hdis n) (hdis (n+1))
    rw [← show _ = C.passageCross (p n) (p (n+1)) from h]
    rw [add_assoc, ← add_assoc (C.index (leftDualFace (p n))), zmodTwo_add_self, zero_add]

/-- The proper escaping walk computes the index from a finite prefix
of its contact parities. If the walk starts on the reverse of the cut
dart, the midpoint connector crosses no contour bond at the cut. -/
theorem ClosedBondTrail.cut_index_eventually_eq_intersections (C : ClosedBondTrail)
    (cut : Dart) (p : ℕ → Dart) (hstart : p 0 = cut.reverse)
    (hproper : EscapingDartWalk p)
    (hjoin : ∀ n, (p n).head = (p (n+1)).tail)
    (hne : ∀ n, (p (n+1)).direction ≠ (p n).direction.opposite)
    (hdis : ∀ n, (p n).bond ∉ C.bonds) :
    ∀ᶠ N in atTop, (∑ j ∈ Finset.range N, C.passageCross (p j) (p (j+1))) =
      C.index (leftDualFace cut) := by
  have hcut : cut.bond ∉ C.bonds := by simpa [hstart] using hdis 0
  have hzero : C.index (leftDualFace cut.reverse) = C.index (leftDualFace cut) := by
    have h := C.index_left_reverse cut
    rw [ite_eq_right hcut] at h
    rw [← add_zero (C.index (leftDualFace cut.reverse)), ← h]
    rw [add_left_comm, zmodTwo_add_self, add_zero]
  filter_upwards [hproper.leftFace C.index_finite_support.toFinset] with N hN
  have hz : C.index (leftDualFace (p N)) = 0 := by
    by_contra hn
    exact hN (C.index_finite_support.mem_toFinset.mpr hn)
  rw [C.prefix_intersections p hjoin hne hdis, hz, add_zero, hstart, hzero]

theorem ClosedBondTrail.passageCross_eventually_zero (C : ClosedBondTrail) {p : ℕ → Dart}
    (hproper : EscapingDartWalk p) :
    ∀ᶠ n in atTop, C.passageCross (p n) (p (n+1)) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hproper C.vertices)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hout := hN (n+1) (Nat.le_succ_of_le hn)
  unfold ClosedBondTrail.passageCross ClosedBondTrail.portBit
  have hport : (⟨(p (n+1)).tail, (p n).direction.quarterTurn⟩ : Dart).bond ∉ C.bonds := by
    intro hb
    exact hout (C.endpoints_mem_vertices hb).1
  simp [hport]

/-- A retained path escaping every finite set must meet a contour of
nonzero index at its start. The connector is an actual dual walk,
and its crossed bonds are included in the alternative. -/
theorem ClosedBondTrail.separator_meets_connector_or_walk (C : ClosedBondTrail) {u : Vertex}
    {connector : List Dart} (p : ℕ → Dart) (hproper : EscapingDartWalk p)
    (hjoin : ∀ n, (p n).head = (p (n+1)).tail)
    (hc : EdgeWalk u connector (p 0).tail) (hencloses : C.index u ≠ 0) :
    (∃ e ∈ connector, (dualCrossing e.tail e.direction).bond ∈ C.bonds) ∨
      ∃ n, (p n).tail ∈ C.vertices := by
  classical
  by_contra hn
  push Not at hn
  have hconst (n : ℕ) : C.index (p n).tail = C.index (p 0).tail := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hh : (p n).head ∉ C.vertices := by rw [hjoin]; exact hn.2 (n+1)
      rw [← hjoin, C.index_eq_of_dart_avoids (p n) (hn.2 n) hh, ih]
  obtain ⟨n, hou⟩ := (hproper C.index_finite_support.toFinset).exists
  have hz : C.index (p n).tail = 0 := by
    by_contra h
    exact hou (C.index_finite_support.mem_toFinset.mpr h)
  have hsum := C.dual_walk_intersection hc
  have hzero :
      (connector.map fun e => if (dualCrossing e.tail e.direction).bond ∈ C.bonds then (1 : ZMod 2) else 0).sum = 0 := by
    rw [show connector.map (fun e => if (dualCrossing e.tail e.direction).bond ∈ C.bonds
        then (1 : ZMod 2) else 0) = connector.map (fun _ => 0) from
      List.map_congr_left (fun e he => by simp [hn.1 e he])]
    simp
  rw [hzero, ← hconst n, hz, add_zero] at hsum
  exact hencloses hsum

/-- The geometric interface for an actual skipped past. The input
identities concern the original physical orbit and the retained
occurrence indices, before reversing the darts to leave the cut. -/
theorem ClosedBondTrail.cut_index_of_reverse_retention (C : ClosedBondTrail)
    (cut : Dart) (orbit : ℤ → Dart) (idx : ℕ → ℤ)
    (hzero : orbit (idx 0) = cut)
    (hvisits : ∀ sites : Finset Vertex, {j : ℤ | (orbit j).tail ∈ sites}.Finite)
    (hhead : ∀ j, (orbit j).head = (orbit (j+1)).tail)
    (hdec : ∀ n, idx (n+1) < idx n)
    (hinj : Function.Injective (fun j => (orbit j).bond))
    (hjoin : ∀ n, (orbit (idx (n+1))).head = (orbit (idx n)).tail)
    (hdis : ∀ n, (orbit (idx n)).bond ∉ C.bonds) :
    let p := fun n => (orbit (idx n)).reverse
    ∀ᶠ N in atTop, (∑ j ∈ Finset.range N, C.passageCross (p j) (p (j+1))) =
      C.index (leftDualFace cut) := by
  dsimp only
  apply C.cut_index_eventually_eq_intersections cut _ (congrArg Dart.reverse hzero)
    (escaping_reverse_subsequence hvisits hhead hdec)
  · intro n
    rw [Dart.head_reverse]
    exact (hjoin n).symm
  · intro n hn
    have he : (orbit (idx (n+1))).reverse = (orbit (idx n)).reverse.reverse :=
      Dart.ext (by
        rw [Dart.reverse_reverse]
        exact hjoin n) hn
    have hbond := congrArg Dart.bond he
    simp only [Dart.bond_reverse] at hbond
    exact (hdec n).ne (hinj hbond)
  · intro n
    simpa only [Dart.bond_reverse] using hdis n

/-- The straight connector from the cut's left face center to its
midpoint. The parameter zero is at the face center. -/
noncomputable def cutFaceConnector (e : Dart) (t : ℝ) : Point :=
  (1-t) • dualFaceCenter (leftDualFace e) + t • e.point (1/2)

def faceInterior (f : Vertex) (z : Point) : Prop :=
  (f.1 : ℝ) < z.1 ∧ z.1 < (f.1 : ℝ) + 1 ∧
    (f.2 : ℝ) < z.2 ∧ z.2 < (f.2 : ℝ) + 1

theorem cutFaceConnector_open (e : Dart) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    faceInterior (leftDualFace e) (cutFaceConnector e t) := by
  rcases e with ⟨⟨x,y⟩, dir⟩
  cases dir <;>
    simp [cutFaceConnector, dualFaceCenter, leftDualFace, portFace, faceInterior, Dart.point,
      Vertex.toPoint, Dart.head, Direction.step, smul_eq_mul] <;>
    constructor <;> try constructor <;> try constructor <;> try nlinarith
  all_goals (ring_nf; linarith)

theorem not_bond_point_faceInterior (f : Vertex) (e : Dart) (s : ℝ) :
    ¬ faceInterior f (e.point s) := by
  have hnot (k m : ℤ) (hl : (k : ℝ) < m) (hu : (m : ℝ) < (k : ℝ) + 1) : False := by
    have h₁ : k < m := by exact_mod_cast hl
    have h₂ : m < k + 1 := by exact_mod_cast hu
    omega
  rcases e with ⟨⟨x,y⟩, dir⟩
  intro h
  cases dir with
  | east =>
    have hz : (Dart.point ⟨(x,y), .east⟩ s).2 = (y : ℝ) := by
      simp [Dart.point, Vertex.toPoint, Dart.head, Direction.step, smul_eq_mul]
      ring
    exact hnot f.2 y (hz ▸ h.2.2.1) (hz ▸ h.2.2.2)
  | north =>
    have hz : (Dart.point ⟨(x,y), .north⟩ s).1 = (x : ℝ) := by
      simp [Dart.point, Vertex.toPoint, Dart.head, Direction.step, smul_eq_mul]
      ring
    exact hnot f.1 x (hz ▸ h.1) (hz ▸ h.2.1)
  | south =>
    have hz : (Dart.point ⟨(x,y), .south⟩ s).1 = (x : ℝ) := by
      simp [Dart.point, Vertex.toPoint, Dart.head, Direction.step, smul_eq_mul]
      ring
    exact hnot f.1 x (hz ▸ h.1) (hz ▸ h.2.1)
  | west =>
    have hz : (Dart.point ⟨(x,y), .west⟩ s).2 = (y : ℝ) := by
      simp [Dart.point, Vertex.toPoint, Dart.head, Direction.step, smul_eq_mul]
      ring
    exact hnot f.2 y (hz ▸ h.2.2.1) (hz ▸ h.2.2.2)

theorem cutFaceConnector_no_bond_point (cut e : Dart) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < 1) (s : ℝ) : cutFaceConnector cut t ≠ e.point s := by
  intro he
  exact not_bond_point_faceInterior _ _ _ (he ▸ cutFaceConnector_open cut ht ht')

end Lorentz.Geometry
