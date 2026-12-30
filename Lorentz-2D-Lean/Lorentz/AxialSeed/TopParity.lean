module

public import Lorentz.AxialSeed.LatticeTubes
public import Lorentz.TubeParity
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.AxialSeed

open Lorentz.Geometry

def advance (d : Direction) (v : Vertex) (i : ℕ) : Vertex :=
  (v.1 + (i : ℤ)*d.step.1, v.2 + (i : ℤ)*d.step.2)

def march (d : Direction) (v : Vertex) : ℕ → List Dart
  | 0 => []
  | n + 1 => (⟨v,d⟩ : Dart) :: march d (⟨v,d⟩ : Dart).head n

private theorem advance_succ (d : Direction) (v : Vertex) (i : ℕ) :
    advance d (⟨v,d⟩ : Dart).head i = advance d v (i + 1) := by
  ext <;> simp [advance, Dart.head] <;> ring

private theorem walk_march (d : Direction) (v : Vertex) (n : ℕ) :
    EdgeWalk v (march d v n) (advance d v n) := by
  induction n generalizing v with
  | zero => simpa [march, advance] using EdgeWalk.nil v
  | succ n ih =>
    rw [march, ← advance_succ]
    exact EdgeWalk.cons (ih (⟨v,d⟩ : Dart).head)

private theorem mem_march (d : Direction) (v : Vertex) (n : ℕ) {a : Dart}
    (ha : a ∈ march d v n) : ∃ i < n, a = ⟨advance d v i, d⟩ := by
  induction n generalizing v with
  | zero => simp [march] at ha
  | succ n ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · exact ⟨0, by omega, by simp [advance]⟩
    · obtain ⟨i, hi, he⟩ := ih _ hm
      refine ⟨i + 1, by omega, ?_⟩
      rwa [← advance_succ]

private theorem walk_append {u v w : Vertex} {l r : List Dart}
    (hl : EdgeWalk u l v) (hr : EdgeWalk v r w) : EdgeWalk u (l ++ r) w := by
  induction hl with
  | nil _ => exact hr
  | cons h ih => exact EdgeWalk.cons (ih hr)

/-- The closure runs along the top row outside the rectangle, then down
the column immediately outside the left boundary. -/
def topClosure (x top y : ℤ) : List Dart :=
  march .west (x, top + 1) (x + 1).toNat ++ march .south (-1, top + 1) (top + 1 - y).toNat

theorem topClosure_walk {x top y : ℤ} (hx : -1 ≤ x) (hy : y ≤ top) :
    EdgeWalk (x, top + 1) (topClosure x top y) (-1, y) := by
  have hw := walk_march .west (x, top + 1) (x + 1).toNat
  have hs := walk_march .south (-1, top + 1) (top + 1 - y).toNat
  have hWest : advance .west (x, top + 1) (x + 1).toNat = (-1, top + 1) := by
    simp [advance, Direction.step, Int.toNat_of_nonneg (by omega : 0 ≤ x + 1)]
  have hSouth : advance .south (-1, top + 1) (top + 1 - y).toNat = (-1, y) := by
    simp [advance, Direction.step, Int.toNat_of_nonneg (by omega : 0 ≤ top + 1 - y)]
  rw [hWest] at hw
  rw [hSouth] at hs
  exact walk_append hw hs

private theorem west_endpoints {x top : ℤ} {d : Dart}
    (hd : d ∈ march .west (x, top + 1) (x + 1).toNat) :
    d.tail.2 = top + 1 ∧ d.head.2 = top + 1 ∧ d.tail.1 ≤ x := by
  obtain ⟨i, _, rfl⟩ := mem_march _ _ _ hd
  simp [advance, Dart.head, Direction.step]

private theorem south_endpoints {top y : ℤ} {d : Dart}
    (hd : d ∈ march .south (-1, top + 1) (top + 1 - y).toNat) :
    d.tail.1 = -1 ∧ d.head.1 = -1 := by
  obtain ⟨i, _, rfl⟩ := mem_march _ _ _ hd
  simp [advance, Dart.head, Direction.step]

def leftParity (l : List Dart) (p : Vertex) : ZMod 2 :=
  (l.map (leftRowCrossing p.1 p.2)).sum

/-- The northwest closure changes the parity between the right inlet and
an interior vertex just below a top exit to the left of the first exit. -/
theorem topClosure_parities {w x q top y yr : ℤ} {l : List Dart} {last : Dart}
    (hwalk : EdgeWalk (-1, y) (l ++ [last]) (x, top + 1))
    (hy : y ≤ top) (hq : 0 ≤ q) (hqx : q < x) (hx : x ≤ w)
    (hlast : last.tail.1 = x)
    (hbelow : ∀ d ∈ l, d.tail.2 ≤ top ∧ d.head.2 ≤ top)
    (hcols : ∀ d ∈ l, d.tail.1 ≤ w + 1) :
    let C := (l ++ [last]) ++ topClosure x top y
    EdgeWalk (-1, y) C (-1, y) ∧
      leftParity C (w + 1, yr) = 0 ∧ leftParity C (q, top) = 1 := by
  let C := (l ++ [last]) ++ topClosure x top y
  have hclose := topClosure_walk (by omega : -1 ≤ x) hy
  have hC : EdgeWalk (-1, y) C (-1, y) := walk_append hwalk hclose
  refine ⟨hC, ?_, ?_⟩
  · unfold leftParity
    change (C.map (leftRowCrossing (w + 1) yr)).sum = 0
    have he : C.map (leftRowCrossing (w + 1) yr) = C.map (rowCrossing yr) := by
      apply List.map_congr_left
      intro d hd
      change d ∈ (l ++ [last]) ++ topClosure x top y at hd
      rcases List.mem_append.mp hd with hd | hd
      · rcases List.mem_append.mp hd with hd | hd
        · simp [leftRowCrossing, hcols d hd]
        · have he : d = last := by simpa using hd
          subst d
          simp [leftRowCrossing, hlast, hx.trans (by omega : w ≤ w+1)]
      · rcases List.mem_append.mp hd with hd | hd
        · have hh := (west_endpoints hd).2.2
          simp [leftRowCrossing, hh.trans (by omega : x ≤ w+1)]
        · have hh := (south_endpoints hd).1
          simp [leftRowCrossing, hh, (by omega : -1 ≤ w+1)]
    rw [he]
    exact hC.rowCrossing_sum_eq_zero_of_same Iff.rfl
  · have hL : (l.map (leftRowCrossing q top)).sum = 0 := by
      have hz (d : Dart) (hd : d ∈ l) : leftRowCrossing q top d = 0 := by
        have hh := hbelow d hd
        simp [leftRowCrossing, rowCrossing, rowSide, not_lt_of_ge hh.1, not_lt_of_ge hh.2]
      have he : l.map (leftRowCrossing q top) = l.map (fun _ => 0) :=
        List.map_congr_left hz
      rw [he]
      simp
    have hw : (march .west (x, top + 1) (x + 1).toNat |>.map (leftRowCrossing q top)).sum = 0 := by
      let l' := march .west (x, top + 1) (x + 1).toNat
      have hz (d : Dart) (hd : d ∈ l') : leftRowCrossing q top d = 0 := by
        have hh := west_endpoints hd
        have htop : top < top+1 := by omega
        simp [leftRowCrossing, rowCrossing, rowSide, hh.1, hh.2.1, htop, zmodTwo_add_self]
      have he : l'.map (leftRowCrossing q top) = l'.map (fun _ => 0) :=
        List.map_congr_left hz
      change (l'.map (leftRowCrossing q top)).sum = 0
      rw [he]
      simp
    have hs : (march .south (-1, top + 1) (top + 1 - y).toNat |>.map
        (leftRowCrossing q top)).sum = 1 := by
      let l' := march .south (-1, top + 1) (top + 1 - y).toNat
      have hz (d : Dart) (hd : d ∈ l') : leftRowCrossing q top d = rowCrossing top d := by
        have hh := (south_endpoints hd).1
        simp [leftRowCrossing, hh, (by omega : -1 ≤ q)]
      have he : l'.map (leftRowCrossing q top) = l'.map (rowCrossing top) :=
        List.map_congr_left hz
      have hwalk' := walk_march .south (-1, top + 1) (top + 1 - y).toNat
      have hEnd : advance .south (-1, top + 1) (top + 1 - y).toNat = (-1, y) := by
        simp [advance, Direction.step, Int.toNat_of_nonneg (by omega : 0 ≤ top + 1 - y)]
      rw [hEnd] at hwalk'
      change (l'.map (leftRowCrossing q top)).sum = 1
      rw [he, hwalk'.rowCrossing_sum]
      simp [rowSide, (by omega : top < top+1), not_lt_of_ge hy]
    have hLast : leftRowCrossing q top last = 0 := by
      simp [leftRowCrossing, hlast, not_le_of_gt hqx]
    simp [leftParity, topClosure, List.map_append, List.sum_append, hL, hLast, hw, hs]

/-- The parity-separation interface for actual finite lattice edge walks. -/
def ClosedParitySeparation : Prop :=
  ∀ {u p q : Vertex} {l r : List Dart}, EdgeWalk u l u → EdgeWalk p r q →
    leftParity l p ≠ leftParity l q →
      ∃ a ∈ l, ∃ b ∈ r,
        a.tail = b.tail ∨ a.tail = b.head ∨ a.head = b.tail ∨ a.head = b.head

/-- The ordered top exits force a common vertex in the original left
walk and right prefix. No vertex on the auxiliary closure can witness it. -/
theorem ordered_top_walks_meet (separation : ClosedParitySeparation)
    {w x q top y yr : ℤ} {l r : List Dart} {last : Dart}
    (hwalk : EdgeWalk (-1, y) (l ++ [last]) (x, top + 1))
    (hright : EdgeWalk (w + 1, yr) r (q, top))
    (hy : y ≤ top) (hq : 0 ≤ q) (hqx : q < x) (hx : x ≤ w)
    (hlast : last.tail.1 = x)
    (hbelow : ∀ d ∈ l, d.tail.2 ≤ top ∧ d.head.2 ≤ top)
    (hcols : ∀ d ∈ l, d.tail.1 ≤ w + 1)
    (hrightInside : ∀ d ∈ r, 0 ≤ d.tail.1 ∧ 0 ≤ d.head.1 ∧
      d.tail.2 ≤ top ∧ d.head.2 ≤ top) :
    ∃ a ∈ l ++ [last], ∃ b ∈ r,
      a.tail = b.tail ∨ a.tail = b.head ∨ a.head = b.tail ∨ a.head = b.head := by
  obtain ⟨hC, hp, hq'⟩ := topClosure_parities hwalk hy hq hqx hx hlast hbelow hcols
  obtain ⟨a, ha, b, hb, he⟩ := separation hC hright (by rw [hp, hq']; decide)
  rcases List.mem_append.mp ha with ha | ha
  · exact ⟨a, ha, b, hb, he⟩
  · rcases List.mem_append.mp ha with ha | ha
    · have hh := west_endpoints ha
      obtain ⟨_, _, hbt, hbh⟩ := hrightInside b hb
      rcases he with h | h | h | h
      all_goals have he := congrArg Prod.snd h; omega
    · have hh := south_endpoints ha
      obtain ⟨hbt, hbh, _, _⟩ := hrightInside b hb
      rcases he with h | h | h | h
      all_goals have he := congrArg Prod.fst h; omega

end Lorentz.AxialSeed
