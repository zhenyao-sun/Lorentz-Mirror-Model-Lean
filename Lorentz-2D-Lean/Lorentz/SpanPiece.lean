module

public import Lorentz.DepthCuts

@[expose] public section

namespace Lorentz.Geometry

open Function
open Lorentz.Surgery

/-- Integer sup distance, taken from the center of a packing box. -/
def supRadius (center x : Vertex) : ℤ :=
  max |x.1 - center.1| |x.2 - center.2|

@[simp] theorem supRadius_self (x : Vertex) : supRadius x x = 0 := by simp [supRadius]

theorem supRadius_le_iff_mem_square (center x : Vertex) (r : ℕ) :
    supRadius center x ≤ r ↔ x ∈ square center r := by
  rw [supRadius, max_le_iff, abs_le, abs_le, mem_square]
  omega

theorem supRadius_step (center : Vertex) (d : Dart) :
    supRadius center d.head ≤ supRadius center d.tail + 1 := by
  have h₁ : (d.head.1 - center.1) = (d.tail.1 - center.1) + d.direction.step.1 := by
    simp [Dart.head]
    ring
  have h₂ : (d.head.2 - center.2) = (d.tail.2 - center.2) + d.direction.step.2 := by
    simp [Dart.head]
    ring
  have hdir₁ : |d.direction.step.1| ≤ 1 := by cases d.direction <;> decide
  have hdir₂ : |d.direction.step.2| ≤ 1 := by cases d.direction <;> decide
  unfold supRadius
  rw [max_le_iff, h₁, h₂]
  exact ⟨(abs_add_le _ _).trans (add_le_add (le_max_left _ _) hdir₁),
    (abs_add_le _ _).trans (add_le_add (le_max_right _ _) hdir₂)⟩

theorem cast_supRadius_le_euclideanDistance (center x : Vertex) :
    (supRadius center x : ℝ) ≤ euclideanDistance (Vertex.toPoint x) (Vertex.toPoint center) := by
  unfold supRadius euclideanDistance Vertex.toPoint
  push_cast
  refine max_le ?_ ?_
  · apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    rw [sq_abs]
    nlinarith [sq_nonneg ((x.2 : ℝ) - center.2)]
  · apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    rw [sq_abs]
    nlinarith [sq_nonneg ((x.1 : ℝ) - center.1)]

theorem dart_point_mem_squarePoints (center : Vertex) (r : ℕ) (d : Dart)
    (ht : d.tail ∈ square center r) (hh : d.head ∈ square center r)
    {t : ℝ} (h : t ∈ Set.Icc 0 1) : d.point t ∈ squarePoints center r := by
  have hc (x : Vertex) (hx : x ∈ square center r) :
      Vertex.toPoint x ∈ squarePoints center r := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_square center x r).mp hx
    simp only [squarePoints, Set.mem_ofPred_eq, Vertex.toPoint]
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, by exact_mod_cast h₃, by exact_mod_cast h₄⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hc d.tail ht
  obtain ⟨h₅, h₆, h₇, h₈⟩ := hc d.head hh
  have ht₀ : 0 ≤ t := h.1
  have ht₁ : 0 ≤ 1 - t := sub_nonneg.mpr h.2
  have hx : (d.point t).1 = (1 - t) * (Vertex.toPoint d.tail).1 + t * (Vertex.toPoint d.head).1 :=
    Axis.coord_dart_point .horizontal d t
  have hy : (d.point t).2 = (1 - t) * (Vertex.toPoint d.tail).2 + t * (Vertex.toPoint d.head).2 :=
    Axis.coord_dart_point .vertical d t
  simp only [squarePoints, Set.mem_ofPred_eq]
  rw [hx, hy]
  constructor
  · nlinarith [mul_nonneg ht₁ (sub_nonneg.mpr h₁), mul_nonneg ht₀ (sub_nonneg.mpr h₅)]
  constructor
  · nlinarith [mul_nonneg ht₁ (sub_nonneg.mpr h₂), mul_nonneg ht₀ (sub_nonneg.mpr h₆)]
  constructor
  · nlinarith [mul_nonneg ht₁ (sub_nonneg.mpr h₃), mul_nonneg ht₀ (sub_nonneg.mpr h₇)]
  · nlinarith [mul_nonneg ht₁ (sub_nonneg.mpr h₄), mul_nonneg ht₀ (sub_nonneg.mpr h₈)]

/-- At its first visit to sup radius r, the initial followed segment
has Euclidean diameter at least r and is contained in the radius-r
square. Bond simplicity is inherited from the supplied longer trace. -/
theorem exists_admissible_square_prefix (ω : Config) (e : Dart) (l : List Dart)
    (hfirst : l.head? = some e) (hf : TraceSegment.follows ω l)
    (hnodup : (l.map Dart.bond).Nodup) (r : ℕ) (hr : 0 < r)
    (hhit : ∃ i ≤ l.length, (r : ℤ) ≤ supRadius e.tail ((successor ω)^[i] e).tail) :
    ∃ piece : List Dart, List.IsPrefix piece l ∧
      TraceSegment.admissible ω (squarePoints e.tail r) r piece := by
  let f (i : ℕ) := supRadius e.tail ((successor ω)^[i] e).tail
  have h : ∃ i, (r : ℤ) ≤ f i := by
    obtain ⟨i, _, hi⟩ := hhit
    exact ⟨i, hi⟩
  let n := firstAtLeast f r h
  have hlen : n ≤ l.length := by
    obtain ⟨i, hi, hh⟩ := hhit
    exact (firstAtLeast_le_of_hit f r h hh).trans hi
  have hn : 0 < n := by
    by_contra! hzero
    have hspec := firstAtLeast_hits f r h
    change (r : ℤ) ≤ f n at hspec
    rw [Nat.eq_zero_of_le_zero hzero] at hspec
    simp [f] at hspec
    omega
  have hexact : f n = r := firstAtLeast_exact f r h (by simp [f]) (fun i ↦ by
    simp only [f, iterate_succ_apply', successor_tail]
    exact supRadius_step _ _)
  have hinside : ∀ i ≤ n, ((successor ω)^[i] e).tail ∈ square e.tail r := by
    intro i hi
    apply (supRadius_le_iff_mem_square _ _ _).mp
    by_cases he : i = n
    · rw [he]
      exact hexact.le
    · exact (lt_before_firstAtLeast f r h (by omega : i < n)).le
  let piece := l.take n
  have hpiece : piece.length = n := by simp [piece, Nat.min_eq_left hlen]
  have hget := follows_getElem_iterate ω e l hfirst hf
  have hgetPiece : ∀ i (hi : i < piece.length), piece[i] = (successor ω)^[i] e := by
    intro i hi
    change (l.take n)[i] = _
    rw [List.getElem_take, hget]
  have hfollow : TraceSegment.follows ω piece := by
    change piece.IsChain _
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [hgetPiece, hgetPiece, iterate_succ_apply']
  refine ⟨piece, List.take_prefix _ _, ?_⟩
  refine ⟨(fun he ↦ by rw [he] at hpiece; simp at hpiece; omega),
    ((List.take_prefix n l).sublist.map _).nodup hnodup, hfollow,
    0, 1, by simp, by simp, ?_, ?_, Vertex.toPoint ((successor ω)^[n] e).tail, ?_,
    Vertex.toPoint e.tail, ?_, ?_⟩
  · intro i
    simp [TraceSegment.lower, TraceSegment.upper]
  · intro p hp
    obtain ⟨i, t, ht, rfl⟩ := hp
    have hil : i.val < n := by simpa [hpiece] using i.isLt
    apply dart_point_mem_squarePoints e.tail r
    · change piece[i.val].tail ∈ square e.tail r
      rw [hgetPiece]
      exact hinside _ hil.le
    · change piece[i.val].head ∈ square e.tail r
      rw [hgetPiece, ← successor_tail, ← iterate_succ_apply' (successor ω) i.val e]
      exact hinside _ hil
    · simpa [TraceSegment.lower, TraceSegment.upper] using ht
  · let i : Fin piece.length := ⟨n - 1, by rw [hpiece]; omega⟩
    refine ⟨i, 1, by simp [TraceSegment.lower, TraceSegment.upper], ?_⟩
    change piece[i.val].point 1 = _
    rw [hgetPiece]
    have hsucc : (n - 1).succ = n := by omega
    change (((successor ω)^[n - 1] e).point 1) = _
    simp only [Dart.point, sub_self, zero_smul, one_smul, zero_add]
    rw [← successor_tail, ← iterate_succ_apply' (successor ω) (n - 1) e, hsucc]
  · let i : Fin piece.length := ⟨0, by simpa [hpiece] using hn⟩
    refine ⟨i, 0, by simp [TraceSegment.lower, TraceSegment.upper], ?_⟩
    change piece[i.val].point 0 = _
    rw [hgetPiece]
    simp [i, Dart.point]
  · have he : (supRadius e.tail ((successor ω)^[n] e).tail : ℝ) = r := by
      exact_mod_cast hexact
    rw [← he]
    exact cast_supRadius_le_euclideanDistance _ _

theorem squarePoints_subset_shift (x c : Vertex) (r s : ℕ)
    (hc : x ∈ square c s) : squarePoints x r ⊆ squarePoints c (r + s) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_square c x s).mp hc
  have h₁' : (c.1 : ℝ) - s ≤ x.1 := by exact_mod_cast h₁
  have h₂' : (x.1 : ℝ) ≤ (c.1 : ℝ) + s := by exact_mod_cast h₂
  have h₃' : (c.2 : ℝ) - s ≤ x.2 := by exact_mod_cast h₃
  have h₄' : (x.2 : ℝ) ≤ (c.2 : ℝ) + s := by exact_mod_cast h₄
  rintro p ⟨hp₁, hp₂, hp₃, hp₄⟩
  change (c.1 : ℝ) - (r + s : ℕ) ≤ p.1 ∧ p.1 ≤ (c.1 : ℝ) + (r + s : ℕ) ∧
    (c.2 : ℝ) - (r + s : ℕ) ≤ p.2 ∧ p.2 ≤ (c.2 : ℝ) + (r + s : ℕ)
  change (x.1 : ℝ) - r ≤ p.1 at hp₁
  change p.1 ≤ (x.1 : ℝ) + r at hp₂
  change (x.2 : ℝ) - r ≤ p.2 at hp₃
  change p.2 ≤ (x.2 : ℝ) + r at hp₄
  push_cast
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem euclideanDistance_lt_four_radius (c : Vertex) (r : ℕ) (hr : 0 < r)
    {p q : Point} (hp : p ∈ squarePoints c r) (hq : q ∈ squarePoints c r) :
    euclideanDistance p q < 4 * (r : ℝ) := by
  change (c.1 : ℝ) - r ≤ p.1 ∧ p.1 ≤ (c.1 : ℝ) + r ∧
    (c.2 : ℝ) - r ≤ p.2 ∧ p.2 ≤ (c.2 : ℝ) + r at hp
  change (c.1 : ℝ) - r ≤ q.1 ∧ q.1 ≤ (c.1 : ℝ) + r ∧
    (c.2 : ℝ) - r ≤ q.2 ∧ q.2 ≤ (c.2 : ℝ) + r at hq
  obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := hp
  obtain ⟨hq₁, hq₂, hq₃, hq₄⟩ := hq
  have hx : (p.1 - q.1)^2 ≤ (2 * (r : ℝ))^2 := sq_le_sq' (by linarith) (by linarith)
  have hy : (p.2 - q.2)^2 ≤ (2 * (r : ℝ))^2 := sq_le_sq' (by linarith) (by linarith)
  unfold euclideanDistance
  apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
  nlinarith [sq_pos_of_pos (Nat.cast_pos.mpr hr : (0 : ℝ) < r)]

/-- A long interval must leave the radius-r square about its first dart,
including when the separated points lie inside its first or last bond. -/
theorem exists_radius_hit_of_span (ω : Config) (e : Dart) (l : List Dart)
    (hfirst : l.head? = some e) (hf : TraceSegment.follows ω l)
    (r : ℕ) (hr : 0 < r) {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    {p q : Point} (hp : p ∈ TraceSegment.trimmedPoints l s t)
    (hq : q ∈ TraceSegment.trimmedPoints l s t)
    (hspan : 4 * (r : ℝ) ≤ euclideanDistance p q) :
    ∃ i ≤ l.length, (r : ℤ) ≤ supRadius e.tail ((successor ω)^[i] e).tail := by
  by_contra! hsmall
  have hinside (i : ℕ) (hi : i ≤ l.length) : ((successor ω)^[i] e).tail ∈ square e.tail r :=
    (supRadius_le_iff_mem_square _ _ _).mp (hsmall i hi).le
  have hget := follows_getElem_iterate ω e l hfirst hf
  have hall : TraceSegment.trimmedPoints l s t ⊆ squarePoints e.tail r := by
    rintro _ ⟨i, u, hu, rfl⟩
    apply dart_point_mem_squarePoints e.tail r
    · change l[i.val].tail ∈ square e.tail r
      rw [hget]
      exact hinside _ i.isLt.le
    · change l[i.val].head ∈ square e.tail r
      rw [hget, ← successor_tail, ← iterate_succ_apply' (successor ω) i.val e]
      exact hinside _ i.isLt
    · exact ⟨(by
          have ho : 0 ≤ TraceSegment.lower s i := by unfold TraceSegment.lower; split; exact hs.1; exact le_rfl
          exact ho.trans hu.1),
        (by
          have ho : TraceSegment.upper t l.length i ≤ 1 := by unfold TraceSegment.upper; split; exact ht.2; exact le_rfl
          exact hu.2.trans ho)⟩
  exact not_lt_of_ge hspan (euclideanDistance_lt_four_radius _ r hr (hall hp) (hall hq))

/-- Deterministic local long-count cover. Assign each oriented terminal start
to a nearby lattice center. A terminal trace of diameter at least 4r gives
a bond interval of diameter at least r contained in the square of radius
r + shift around that center. Each physical path is charged at most twice. -/
theorem longTerminalCount_le_packingCover {ι : Type*} [DecidableEq ι]
    {inside : Finset Vertex} (ω : Config) (starts : Finset (CutStub inside))
    (windows : Finset ι) (home : CutStub inside → ι) (center : ι → Vertex)
    (r shift : ℕ) (hr : 0 < r)
    (hhome : ∀ a ∈ starts, home a ∈ windows)
    (hnear : ∀ a ∈ starts, a.dart.tail ∈ square (center (home a)) shift)
    (hlong : ∀ a ∈ starts, ∃ s t : ℝ, s ∈ Set.Icc 0 1 ∧ t ∈ Set.Icc 0 1 ∧
      ∃ p ∈ TraceSegment.trimmedPoints (a.trace ω) s t,
        ∃ q ∈ TraceSegment.trimmedPoints (a.trace ω) s t,
          4 * (r : ℝ) ≤ euclideanDistance p q) :
    starts.card ≤ 2 * ∑ j ∈ windows,
      packingNumber ω (square (center j) (r + shift + 1)) (squarePoints (center j) (r + shift)) r := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise hhome, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  let group := starts.filter fun a ↦ home a = j
  have hp : ∀ a : group, ∃ l : List Dart, List.IsPrefix l (a.val.trace ω) ∧
      TraceSegment.admissible ω (squarePoints (center j) (r + shift)) r l := by
    intro a
    obtain ⟨ha, haj⟩ := Finset.mem_filter.mp a.property
    obtain ⟨s, t, hs, ht, p, hpm, q, hqm, hdiam⟩ := hlong a ha
    have hf := a.val.trace_follows ω
    have hh := terminal_head?_eq a.val ω
    have hhit := exists_radius_hit_of_span ω a.val.dart (a.val.trace ω) hh hf r hr hs ht hpm hqm hdiam
    obtain ⟨l, hl, hn, hnodup, hfollow, u, v, hu, hv, hnonzero, hinside, x, hx, y, hy, hdist⟩ :=
      exists_admissible_square_prefix ω a.val.dart (a.val.trace ω) hh hf
        (a.val.trace_bond_nodup ω) r hr hhit
    have hshift := squarePoints_subset_shift a.val.dart.tail (center j) r shift
      (by simpa only [haj] using hnear a ha)
    exact ⟨l, hl, hn, hnodup, hfollow, u, v, hu, hv, hnonzero, hinside.trans hshift,
      x, hx, y, hy, hdist⟩
  choose select hprefix hadm using hp
  let piece (a : CutStub inside) := if h : a ∈ group then select ⟨a, h⟩ else []
  have hadm' (a : CutStub inside) (ha : a ∈ group) :
      TraceSegment.admissible ω (squarePoints (center j) (r + shift)) r (piece a) := by
    simpa [piece, ha] using hadm ⟨a, ha⟩
  have hsub (a : CutStub inside) (ha : a ∈ group) (d : Dart) (hd : d ∈ piece a) : d ∈ a.trace ω :=
    (hprefix ⟨a, ha⟩).sublist.subset (by simpa [piece, ha] using hd)
  exact oriented_terminal_count_le_two_mul_packing ω group piece _ _ _ hsub
    (fun a ha d hd ↦ TraceSegment.mem_windowDarts_of_admissible (hadm' a ha) hd) hadm'

end Lorentz.Geometry
