module

public import Lorentz.BackwardMoments.Representatives
public import Lorentz.SpanPiece
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.BackwardMoments

open Function Classical Lorentz.Geometry Lorentz.LocalCounts Lorentz.Surgery

theorem trace_endpoints_in_enlargement (c : Vertex) (r : ℕ)
    (a : CutStub (square c r)) (ω : Config) {d : Dart} (hd : d ∈ a.trace ω) :
    d.tail ∈ square c (r + 1) ∧ d.head ∈ square c (r + 1) := by
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem hd
  rw [a.trace_getElem ω n hn] at he
  subst d
  have hn' : n ≤ a.exitIndex ω := by simpa using hn
  by_cases h : n = 0
  · subst n
    simp only [iterate_zero_apply]
    have hhead := (supRadius_le_iff_mem_square _ _ _).mpr a.head_inside
    have hh := supRadius_step c a.dart.reverse
    rw [Dart.head_reverse] at hh
    change supRadius c a.dart.tail ≤ supRadius c a.dart.head + 1 at hh
    exact ⟨(supRadius_le_iff_mem_square _ _ _).mp (by push_cast; omega),
      square_mono c (Nat.le_succ _) a.head_inside⟩
  · have htail := CutStub.iterate_tail_inside a ω n (Nat.pos_of_ne_zero h) hn'
    have htail' := (supRadius_le_iff_mem_square _ _ _).mpr htail
    have hh := supRadius_step c ((successor ω)^[n] a.dart)
    exact ⟨square_mono c (Nat.le_succ _) htail,
      (supRadius_le_iff_mem_square _ _ _).mp (by push_cast; omega)⟩

theorem trimmedPoints_full_mem {l : List Dart} {d : Dart} (hd : d ∈ l) :
    d.tail.toPoint ∈ TraceSegment.trimmedPoints l 0 1 := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hd
  refine ⟨⟨n, hn⟩, 0, ⟨?_, ?_⟩, ?_⟩
  · simp [TraceSegment.lower]
  · simp [TraceSegment.upper]
  · simp [Dart.point, List.get_eq_getElem]

private theorem tag_trace (u cap : ℕ) (ω : Config) {i : Fin cap} {d : Dart}
    (hd : rankTag u cap ω i = some d) :
    ∃ a : CutStub (smallCut u), d ∈ a.trace ω := by
  unfold rankTag at hd
  cases h : representative u cap ω i with
  | none => simp [h] at hd
  | some a =>
    rw [h] at hd
    exact ⟨a, List.mem_of_find?_eq_some hd⟩

private theorem separation_from_core {r : ℕ} {x y : Vertex}
    (hx : x ∈ square 0 r) (hy : y ∉ square 0 (2 * r)) : (r : ℤ) ≤ supRadius x y := by
  by_contra! hh
  have hyx := (supRadius_le_iff_mem_square _ _ _).mp hh.le
  have h₁ := (mem_square 0 x r).mp hx
  have h₂ := (mem_square x y r).mp hyx
  change 0 - (r : ℤ) ≤ x.1 ∧ x.1 ≤ 0 + (r : ℤ) ∧
    0 - (r : ℤ) ≤ x.2 ∧ x.2 ≤ 0 + (r : ℤ) at h₁
  exact hy ((mem_square _ _ _).mpr (by
    change 0 - ↑(2 * r) ≤ y.1 ∧ y.1 ≤ 0 + ↑(2 * r) ∧
      0 - ↑(2 * r) ≤ y.2 ∧ y.2 ≤ 0 + ↑(2 * r)
    push_cast
    exact ⟨by omega, by omega, by omega, by omega⟩))

/-- Every occupied outer terminal is itself an admissible packing piece.
Its tagged bond is in the inner radius-(2^v) square and its incoming
tail is outside the radius-(2cdot2^v) square. -/
theorem occupied_trace_admissible {u v cap : ℕ} (huv : u ≤ v) {ω : Config}
    {a : CutStub (outerCut v)} {i : Fin cap} {picker : RankPicker}
    (ha : belongs u v cap ω i a picker) :
    TraceSegment.admissible ω (squarePoints 0 (8 * 2 ^ v)) (2 ^ v) (a.trace ω) := by
  obtain ⟨_, _, d, hd, hbond⟩ := ha
  obtain ⟨b, hb⟩ := tag_trace u cap ω hd
  have ⟨hdt, hdh⟩ := trace_endpoints_in_enlargement 0 (2 ^ u / 8) b ω hb
  obtain ⟨e, he, heb⟩ := List.mem_map.mp (List.mem_toFinset.mp hbond)
  let r : ℕ := 2 ^ v
  have hr : 0 < r := by positivity
  have hsu : 2 ^ u / 8 + 1 ≤ r := by
    have hu : 0 < (2 : ℕ) ^ u := by positivity
    exact (show 2 ^ u / 8 + 1 ≤ (2 : ℕ) ^ u by omega).trans
      (Nat.pow_le_pow_right (by decide) huv)
  have hnear : e.tail ∈ square 0 r := by
    rcases (Dart.bond_eq_iff e d).mp heb with hh | hh
    · exact square_mono 0 hsu (hh ▸ hdt)
    · exact square_mono 0 hsu (hh ▸ hdh)
  have hdis : (r : ℝ) ≤ euclideanDistance a.dart.tail.toPoint e.tail.toPoint := by
    have hR := separation_from_core hnear a.tail_outside
    exact (by exact_mod_cast hR :
      (r : ℝ) ≤ (supRadius e.tail a.dart.tail : ℝ)).trans
        (cast_supRadius_le_euclideanDistance _ _)
  refine ⟨by intro h; have hh := congrArg List.length h; simp at hh, a.trace_bond_nodup ω, a.trace_follows ω, 0, 1,
    by simp, by simp, ?_, ?_, a.dart.tail.toPoint,
    trimmedPoints_full_mem (List.mem_of_head? (terminal_head?_eq a ω)), e.tail.toPoint,
    trimmedPoints_full_mem he, ?_⟩
  · intro n
    simp [TraceSegment.lower, TraceSegment.upper]
  · rintro _ ⟨n, t, ht, rfl⟩
    have hh := trace_endpoints_in_enlargement 0 (2 * r) a ω (List.get_mem _ n)
    have hshift : 2 * r + 1 ≤ 8 * r := by omega
    exact dart_point_mem_squarePoints _ _ _ (square_mono 0 hshift hh.1)
      (square_mono 0 hshift hh.2) (by simpa [TraceSegment.lower, TraceSegment.upper] using ht)
  · simpa [r] using hdis

noncomputable def occupiedTerminals (u v cap : ℕ) (ω : Config)
    (picker : RankPicker := infixPicker) : Finset (CutStub (outerCut v)) :=
  Finset.univ.filter (fun a => 0 < multiplicity u v cap ω a picker)

theorem occupiedTerminals_le_packing (u v cap : ℕ) (huv : u ≤ v) (ω : Config)
    (picker : RankPicker := infixPicker) :
    (occupiedTerminals u v cap ω picker).card ≤ scalePacking ω v := by
  classical
  have hw (a : CutStub (outerCut v)) (ha : a ∈ occupiedTerminals u v cap ω picker) :
      ∃ i, belongs u v cap ω i a picker := by
    have h := (Finset.mem_filter.mp ha).2
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  refine terminal_count_le_packing ω (occupiedTerminals u v cap ω picker) (fun a => a.trace ω)
    _ _ _ ?_ (fun _ _ _ hd => hd) ?_ ?_
  · intro a ha b hb _ hr
    obtain ⟨i, hi⟩ := hw a ha
    obtain ⟨j, hj⟩ := hw b hb
    have har := (Finset.mem_filter.mp hi.1).2
    have hbr := (Finset.mem_filter.mp hj.1).2
    change a = otherEnd b ω at hr
    subst a
    rw [otherEnd_otherEnd] at har
    exact lt_asymm har hbr
  · intro a ha d hd
    obtain ⟨i, hi⟩ := hw a ha
    exact TraceSegment.mem_windowDarts_of_admissible (occupied_trace_admissible huv hi) hd
  · intro a ha
    obtain ⟨i, hi⟩ := hw a ha
    exact occupied_trace_admissible huv hi

end Lorentz.BackwardMoments
