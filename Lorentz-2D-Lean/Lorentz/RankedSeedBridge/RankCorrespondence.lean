module

public import Lorentz.RankedSeedBridge.SupportPicker
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RankedSeedBridge

open Classical Function Lorentz.BackwardMoments Lorentz.Geometry Lorentz.LocalCounts Lorentz.Surgery

/-- The test on a terminal trace uses the left and right axial gates. -/
def crossesGates (left right : ℤ) (l : List Dart) : Prop :=
  ∃ first last : Dart, l.head? = some first ∧ l.getLast? = some last ∧
    first.tail.1 < left ∧ right < last.head.1

private theorem dart_horizontal_step_le_one (d : Dart) : d.head.1 ≤ d.tail.1 + 1 := by
  rcases d with ⟨p, d⟩
  cases d <;> simp [Dart.head, Direction.step]

/-- The inequalities at the gates force the exact neighboring boundary
columns because the crossing darts are unit edges. -/
theorem crosses_iff_gates (r : ℕ) (ω : Config) (a : CutStub (square 0 r)) :
    crosses r a.dart (a.trace ω) ↔ crossesGates (-(r : ℤ)) r (a.trace ω) := by
  constructor
  · rintro ⟨hl, d, hd, hr⟩
    exact ⟨a.dart, d, terminal_head?_eq a ω, hd, by omega, by omega⟩
  · rintro ⟨first, last, hf, hl, hleft, hright⟩
    have hf' := Option.some.inj ((terminal_head?_eq a ω).symm.trans hf)
    subst first
    have ha : -(r : ℤ) ≤ a.dart.head.1 := by
      have hh := ((mem_square 0 a.dart.head r).mp a.head_inside).1
      change 0 - (r : ℤ) ≤ a.dart.head.1 at hh
      omega
    have hta := dart_horizontal_step_le_one a.dart
    have hd := Option.some.inj ((last_trace_eq a ω).symm.trans hl)
    have htb : last.tail ∈ square 0 r := hd ▸
      CutStub.iterate_tail_inside a ω (a.exitIndex ω) (a.exitIndex_pos ω) le_rfl
    have htr := ((mem_square 0 last.tail r).mp htb).2.1
    change last.tail.1 ≤ 0 + (r : ℤ) at htr
    have ht := dart_horizontal_step_le_one last
    exact ⟨by omega, last, hl, by omega⟩

theorem crossingStubs_eq_gates (r : ℕ) (ω : Config) :
    crossingStubs r ω = (Finset.univ : Finset (CutStub (square 0 r))).filter
      (fun a => crossesGates (-(r : ℤ)) r (a.trace ω)) := by
  unfold crossingStubs
  exact Finset.filter_congr (fun a _ => crosses_iff_gates r ω a)

/-- The `ofFn` enumeration and sorting the admissible finite indices give
literally the same capped list. -/
theorem rankedList_eq_sorted_indices (u cap : ℕ) (ω : Config) :
    rankedList u cap ω =
      if ((Finset.univ : Finset (CutStub (smallCut u))).filter
          (fun a => crossesGates (-((2 ^ u / 8 : ℕ) : ℤ)) (2 ^ u / 8 : ℕ) (a.trace ω))).card ≤ cap
      then (((Finset.univ : Finset (CutStub (smallCut u))).filter
          (fun a => crossesGates (-((2 ^ u / 8 : ℕ) : ℤ)) (2 ^ u / 8 : ℕ) (a.trace ω))).image
        (Fintype.equivFin (CutStub (smallCut u)))).sort.map
          (Fintype.equivFin (CutStub (smallCut u))).symm
      else [] := by
  classical
  let e := Fintype.equivFin (CutStub (smallCut u))
  let l := (orderedStubs (smallCut u)).filter fun a =>
    decide (crosses (2 ^ u / 8) a.dart (a.trace ω))
  let S : Finset (CutStub (smallCut u)) := crossingStubs (2 ^ u / 8) ω
  let G : Finset (CutStub (smallCut u)) := Finset.univ.filter fun a =>
    crossesGates (-((2 ^ u / 8 : ℕ) : ℤ)) ((2 ^ u / 8 : ℕ) : ℤ) (a.trace ω)
  have hgate : G = S := (crossingStubs_eq_gates (2 ^ u / 8) ω).symm
  change (if l.length ≤ cap then l else []) = if G.card ≤ cap then (G.image e).sort.map e.symm else []
  rw [hgate]
  have hcard : l.length = S.card := cardinal_uncapped u ω
  rw [hcard]
  split
  swap
  · rfl
  · have hsorted : (l.map e).SortedLT := by
      rw [List.sortedLT_iff_pairwise, List.pairwise_map]
      apply List.Pairwise.filter
      unfold orderedStubs
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn, e, Equiv.apply_symm_apply]
      exact hij
    have hsort : l.map e = (S.image e).sort := by
      apply hsorted.eq_of_mem_iff (S.image e).sortedLT_sort
      intro j
      simp only [List.mem_map, Finset.mem_sort, Finset.mem_image]
      have hm (a : CutStub (smallCut u)) : a ∈ l ↔ a ∈ S := by
        simp only [l, List.mem_filter, decide_eq_true_eq, mem_orderedStubs, true_and]
        exact (mem_crossingStubs (2 ^ u / 8) ω a).symm
      simp only [hm]
    have hh := congrArg (List.map e.symm) hsort
    rw [List.map_map] at hh
    have hcomp : e.symm ∘ e = id := funext e.symm_apply_apply
    rwa [hcomp, List.map_id] at hh

theorem centralBond_iff_divider (d : Dart) :
    centralBond d ↔ d.tail.1 ≤ -1 ∧ -1 < d.head.1 := by
  have hh := dart_horizontal_step_le_one d
  unfold centralBond
  omega

/-- The directed central tag is the first rightward crossing of the
half-integer divider at column (-1/2). -/
theorem rankTag_eq_dividerTag (u cap : ℕ) (ω : Config) (i : Fin cap) :
    rankTag u cap ω i = ((rankedList u cap ω)[i.val]?).bind fun a =>
      (a.trace ω).find? fun d => decide (d.tail.1 ≤ -1 ∧ -1 < d.head.1) := by
  unfold rankTag representative
  congr 1
  funext a
  unfold tagOf
  congr 1
  funext d
  by_cases h : centralBond d
  · simp [h, (centralBond_iff_divider d).mp h]
  · have hd : ¬(d.tail.1 ≤ -1 ∧ -1 < d.head.1) := fun hh => h ((centralBond_iff_divider d).mpr hh)
    simp [h, hd]

/-- The physical surgery uses natural ranks so every out-of-range rank is
represented by the same empty lookup. -/
noncomputable def naturalTag (u cap : ℕ) (ω : Config) (rank : ℕ) : Option Dart :=
  ((rankedList u cap ω)[rank]?).bind fun a =>
    (a.trace ω).find? fun d => decide (d.tail.1 ≤ -1 ∧ -1 < d.head.1)

theorem naturalTag_val (u cap : ℕ) (ω : Config) (i : Fin cap) :
    naturalTag u cap ω i.val = rankTag u cap ω i :=
  (rankTag_eq_dividerTag u cap ω i).symm

private theorem naturalTag_lt {u cap : ℕ} {ω : Config} {rank : ℕ} {d : Dart}
    (h : naturalTag u cap ω rank = some d) : rank < (rankedList u cap ω).length := by
  by_contra! hn
  simp [naturalTag, List.getElem?_eq_none hn] at h

theorem supportRanks_image_val (u cap : ℕ) (ω : Config) (l : List Dart) :
    (supportRanks u cap ω l).image Fin.val =
      (Finset.range (rankedList u cap ω).length).filter fun i =>
        ∃ d, naturalTag u cap ω i = some d ∧ d.bond ∈ TraceSegment.support l := by
  classical
  ext rank
  constructor
  · intro hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨d, hd, hmem⟩ := (Finset.mem_filter.mp hi).2
    have htag := (naturalTag_val u cap ω i).trans hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (naturalTag_lt htag), d, htag, hmem⟩
  · intro hr
    obtain ⟨hlen, d, hd, hmem⟩ := Finset.mem_filter.mp hr
    let i : Fin cap := ⟨rank, (Finset.mem_range.mp hlen).trans_le (rankedList_length_le u cap ω)⟩
    have hi : rankTag u cap ω i = some d := (naturalTag_val u cap ω i).symm.trans hd
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, hi, hmem⟩, rfl⟩

/-- Taking the least rank in either index type gives literally the same
chosen representative, including the empty outcome. -/
theorem supportChoice_map_val (u cap : ℕ) (ω : Config) (l : List Dart) :
    (supportChoice u cap ω l).map Fin.val =
      let S := (Finset.range (rankedList u cap ω).length).filter fun i =>
        ∃ d, naturalTag u cap ω i = some d ∧ d.bond ∈ TraceSegment.support l
      if h : S.Nonempty then some (S.min' h) else none := by
  classical
  let F := supportRanks u cap ω l
  let S := (Finset.range (rankedList u cap ω).length).filter fun i =>
    ∃ d, naturalTag u cap ω i = some d ∧ d.bond ∈ TraceSegment.support l
  have hFS : F.image Fin.val = S := supportRanks_image_val u cap ω l
  change (if h : F.Nonempty then some (F.min' h) else none).map Fin.val =
    if h : S.Nonempty then some (S.min' h) else none
  by_cases hf : F.Nonempty
  · have hs : S.Nonempty := hFS ▸ (hf.image _)
    rw [dite_eq_left hf, dite_eq_left hs, Option.map_some]
    apply congrArg some
    apply le_antisymm
    · apply Finset.le_min'
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hFS.symm ▸ hj)
      exact Finset.min'_le F _ hi
    · apply Finset.min'_le
      rw [← hFS]
      exact Finset.mem_image_of_mem _ (Finset.min'_mem F hf)
  · have hs : ¬S.Nonempty := by
      rw [← hFS, Finset.image_nonempty]
      exact hf
    rw [dite_eq_right hf, dite_eq_right hs, Option.map_none]

/-- A canonical orientation of every outer terminal trace has the
same physical support as the supplied orientation. -/
theorem exists_canonical_support {inside : Finset Vertex} (ω : Config) (a : CutStub inside) :
    ∃ b ∈ ArmCollisionSums.terminals inside ω,
      TraceSegment.support (b.trace ω) = TraceSegment.support (a.trace ω) := by
  let e := Fintype.equivFin (CutStub inside)
  by_cases h : e a < e (otherEnd a ω)
  · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  · refine ⟨otherEnd a ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change e (otherEnd a ω) < e (otherEnd (otherEnd a ω) ω)
      rw [otherEnd_otherEnd]
      exact lt_of_le_of_ne (le_of_not_gt h) (fun hh => otherEnd_ne a ω (e.injective hh))
    · exact reverseStub_support a ω

/-- Survival can be tested by either orientation of a tagged outer path. -/
theorem supportSurvives_iff (u v cap : ℕ) (ω : Config) (i : Fin cap) :
    rankSurvives u v cap ω i supportPicker ↔ supportSelected u cap ω i ∧
      ∃ (a : CutStub (outerCut v)) (d : Dart), rankTag u cap ω i = some d ∧
        d.bond ∈ TraceSegment.support (a.trace ω) := by
  constructor
  · rintro ⟨a, _, hs, d, hd, hb⟩
    exact ⟨hs, a, d, hd, hb⟩
  · rintro ⟨hs, a, d, hd, hb⟩
    obtain ⟨b, hb', he⟩ := exists_canonical_support ω a
    exact ⟨b, hb', hs, d, hd, he.symm ▸ hb⟩

/-- Collision can also be tested on either orientation, retaining both
tags on the same physical outer path. -/
theorem supportCollision_iff (u v cap : ℕ) (i j : Fin cap) (ω : Config) :
    ω ∈ rankCollision u v cap i j supportPicker ↔
      supportSelected u cap ω i ∧ supportSelected u cap ω j ∧
      ∃ (a : CutStub (outerCut v)) (d e : Dart),
        rankTag u cap ω i = some d ∧ d.bond ∈ TraceSegment.support (a.trace ω) ∧
        rankTag u cap ω j = some e ∧ e.bond ∈ TraceSegment.support (a.trace ω) := by
  constructor
  · rintro ⟨a, ⟨_, hi, d, hd, hdb⟩, ⟨_, hj, e, he, heb⟩⟩
    exact ⟨hi, hj, a, d, e, hd, hdb, he, heb⟩
  · rintro ⟨hi, hj, a, d, e, hd, hdb, he, heb⟩
    obtain ⟨b, hb, hs⟩ := exists_canonical_support ω a
    exact ⟨b, ⟨hb, hi, d, hd, hs.symm ▸ hdb⟩, ⟨hb, hj, e, he, hs.symm ▸ heb⟩⟩

end Lorentz.RankedSeedBridge
