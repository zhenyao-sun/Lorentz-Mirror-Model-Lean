module

public import Lorentz.RectangleCapture
public import Lorentz.LocalCounts.TerminalPaths
public import Lorentz.SupportingCycle

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery

/-- A prescribed left-to-right crossing of an axial cut rectangle. -/
def HorizontalTerminalCrossing (left right : ℤ) (l : List Dart) : Prop :=
  ∃ first last : Dart, l.head? = some first ∧ l.getLast? = some last ∧
    first.tail.1 < left ∧ right < last.head.1

/-- The deterministic order used to assign small-square crossing ranks. An
overflow empties the entire list. -/
noncomputable def cappedCrossingList (inside : Finset Vertex)
    (crosses : List Dart → Prop) (cap : ℕ) (ω : Config) : List (CutStub inside) := by
  classical
  let xs := (Finset.univ : Finset (CutStub inside)).filter fun s ↦ crosses (s.trace ω)
  let order := Fintype.equivFin (CutStub inside)
  exact if xs.card ≤ cap then (xs.image order).sort |>.map order.symm else []

theorem cappedCrossingList_length_le (inside : Finset Vertex)
    (crosses : List Dart → Prop) (cap : ℕ) (ω : Config) :
    (cappedCrossingList inside crosses cap ω).length ≤ cap := by
  classical
  dsimp only [cappedCrossingList]
  split
  · simpa only [List.length_map, Finset.length_sort, Finset.card_image_of_injOn
      (Fintype.equivFin (CutStub inside)).injective.injOn] using ‹_ ≤ cap›
  · simp

theorem cappedCrossingList_eq_of_agree (inside : Finset Vertex)
    (crosses : List Dart → Prop) (cap : ℕ) {ω Ω : Config} (h : ∀ x ∈ inside, ω x = Ω x) :
    cappedCrossingList inside crosses cap ω = cappedCrossingList inside crosses cap Ω := by
  classical
  dsimp only [cappedCrossingList]
  have he : (Finset.univ.filter (fun s : CutStub inside ↦ crosses (s.trace ω))) =
      Finset.univ.filter (fun s : CutStub inside ↦ crosses (s.trace Ω)) := by
    apply Finset.filter_congr
    intro s _
    rw [s.trace_eq_of_agree h]
  rw [he]

/-- Tag a ranked crossing by its first directed rightward crossing of the
central half-integer vertical divider. -/
noncomputable def rankedCrossingTag (inside : Finset Vertex) (crosses : List Dart → Prop)
    (cap : ℕ) (central : ℤ) (ω : Config) (rank : ℕ) : Option Dart :=
  ((cappedCrossingList inside crosses cap ω)[rank]?).bind fun s ↦
    (s.trace ω).find? fun d ↦ decide (d.tail.1 ≤ central ∧ central < d.head.1)

theorem rankedCrossingTag_eq_of_agree (inside : Finset Vertex)
    (crosses : List Dart → Prop) (cap : ℕ) (central : ℤ) (rank : ℕ) {ω Ω : Config}
    (h : ∀ x ∈ inside, ω x = Ω x) :
    rankedCrossingTag inside crosses cap central ω rank =
      rankedCrossingTag inside crosses cap central Ω rank := by
  unfold rankedCrossingTag
  rw [cappedCrossingList_eq_of_agree inside crosses cap h]
  congr 1
  funext s
  rw [s.trace_eq_of_agree h]

/-- A switch outside the small cut leaves each tag rank literally unchanged. -/
theorem rankedCrossingTag_switch_outside (inside : Finset Vertex)
    (crosses : List Dart → Prop) (cap : ℕ) (central : ℤ) (rank : ℕ)
    (ω : Config) (site : Vertex) (pairing : Pairing) (hsite : site ∉ inside) :
    rankedCrossingTag inside crosses cap central (switch ω site pairing) rank =
      rankedCrossingTag inside crosses cap central ω rank := by
  apply rankedCrossingTag_eq_of_agree
  intro x hx
  exact switch_eq_of_ne _ _ _ _ (fun he ↦ hsite (he ▸ hx))

/-- An edge walk that goes beyond the divider has a rightward crossing dart. -/
theorem EdgeWalk.exists_right_crossing {u v : Vertex} {l : List Dart}
    (h : EdgeWalk u l v) (x : ℤ) (hu : u.1 ≤ x) (hv : x < v.1) :
    ∃ d ∈ l, d.tail.1 ≤ x ∧ x < d.head.1 := by
  induction h with
  | nil _ => omega
  | @cons d l v hw ih =>
    by_cases hh : x < d.head.1
    · exact ⟨d, by simp, hu, hh⟩
    · obtain ⟨a, ha, h⟩ := ih (le_of_not_gt hh) hv
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem rankedCrossingTag_exists {inside : Finset Vertex}
    (left right : ℤ) (cap : ℕ) (central : ℤ) (ω : Config) (rank : ℕ)
    (hl : left ≤ central) (hr : central ≤ right)
    (hn : rank < (cappedCrossingList inside (HorizontalTerminalCrossing left right) cap ω).length) :
    ∃ d, rankedCrossingTag inside (HorizontalTerminalCrossing left right) cap central ω rank = some d := by
  classical
  let s := (cappedCrossingList inside (HorizontalTerminalCrossing left right) cap ω)[rank]
  have hmem : s ∈ cappedCrossingList inside (HorizontalTerminalCrossing left right) cap ω :=
    List.getElem_mem hn
  have hselected : HorizontalTerminalCrossing left right (s.trace ω) := by
    dsimp only [cappedCrossingList] at hmem
    split at hmem
    · obtain ⟨j, hj, he⟩ := List.mem_map.mp hmem
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hj)
      rw [Equiv.symm_apply_apply] at he
      exact he ▸ (Finset.mem_filter.mp ha).2
    · simp at hmem
  obtain ⟨first, last, hf, hlst, hleft, hright⟩ := hselected
  obtain ⟨d, hd, hcross⟩ := (edgeWalk_of_followed (s.trace_follows ω) hf hlst).exists_right_crossing
    central (hleft.le.trans hl) (hr.trans_lt hright)
  unfold rankedCrossingTag
  rw [List.getElem?_eq_getElem hn]
  change ∃ a, (s.trace ω).find? _ = some a
  cases he : (s.trace ω).find? (fun d ↦ decide (d.tail.1 ≤ central ∧ central < d.head.1)) with
  | none =>
    have h := List.find?_eq_none.mp he d hd
    simp [hcross] at h
  | some a => exact ⟨a, rfl⟩

/-- Small-square ranks whose tagged bond lies on a specified middle trace. -/
noncomputable def ranksOnMiddle {inside : Finset Vertex} (crosses : List Dart → Prop)
    (cap : ℕ) (central : ℤ) (ω : Config) (l : List Dart) : Finset ℕ := by
  classical
  exact (Finset.range (cappedCrossingList inside crosses cap ω).length).filter fun i ↦
    ∃ d, rankedCrossingTag inside crosses cap central ω i = some d ∧ d.bond ∈ TraceSegment.support l

/-- Each middle path contributes at most one representative rank. -/
noncomputable def middleRepresentative {inside : Finset Vertex} (crosses : List Dart → Prop)
    (cap : ℕ) (central : ℤ) (ω : Config) (l : List Dart) : Option ℕ := by
  classical
  let choices := ranksOnMiddle (inside := inside) crosses cap central ω l
  exact if h : choices.Nonempty then some (choices.min' h) else none

theorem middleRepresentative_mem {inside : Finset Vertex} (crosses : List Dart → Prop)
    (cap : ℕ) (central : ℤ) (ω : Config) (l : List Dart) (i : ℕ)
    (h : middleRepresentative (inside := inside) crosses cap central ω l = some i) :
    i ∈ ranksOnMiddle (inside := inside) crosses cap central ω l := by
  classical
  dsimp only [middleRepresentative] at h
  split at h
  · rw [← Option.some.inj h]
    exact Finset.min'_mem _ _
  · simp at h

theorem middleRepresentative_ne_of_disjoint {inside : Finset Vertex} (crosses : List Dart → Prop)
    (cap : ℕ) (central : ℤ) (ω : Config) (l r : List Dart) (i j : ℕ)
    (hi : middleRepresentative (inside := inside) crosses cap central ω l = some i)
    (hj : middleRepresentative (inside := inside) crosses cap central ω r = some j)
    (hdis : Disjoint (TraceSegment.support l) (TraceSegment.support r)) : i ≠ j := by
  classical
  intro he
  subst j
  obtain ⟨d, hd, hld⟩ := (Finset.mem_filter.mp (middleRepresentative_mem crosses cap central ω l i hi)).2
  obtain ⟨e, he, hre⟩ := (Finset.mem_filter.mp (middleRepresentative_mem crosses cap central ω r i hj)).2
  have hh := Option.some.inj (hd.symm.trans he)
  exact Finset.disjoint_left.mp hdis hld (hh.symm ▸ hre)

/-- The set J consists of the chosen small rank from each eligible middle
crossing, with empty outcome when a trace has no accepted small rank. -/
noncomputable def representativeRanks {inside middle : Finset Vertex}
    (smallTest middleTest : List Dart → Prop) (cap : ℕ) (central : ℤ) (ω : Config) : Finset ℕ := by
  classical
  exact ((Finset.univ : Finset (CutStub middle)).filter fun s ↦ middleTest (s.trace ω)).biUnion
    fun s ↦ (middleRepresentative (inside := inside) smallTest cap central ω (s.trace ω)).toFinset

theorem mem_representativeRanks {inside middle : Finset Vertex}
    (smallTest middleTest : List Dart → Prop) (cap : ℕ) (central : ℤ) (ω : Config) (i : ℕ) :
    i ∈ representativeRanks (inside := inside) (middle := middle) smallTest middleTest cap central ω ↔
      ∃ s : CutStub middle, middleTest (s.trace ω) ∧
        middleRepresentative (inside := inside) smallTest cap central ω (s.trace ω) = some i := by
  classical
  simp only [representativeRanks, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Option.mem_toFinset, Option.mem_def]

/-- Outer terminal starts for a rank are the two orientations of the
physical path containing its tagged bond, or the empty set for a lost rank. -/
noncomputable def outerStartsForRank (outer small : Finset Vertex)
    (smallTest : List Dart → Prop) (cap : ℕ) (central : ℤ) (ω : Config) (rank : ℕ) :
    Finset (CutStub outer) :=
  match rankedCrossingTag small smallTest cap central ω rank with
  | none => ∅
  | some tag => terminalStartsThroughTag outer ω tag

theorem outerStartsForRank_card_le (outer small : Finset Vertex)
    (smallTest : List Dart → Prop) (cap : ℕ) (central : ℤ) (ω : Config) (rank : ℕ) :
    (outerStartsForRank outer small smallTest cap central ω rank).card ≤ 2 := by
  unfold outerStartsForRank
  split
  · simp
  · exact terminalStartsThroughTag_card_le _ _ _


theorem mem_outerStartsForRank_iff {outer small : Finset Vertex}
    (smallTest : List Dart → Prop) (cap : ℕ) (central : ℤ) (ω : Config) (rank : ℕ)
    (s : CutStub outer) :
    s ∈ outerStartsForRank outer small smallTest cap central ω rank ↔
      ∃ tag, rankedCrossingTag small smallTest cap central ω rank = some tag ∧
        ∃ d ∈ s.trace ω, d.bond = tag.bond := by
  classical
  unfold outerStartsForRank
  cases h : rankedCrossingTag small smallTest cap central ω rank with
  | none => simp
  | some tag => simp [terminalStartsThroughTag]

theorem representativeRanks_has_tag {inside middle : Finset Vertex}
    (smallTest middleTest : List Dart → Prop) (cap : ℕ) (central : ℤ) (ω : Config) {i : ℕ}
    (hi : i ∈ representativeRanks (inside := inside) (middle := middle) smallTest middleTest cap central ω) :
    ∃ tag, rankedCrossingTag inside smallTest cap central ω i = some tag := by
  classical
  obtain ⟨s, _, hs⟩ := (mem_representativeRanks smallTest middleTest cap central ω i).mp hi
  have hm := middleRepresentative_mem smallTest cap central ω (s.trace ω) i hs
  obtain ⟨tag, ht, _⟩ := (Finset.mem_filter.mp hm).2
  exact ⟨tag, ht⟩

end Lorentz.Geometry
