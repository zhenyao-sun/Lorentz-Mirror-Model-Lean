module

public import Lorentz.ArmCollisionSums.Terminal
public import Lorentz.RectangleCapture
public import Lorentz.LocalCounts.WindowCounts
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.BackwardMoments

open Classical Function Lorentz.Geometry Lorentz.Surgery Lorentz.LocalCounts

def smallCut (u : ℕ) := square 0 (2 ^ u / 8)
def middleCut (u : ℕ) := square 0 (2 ^ u)
def outerCut (v : ℕ) := square 0 (2 * 2 ^ v)

/-- The left-to-right orientation of a terminal crossing of a centered square. -/
def crosses (r : ℕ) (start : Dart) (l : List Dart) : Prop :=
  start.tail.1 = -(r : ℤ) - 1 ∧ ∃ e ∈ l.getLast?, e.head.1 = (r : ℤ) + 1

def centralBond (d : Dart) : Prop := d.tail.1 = -1 ∧ d.head.1 = 0

/-- The ordering is fixed on the finite set of stubs before reading the field. -/
noncomputable def orderedStubs (inside : Finset Vertex) : List (CutStub inside) :=
  List.ofFn (Fintype.equivFin (CutStub inside)).symm

theorem orderedStubs_nodup (inside : Finset Vertex) : (orderedStubs inside).Nodup := by
  unfold orderedStubs
  rw [List.nodup_ofFn]
  exact (Fintype.equivFin (CutStub inside)).symm.injective

/-- The list is emptied on overflow, so every possible rank lies in `Fin cap`. -/
noncomputable def rankedList (u cap : ℕ) (ω : Config) : List (CutStub (smallCut u)) :=
  let l := (orderedStubs (smallCut u)).filter (fun a => decide (crosses (2 ^ u / 8) a.dart (a.trace ω)))
  if l.length ≤ cap then l else []

noncomputable def representative (u cap : ℕ) (ω : Config) (i : Fin cap) :
    Option (CutStub (smallCut u)) :=
  (rankedList u cap ω)[i.val]?

noncomputable def tagOf (ω : Config) {inside : Finset Vertex} (a : CutStub inside) : Option Dart :=
  (a.trace ω).find? (fun d => decide (centralBond d))

noncomputable def rankTag (u cap : ℕ) (ω : Config) (i : Fin cap) : Option Dart :=
  (representative u cap ω i).bind (tagOf ω)

/-- The central tag exists on every left-to-right crossing, even at the smallest cuts. -/
theorem tagOf_exists {r : ℕ} (ω : Config) (a : CutStub (square 0 r))
    (ha : crosses r a.dart (a.trace ω)) : ∃ d, tagOf ω a = some d := by
  let f := depthProfile .horizontal ω a.dart
  obtain ⟨e, he, hx⟩ := ha.2
  have endEq : e = (successor ω)^[a.exitIndex ω] a.dart := by
    have hh := a.trace_getElem ω (a.exitIndex ω) (by simp)
    symm
    rwa [List.getLast?_eq_getElem?, CutStub.trace_length, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by simp), Option.mem_def, Option.some.injEq, hh] at he
  have hhit : 0 ≤ f (a.exitIndex ω + 1) := by
    change 0 ≤ ((successor ω)^[a.exitIndex ω + 1] a.dart).tail.1
    rw [iterate_succ_apply', successor_tail, ← endEq, hx]
    omega
  let hex : ∃ n, 0 ≤ f n := ⟨_, hhit⟩
  let n := firstAtLeast f 0 hex
  have hn := firstAtLeast_le_of_hit f 0 hex hhit
  have hzero : f 0 < 0 := by
    change a.dart.tail.1 < 0
    rw [ha.1]
    omega
  have hpos : 0 < n := by
    have hh := firstAtLeast_hits f 0 hex
    change 0 ≤ f n at hh
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hh
    omega
  have hprev : f (n - 1) < 0 := lt_before_firstAtLeast f 0 hex (by omega)
  have hstep := depthProfile_step_le .horizontal ω a.dart (n - 1)
  change f (n - 1 + 1) ≤ f (n - 1) + 1 at hstep
  have hadd : n - 1 + 1 = n := by omega
  rw [hadd] at hstep
  have hnow := firstAtLeast_hits f 0 hex
  change 0 ≤ f n at hnow
  have hd₁ : f (n - 1) = -1 := by omega
  have hd₂ : f n = 0 := by omega
  let d := (successor ω)^[n - 1] a.dart
  have hd : d ∈ a.trace ω := by
    have hi : n - 1 < (a.trace ω).length := by
      rw [CutStub.trace_length]
      change n ≤ a.exitIndex ω + 1 at hn
      omega
    dsimp [d]
    rw [← a.trace_getElem ω (n - 1) hi]
    exact List.getElem_mem hi
  have htag : centralBond d := by
    refine ⟨hd₁, ?_⟩
    rw [← successor_tail ω d]
    rw [show successor ω d = (successor ω)^[n - 1 + 1] a.dart by rw [iterate_succ_apply']]
    change f (n - 1 + 1) = 0
    rwa [hadd]
  cases h : tagOf ω a with
  | some e => exact ⟨e, rfl⟩
  | none =>
    have hh := List.find?_eq_none.mp h d hd
    simp [htag] at hh

theorem representative_crosses {u cap : ℕ} {ω : Config} {i : Fin cap}
    {a : CutStub (smallCut u)} (ha : representative u cap ω i = some a) :
    crosses (2 ^ u / 8) a.dart (a.trace ω) := by
  have hm := List.mem_of_getElem? ha
  dsimp only [rankedList] at hm
  split at hm
  · simpa using (List.mem_filter.mp hm).2
  · simp at hm

theorem rankedList_nodup (u cap : ℕ) (ω : Config) : (rankedList u cap ω).Nodup := by
  dsimp only [rankedList]
  split
  · exact (orderedStubs_nodup _).filter _
  · exact List.nodup_nil

theorem representative_rank_unique {u cap : ℕ} {ω : Config} {i j : Fin cap}
    {a : CutStub (smallCut u)} (hi : representative u cap ω i = some a)
    (hj : representative u cap ω j = some a) : i = j := by
  have hlen : i.val < (rankedList u cap ω).length := by
    by_contra! h
    change (rankedList u cap ω)[i.val]? = some a at hi
    rw [List.getElem?_eq_none h] at hi
    contradiction
  apply Fin.ext
  exact ((rankedList_nodup u cap ω).getElem?_inj hlen).mp (hi.trans hj.symm)

theorem rankTag_exists_of_representative {u cap : ℕ} {ω : Config} {i : Fin cap}
    {a : CutStub (smallCut u)} (ha : representative u cap ω i = some a) :
    ∃ d, rankTag u cap ω i = some d := by
  obtain ⟨d, hd⟩ := tagOf_exists (r := 2 ^ u / 8) ω a (representative_crosses ha)
  refine ⟨d, ?_⟩
  unfold rankTag
  rw [ha]
  exact hd

/-- The middle-square seed is a left-to-right terminal crossing in the central strip. -/
def stripCrosses (u : ℕ) (ω : Config) (a : CutStub (middleCut u)) : Prop :=
  crosses (2 ^ u) a.dart (a.trace ω) ∧
    ∀ d ∈ a.trace ω, |d.tail.2| ≤ ((2 ^ u / 32 : ℕ) : ℤ) ∧
      |d.head.2| ≤ ((2 ^ u / 32 : ℕ) : ℤ)

/-- Choose the first actual small-square subcrossing of a middle crossing. -/
noncomputable def chosenSmall (u cap : ℕ) (ω : Config) (m : CutStub (middleCut u)) :
    Option (CutStub (smallCut u)) :=
  (rankedList u cap ω).find? (fun a => decide ((a.trace ω).IsInfix (m.trace ω)))

/-- The set J records the chosen ranks of the middle-square strip crossings. -/
def selected (u cap : ℕ) (ω : Config) (i : Fin cap) : Prop :=
  ∃ (a : CutStub (smallCut u)) (m : CutStub (middleCut u)),
    representative u cap ω i = some a ∧ stripCrosses u ω m ∧ chosenSmall u cap ω m = some a

/-- The ranked list and tag are unchanged by switches outside the small square. -/
theorem rankedList_congr {u cap : ℕ} {ω ω' : Config}
    (h : ∀ x ∈ smallCut u, ω x = ω' x) : rankedList u cap ω = rankedList u cap ω' := by
  simp only [rankedList, CutStub.trace_eq_of_agree _ h]

theorem rankTag_congr {u cap : ℕ} {ω ω' : Config} (i : Fin cap)
    (h : ∀ x ∈ smallCut u, ω x = ω' x) : rankTag u cap ω i = rankTag u cap ω' i := by
  have ht : (tagOf (inside := smallCut u) ω) = tagOf ω' := by
    funext a
    unfold tagOf
    rw [a.trace_eq_of_agree h]
  simp only [rankTag, representative, rankedList_congr h, ht]

theorem selected_congr {u cap : ℕ} {ω ω' : Config} (i : Fin cap)
    (hs : ∀ x ∈ smallCut u, ω x = ω' x) (hm : ∀ x ∈ middleCut u, ω x = ω' x) :
    selected u cap ω i ↔ selected u cap ω' i := by
  simp only [selected, representative, stripCrosses, chosenSmall, rankedList_congr hs,
    CutStub.trace_eq_of_agree _ hs, CutStub.trace_eq_of_agree _ hm]

/-- A choice of ranks on middle paths, with the small list and physical
tag shared by every picker. Its selection depends only on the two inner cuts. -/
structure RankPicker where
  selects : (u cap : ℕ) → Config → Fin cap → Prop
  congr : ∀ {u cap : ℕ} {ω ω' : Config} (i : Fin cap),
    (∀ x ∈ smallCut u, ω x = ω' x) →
    (∀ x ∈ middleCut u, ω x = ω' x) →
    (selects u cap ω i ↔ selects u cap ω' i)

def infixPicker : RankPicker := ⟨selected, @selected_congr⟩

noncomputable def selectedRanks (u cap : ℕ) (ω : Config)
    (picker : RankPicker := infixPicker) : Finset (Fin cap) :=
  Finset.univ.filter (picker.selects u cap ω)

theorem selected_hasTag {u cap : ℕ} {ω : Config} {i : Fin cap} (hi : selected u cap ω i) :
    ∃ d, rankTag u cap ω i = some d := by
  obtain ⟨_, _, ha, _, _⟩ := hi
  exact rankTag_exists_of_representative ha

theorem chosenSmall_infix {u cap : ℕ} {ω : Config} {m : CutStub (middleCut u)}
    {a : CutStub (smallCut u)} (ha : chosenSmall u cap ω m = some a) :
    (a.trace ω).IsInfix (m.trace ω) := by
  simpa only [decide_eq_true_eq] using List.find?_some ha

/-- A represented rank belongs to a unique middle trace, because its
oriented small subcrossing contains the initial dart of its small trace. -/
theorem selected_middle_unique {u cap : ℕ} {ω : Config}
    {m n : CutStub (middleCut u)} {a : CutStub (smallCut u)}
    (hm : chosenSmall u cap ω m = some a) (hn : chosenSmall u cap ω n = some a) :
    m = n := by
  have hmem : a.dart ∈ a.trace ω := by
    exact List.mem_of_head? (terminal_head?_eq a ω)
  exact eq_stub_of_shared_dart ω m n a.dart ((chosenSmall_infix hm).mem hmem)
    ((chosenSmall_infix hn).mem hmem)

theorem rankedList_length_le (u cap : ℕ) (ω : Config) : (rankedList u cap ω).length ≤ cap := by
  dsimp only [rankedList]
  split
  · assumption
  · simp

/-- Middle crossings whose deterministic choice is present in the capped list. -/
noncomputable def representedMiddle (u cap : ℕ) (ω : Config) : Finset (CutStub (middleCut u)) :=
  Finset.univ.filter (fun m => stripCrosses u ω m ∧ (chosenSmall u cap ω m).isSome)

/-- Exactly one rank is counted for each represented middle crossing. -/
theorem selectedRanks_card_eq_middle_card (u cap : ℕ) (ω : Config) :
    (selectedRanks u cap ω).card = (representedMiddle u cap ω).card := by
  classical
  have hc (i : Fin cap) (hi : i ∈ selectedRanks u cap ω) :
      ∃ (m : CutStub (middleCut u)) (a : CutStub (smallCut u)),
        representative u cap ω i = some a ∧ stripCrosses u ω m ∧ chosenSmall u cap ω m = some a := by
    obtain ⟨a, m, ha, hm, hrep⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨m, a, ha, hm, hrep⟩
  choose m a ha hm hrep using hc
  refine Finset.card_bij m (fun i hi => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hm i hi, by simp [hrep i hi]⟩) ?_ ?_
  · intro i hi j hj he
    have h := Option.some.inj ((hrep i hi).symm.trans (he ▸ hrep j hj))
    exact representative_rank_unique (ha i hi) (h.symm ▸ ha j hj)
  · intro m₀ hm₀
    have hh := (Finset.mem_filter.mp hm₀).2
    obtain ⟨a₀, hsel⟩ := Option.isSome_iff_exists.mp hh.2
    have hmem := List.mem_of_find?_eq_some hsel
    obtain ⟨n, hn, hna⟩ := List.getElem_of_mem hmem
    let i : Fin cap := ⟨n, hn.trans_le (rankedList_length_le u cap ω)⟩
    have hi : representative u cap ω i = some a₀ := by
      unfold representative
      rw [List.getElem?_eq_getElem hn, hna]
    have hi' : i ∈ selectedRanks u cap ω :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₀, m₀, hi, hh.1, hsel⟩
    have he := Option.some.inj ((ha i hi').symm.trans hi)
    exact ⟨i, hi', selected_middle_unique (he ▸ hrep i hi') hsel⟩

/-- A rank survives exactly when its physical tag is on an outer terminal path. -/
def belongs (u v cap : ℕ) (ω : Config) (i : Fin cap) (a : CutStub (outerCut v))
    (picker : RankPicker := infixPicker) : Prop :=
  a ∈ ArmCollisionSums.terminals (outerCut v) ω ∧ picker.selects u cap ω i ∧
    ∃ d, rankTag u cap ω i = some d ∧ d.bond ∈ TraceSegment.support (a.trace ω)

def rankSurvives (u v cap : ℕ) (ω : Config) (i : Fin cap)
    (picker : RankPicker := infixPicker) : Prop :=
  ∃ a : CutStub (outerCut v), belongs u v cap ω i a picker

def rankLoss (u v cap : ℕ) (i : Fin cap)
    (picker : RankPicker := infixPicker) : Set Config :=
  {ω | picker.selects u cap ω i ∧ ¬rankSurvives u v cap ω i picker}

def rankCollision (u v cap : ℕ) (i j : Fin cap)
    (picker : RankPicker := infixPicker) : Set Config :=
  {ω | ∃ a : CutStub (outerCut v), belongs u v cap ω i a picker ∧ belongs u v cap ω j a picker}

noncomputable def survivors (u v cap : ℕ) (ω : Config)
    (picker : RankPicker := infixPicker) : Finset (Fin cap) :=
  Finset.univ.filter (fun i => rankSurvives u v cap ω i picker)

/-- The multiplicity N(P) counts selected representatives with a tag on P. -/
noncomputable def multiplicity (u v cap : ℕ) (ω : Config) (a : CutStub (outerCut v))
    (picker : RankPicker := infixPicker) : ℕ :=
  (Finset.univ.filter fun i => belongs u v cap ω i a picker).card

theorem belongs_unique {u v cap : ℕ} {ω : Config} {i : Fin cap}
    {a b : CutStub (outerCut v)} {picker : RankPicker} (ha : belongs u v cap ω i a picker)
    (hb : belongs u v cap ω i b picker) : a = b := by
  obtain ⟨ha, _, d, hd, hda⟩ := ha
  obtain ⟨hb, _, e, he, heb⟩ := hb
  have heq := Option.some.inj (he.symm.trans hd)
  subst e
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  by_contra hne
  have hnrev : a ≠ reverseStub b ω := by
    intro h
    have hr : reverseStub b ω = otherEnd b ω := rfl
    rw [hr] at h
    subst a
    rw [otherEnd_otherEnd] at ha'
    exact (lt_asymm ha' hb')
  exact Finset.disjoint_left.mp (terminalSupports_disjoint ω a b hne hnrev) hda heb

end Lorentz.BackwardMoments
