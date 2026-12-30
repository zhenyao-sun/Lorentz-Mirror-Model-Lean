module

public import Lorentz.RankedSeedBridge.CrossingCounts
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RankedSeedBridge

open Classical Function Lorentz.BackwardMoments Lorentz.Geometry Lorentz.Surgery

/-- The ranks whose tagged physical bond lies on the given middle terminal path. -/
noncomputable def supportRanks (u cap : ℕ) (ω : Config) (l : List Dart) : Finset (Fin cap) :=
  Finset.univ.filter fun i =>
    ∃ d, rankTag u cap ω i = some d ∧ d.bond ∈ TraceSegment.support l

/-- The smallest rank on the middle path, using physical bond membership. -/
noncomputable def supportChoice (u cap : ℕ) (ω : Config) (l : List Dart) : Option (Fin cap) :=
  if h : (supportRanks u cap ω l).Nonempty then some ((supportRanks u cap ω l).min' h) else none

theorem supportChoice_mem {u cap : ℕ} {ω : Config} {l : List Dart} {i : Fin cap}
    (h : supportChoice u cap ω l = some i) : i ∈ supportRanks u cap ω l := by
  unfold supportChoice at h
  split at h
  · rw [← Option.some.inj h]
    exact Finset.min'_mem _ _
  · simp at h

def supportSelected (u cap : ℕ) (ω : Config) (i : Fin cap) : Prop :=
  ∃ a : CutStub (middleCut u), stripCrosses u ω a ∧ supportChoice u cap ω (a.trace ω) = some i

theorem supportSelected_congr {u cap : ℕ} {ω ω' : Config} (i : Fin cap)
    (hs : ∀ x ∈ smallCut u, ω x = ω' x) (hm : ∀ x ∈ middleCut u, ω x = ω' x) :
    supportSelected u cap ω i ↔ supportSelected u cap ω' i := by
  have hchoices (l : List Dart) : supportChoice u cap ω l = supportChoice u cap ω' l := by
    have hranks : supportRanks u cap ω l = supportRanks u cap ω' l := by
      unfold supportRanks
      exact Finset.filter_congr (fun j _ => by simp only [rankTag_congr j hs])
    unfold supportChoice
    rw [hranks]
  simp only [supportSelected, stripCrosses, CutStub.trace_eq_of_agree _ hm, hchoices]

def supportPicker : RankPicker := ⟨supportSelected, @supportSelected_congr⟩

theorem mem_orderedStubs {inside : Finset Vertex} (a : CutStub inside) :
    a ∈ orderedStubs inside := List.mem_ofFn.mpr ⟨_, (Fintype.equivFin (CutStub inside)).symm_apply_apply a⟩

theorem cardinal_uncapped (u : ℕ) (ω : Config) :
    ((orderedStubs (smallCut u)).filter fun a =>
      decide (crosses (2 ^ u / 8) a.dart (a.trace ω))).length =
        (crossingStubs (2 ^ u / 8) ω).card := by
  let l := (orderedStubs (smallCut u)).filter fun a =>
    decide (crosses (2 ^ u / 8) a.dart (a.trace ω))
  have hl : l.Nodup := (orderedStubs_nodup _).filter _
  have he : l.toFinset = crossingStubs (2 ^ u / 8) ω := by
    ext a
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_orderedStubs, true_and]
    exact (mem_crossingStubs (2 ^ u / 8) ω a).symm
  exact (List.toFinset_card_of_nodup hl).symm.trans (congrArg Finset.card he)

theorem representative_exists_of_crossing {u cap : ℕ} {ω : Config} {a : CutStub (smallCut u)}
    (ha : crosses (2 ^ u / 8) a.dart (a.trace ω))
    (hcap : (crossingStubs (2 ^ u / 8) ω).card ≤ cap) :
    ∃ i : Fin cap, representative u cap ω i = some a := by
  let l := (orderedStubs (smallCut u)).filter fun a =>
    decide (crosses (2 ^ u / 8) a.dart (a.trace ω))
  have hlen : l.length ≤ cap := by rw [cardinal_uncapped u ω]; exact hcap
  have hm : a ∈ l := List.mem_filter.mpr ⟨mem_orderedStubs a, decide_eq_true ha⟩
  obtain ⟨n, hn, hna⟩ := List.getElem_of_mem hm
  refine ⟨⟨n, hn.trans_le hlen⟩, ?_⟩
  have he : rankedList u cap ω = l := ite_eq_left hlen
  unfold representative
  rw [he, List.getElem?_eq_getElem hn, hna]

private theorem cast_trace {inside inside' : Finset Vertex} (h : inside = inside')
    (a : CutStub inside) (ω : Config) :
    (cast (congrArg CutStub h) a).trace ω = a.trace ω := by
  subst inside'
  rfl

private theorem cast_dart {inside inside' : Finset Vertex} (h : inside = inside')
    (a : CutStub inside) : (cast (congrArg CutStub h) a).dart = a.dart := by
  subst inside'
  rfl

/-- The existing rectangle capture gives a contiguous small crossing of
each middle crossing confined to the central strip. -/
theorem small_infix_of_stripCrosses {u : ℕ} {ω : Config} {m : CutStub (middleCut u)}
    (hm : stripCrosses u ω m) :
    ∃ a : CutStub (smallCut u),
      crosses (2 ^ u / 8) a.dart (a.trace ω) ∧ (a.trace ω).IsInfix (m.trace ω) := by
  let r : ℤ := ((2 ^ u / 8 : ℕ) : ℤ)
  let R : ℤ := ((2 ^ u : ℕ) : ℤ)
  let l := m.trace ω
  have hr : 0 ≤ r := by positivity
  have hrR : r ≤ R := by
    dsimp [r, R]
    exact_mod_cast (Nat.div_le_self (2^u) 8)
  have hstrip : ((2^u / 32 : ℕ) : ℤ) ≤ r := by
    dsimp [r]
    exact_mod_cast (show (2^u : ℕ) / 32 ≤ 2^u / 8 by omega)
  have hlen : l.length = m.exitIndex ω + 1 := m.trace_length ω
  obtain ⟨e, he, hx⟩ := hm.1.2
  have heq : ((successor ω)^[m.exitIndex ω] m.dart) = e := by
    rw [last_trace_eq m ω, Option.mem_def, Option.some.injEq] at he
    exact he
  have hlast : ((successor ω)^[l.length] m.dart).tail = e.head := by
    rw [hlen, iterate_succ_apply', successor_tail, heq]
  have hleft : m.dart.tail.1 < -r := by
    have h := hm.1.1
    change m.dart.tail.1 = -R - 1 at h
    omega
  have hright : r < ((successor ω)^[l.length] m.dart).tail.1 := by
    rw [hlast]
    change e.head.1 = R + 1 at hx
    omega
  have hheight (i : ℕ) (hi : i ≤ l.length) :
      -r ≤ ((successor ω)^[i] m.dart).tail.2 ∧ ((successor ω)^[i] m.dart).tail.2 ≤ r := by
    by_cases hh : i = l.length
    · rw [hh, hlast]
      have hem : e ∈ m.trace ω := List.mem_of_getLast? he
      exact abs_le.mp ((hm.2 e hem).2.trans hstrip)
    · have hn : i < l.length := lt_of_le_of_ne hi hh
      rw [← m.trace_getElem ω i hn]
      exact abs_le.mp ((hm.2 _ (List.getElem_mem hn)).1.trans hstrip)
  obtain ⟨a, i, j, _, hj, htrace, hlt, _, hright'⟩ :=
    terminal_crossing_of_horizontal_span ω m.dart l (terminal_head?_eq m ω)
      (m.trace_follows ω) (-r) r (-r) r (by omega) hleft hright hheight
  have hcut : axialRectangle (-r) r (-r) r = smallCut u := by
    simp [axialRectangle, smallCut, square, r]
  refine ⟨cast (congrArg CutStub hcut) a, ?_, ?_⟩
  · rw [cast_dart hcut a, cast_trace hcut a ω]
    exact ⟨hlt, _, by rw [last_trace_eq]; rfl, hright'⟩
  · rw [cast_trace hcut a ω, htrace]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem supportChoice_some_of_strip {u cap : ℕ} {ω : Config} {m : CutStub (middleCut u)}
    (hm : stripCrosses u ω m) (hcap : (crossingStubs (2 ^ u / 8) ω).card ≤ cap) :
    ∃ i, supportChoice u cap ω (m.trace ω) = some i := by
  obtain ⟨a, ha, hinfix⟩ := small_infix_of_stripCrosses hm
  obtain ⟨i, hi⟩ := representative_exists_of_crossing ha hcap
  obtain ⟨d, hd⟩ := rankTag_exists_of_representative hi
  have htag : tagOf ω a = some d := by
    unfold rankTag at hd
    rw [hi] at hd
    exact hd
  have hmem := hinfix.mem (List.mem_of_find?_eq_some htag)
  have hex : (supportRanks u cap ω (m.trace ω)).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, hd,
      List.mem_toFinset.mpr (List.mem_map_of_mem hmem)⟩⟩
  exact ⟨_, dite_eq_left hex⟩

theorem selectedCount_support_of_no_overflow (u cap : ℕ) (ω : Config)
    (hcap : (crossingStubs (2 ^ u / 8) ω).card ≤ cap) :
    stripCount u ω = selectedCount u cap ω supportPicker := by
  classical
  unfold stripCount selectedCount
  congr 1
  have hex (m : CutStub (middleCut u)) (hm : m ∈ stripStubs u ω) :
      ∃ i, supportChoice u cap ω (m.trace ω) = some i :=
    supportChoice_some_of_strip ((mem_stripStubs u ω m).mp hm) hcap
  choose i hi using hex
  refine Finset.card_bij i (fun m hm => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, m, (mem_stripStubs u ω m).mp hm, hi m hm⟩) ?_ ?_
  · intro a ha b hb he
    by_contra hne
    have hz := terminalSupports_disjoint ω a b hne
      (crosses_not_reverse ((mem_stripStubs u ω a).mp ha).1 ((mem_stripStubs u ω b).mp hb).1)
    obtain ⟨d, hd, hda⟩ := (Finset.mem_filter.mp (supportChoice_mem (hi a ha))).2
    obtain ⟨e, he', heb⟩ := (Finset.mem_filter.mp (supportChoice_mem (hi b hb))).2
    rw [he, he', Option.some.injEq] at hd
    exact Finset.disjoint_left.mp hz hda (hd ▸ heb)
  · intro j hj
    obtain ⟨m, hm, hh⟩ := (Finset.mem_filter.mp hj).2
    have hm' : m ∈ stripStubs u ω := (mem_stripStubs u ω m).mpr hm
    exact ⟨m, hm', Option.some.inj ((hi m hm').symm.trans hh)⟩

/-- The canonical infix picker also counts each strip crossing once below
the cap. The rectangle capture supplies an admissible list member, so
the first-infix search succeeds. -/
theorem selectedCount_infix_of_no_overflow (u cap : ℕ) (ω : Config)
    (hcap : (crossingStubs (2 ^ u / 8) ω).card ≤ cap) :
    stripCount u ω = selectedCount u cap ω := by
  classical
  have he : representedMiddle u cap ω = stripStubs u ω := by
    ext m
    rw [mem_stripStubs]
    simp only [representedMiddle, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact And.left
    · intro hm
      refine ⟨hm, ?_⟩
      obtain ⟨a, ha, hsub⟩ := small_infix_of_stripCrosses hm
      obtain ⟨i, hi⟩ := representative_exists_of_crossing ha hcap
      have hmem : a ∈ rankedList u cap ω := List.mem_of_getElem? hi
      cases hchoice : chosenSmall u cap ω m with
      | some d => simp
      | none =>
        have hh := List.find?_eq_none.mp hchoice a hmem
        simp [hsub] at hh
  unfold stripCount selectedCount
  rw [selectedRanks_card_eq_middle_card, he]

end Lorentz.RankedSeedBridge
