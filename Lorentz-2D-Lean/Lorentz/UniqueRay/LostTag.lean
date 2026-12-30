module

public import Lorentz.UniqueRay.ReleaseBoundary
public import Lorentz.UniqueRay.PastContacts

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory
open scoped Classical ENNReal

/-- A tagged bond is lost under sparse erasure with the canonically
oriented first entrance and final departure of the flag window. -/
def LostTag (sites flags : Finset Vertex) (tag : Dart) (backward : Bool := false) : Set Config :=
  {ω | ∃ (root last : Dart) (n k : ℤ) (p : ℤ × ℤ),
    OrderedWindowBoundary ω sites root last backward ∧
    orbit ω root n = last ∧
    (orbit ω root k = tag ∨ orbit ω root k = tag.reverse) ∧
    p ∈ extractedGapPairs ω root 1 (n + 1) flags ∧ p.1 ≤ k ∧ k < p.2}

private theorem measurableSet_windowIncoming (sites : Finset Vertex) (root : Dart) :
    MeasurableSet {ω | WindowIncoming ω sites root} := by
  have he : {ω | WindowIncoming ω sites root} =
      {ω : Config | root.head ∈ sites} ∩
      ⋂ i : ℤ, ⋂ (_ : i ≤ 0), (fun ω ↦ (orbit ω root i).tail) ⁻¹' (↑sites : Set Vertex)ᶜ := by
    ext ω
    simp [WindowIncoming]
  rw [he]
  refine (by by_cases h : root.head ∈ sites <;> simp [h] :
    MeasurableSet {ω : Config | root.head ∈ sites}).inter ?_
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    ((measurable_of_countable Dart.tail).comp (measurable_orbit root i)) sites.finite_toSet.measurableSet.compl

private theorem measurableSet_windowOutgoing (sites : Finset Vertex) (last : Dart) :
    MeasurableSet {ω | WindowOutgoing ω sites last} := by
  have he : {ω | WindowOutgoing ω sites last} = {ω | WindowIncoming ω sites last.reverse} := by
    ext ω
    exact ⟨fun h ↦ h.reverse_incoming, fun h ↦ by simpa using h.reverse_outgoing⟩
  rw [he]
  exact measurableSet_windowIncoming sites last.reverse

theorem measurableSet_orderedWindowBoundary (sites : Finset Vertex) (root last : Dart)
    (backward : Bool := false) :
    MeasurableSet {ω | OrderedWindowBoundary ω sites root last backward} := by
  have he : {ω | OrderedWindowBoundary ω sites root last backward} =
      {ω | Periodic ω root}ᶜ ∩
      ({ω | WindowIncoming ω sites root} ∩ ({ω | WindowOutgoing ω sites last} ∩
        ((⋃ i : ℤ, (fun ω ↦ orbit ω root i) ⁻¹' {last}) ∩
          {ω : Config | (if backward then dartRank last.reverse < dartRank root else dartRank root < dartRank last.reverse)}))) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion,
      Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨h.nonperiodic, h.incoming, h.outgoing, h.follows, h.ordered⟩,
      fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
  rw [he]
  exact (measurableSet_periodic root).compl.inter
    ((measurableSet_windowIncoming sites root).inter
      ((measurableSet_windowOutgoing sites last).inter
        ((MeasurableSet.iUnion fun i ↦ (measurable_orbit root i) (measurableSet_singleton last)).inter
          (by by_cases h : (if backward then dartRank last.reverse < dartRank root else dartRank root < dartRank last.reverse) <;> simp [h]))))

private theorem measurableSet_extractedGapPairs_mem (e : Dart) (lo hi : ℤ)
    (flags : Finset Vertex) (p : ℤ × ℤ) :
    MeasurableSet {ω | p ∈ extractedGapPairs ω e lo hi flags} := by
  let test (visits : List Visit) : Prop :=
    ∃ a ∈ sparseErase flags visits, ∃ b ∈ sparseErase flags visits, a.1 + 1 < b.1 ∧
      (∀ c ∈ sparseErase flags visits, ¬ (a.1 < c.1 ∧ c.1 < b.1)) ∧ (a.1, b.1 - 1) = p
  have he : {ω | p ∈ extractedGapPairs ω e lo hi flags} =
      ⋃ visits : List Visit, {ω | windowVisits ω e lo hi = visits} ∩
        {ω : Config | test visits} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, mem_extractedGapPairs]
    constructor
    · exact fun h ↦ ⟨windowVisits ω e lo hi, rfl, h⟩
    · rintro ⟨visits, h, hv⟩
      rw [h]
      exact hv
  rw [he]
  exact MeasurableSet.iUnion fun visits ↦ (measurableSet_windowVisits_eq e lo hi visits).inter
    (by by_cases h : test visits <;> simp [h])

theorem measurableSet_lostTag (sites flags : Finset Vertex) (tag : Dart)
    (backward : Bool := false) :
    MeasurableSet (LostTag sites flags tag backward) := by
  have he : LostTag sites flags tag backward = ⋃ root : Dart, ⋃ last : Dart, ⋃ n : ℤ, ⋃ k : ℤ,
      ⋃ p : ℤ × ℤ,
        {ω | OrderedWindowBoundary ω sites root last backward} ∩
          ((fun ω ↦ orbit ω root n) ⁻¹' {last} ∩
            ((fun ω ↦ orbit ω root k) ⁻¹' {tag, tag.reverse} ∩
              ({ω | p ∈ extractedGapPairs ω root 1 (n + 1) flags} ∩
                {ω : Config | p.1 ≤ k ∧ k < p.2}))) := by
    ext ω
    simp [LostTag]
  rw [he]
  exact MeasurableSet.iUnion fun root ↦ MeasurableSet.iUnion fun last ↦
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun p ↦
    (measurableSet_orderedWindowBoundary sites root last backward).inter
      (((measurable_orbit root n) (measurableSet_singleton last)).inter
        (((measurable_orbit root k) ((measurableSet_singleton tag.reverse).insert tag)).inter
          ((measurableSet_extractedGapPairs_mem root 1 (n + 1) flags p).inter
            (by by_cases h : p.1 ≤ k ∧ k < p.2 <;> simp [h]))))

theorem exists_release_of_lostTag {ω : Config} {sites flags : Finset Vertex}
    {tag : Dart} {backward : Bool} (h : ω ∈ LostTag sites flags tag backward) :
    ∃ root last d, ∃ _g : AnchoredGap ω root last d flags,
      OrderedWindowBoundary ω sites root last backward ∧ (d = tag ∨ d = tag.reverse) := by
  obtain ⟨root, last, n, k, p, hb, hLast, hTag, hp, hLo, hHi⟩ := h
  let d := orbit ω root k
  refine ⟨root, last, d, ?_, hb, hTag⟩
  exact ⟨root, hb.nonperiodic, 1, n + 1, k, by simp [orbit],
    by simpa using hLast, rfl, ⟨p, hp⟩, hLo, hHi⟩


theorem windowVisits_reindex_root (ω : Config) (e : Dart) (s lo hi : ℤ) :
    windowVisits ω (orbit ω e s) (lo - s) (hi - s) =
      (windowVisits ω e lo hi).map (fun a ↦ (a.1 - s, a.2)) := by
  let left := (Finset.Icc (lo - s) (hi - s)).sort (· ≤ ·)
  let right := (Finset.Icc lo hi).sort (· ≤ ·)
  have hL : left.SortedLT := Finset.sortedLT_sort _
  have hR : (right.map (· - s)).SortedLT := by
    apply List.Pairwise.sortedLT
    rw [List.pairwise_map]
    apply (Finset.sortedLT_sort (Finset.Icc lo hi)).pairwise.imp
    intro a b h
    omega
  have hperm : left.Perm (right.map (· - s)) :=
    (List.perm_ext_iff_of_nodup hL.nodup hR.nodup).mpr fun x ↦ by
      simp only [left, right, List.mem_map, Finset.mem_sort, Finset.mem_Icc]
      constructor
      · intro h
        exact ⟨x + s, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨y, h, rfl⟩
        exact ⟨by omega, by omega⟩
  have hEq := List.Perm.eq_of_sortedLE hL.sortedLE hR.sortedLE hperm
  change left.map (orbitVisit ω (orbit ω e s)) = (right.map (orbitVisit ω e)).map _
  rw [hEq, List.map_map, List.map_map]
  congr 1
  funext t
  change (t - s, (orbit ω (orbit ω e s) (t - s)).tail) = (t - s, (orbit ω e t).tail)
  rw [orbit_from_orbit, show s + (t - s) = t by omega]

theorem sparseErase_reindex_window (ω : Config) (e : Dart) (s lo hi : ℤ) (flags : Finset Vertex) :
    sparseErase flags (windowVisits ω (orbit ω e s) (lo - s) (hi - s)) =
      (sparseErase flags (windowVisits ω e lo hi)).map (fun a ↦ (a.1 - s, a.2)) := by
  rw [windowVisits_reindex_root]
  apply sparseErase_reindex flags (windowVisits ω e lo hi) (fun i ↦ i - s)
  intro i _ j _ h
  change i - s = j - s at h
  omega

/-- A lost marked arrival in any window containing every visit to the
flag sites is lost in one of the two ordered orientations at the
canonical first entrance and final departure. -/
theorem lostTag_of_window_omission {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    {sites flags : Finset Vertex} (hFlags : flags ⊆ sites)
    {lo hi k : ℤ} (hlok : lo ≤ k + 1) (hhik : k + 1 ≤ hi)
    (hwindow : ∀ i : ℤ, (orbit ω e i).tail ∈ sites → lo ≤ i ∧ i < hi)
    (hlost : orbitVisit ω e (k + 1) ∉ sparseErase flags (windowVisits ω e lo hi)) :
    ω ∈ LostTag sites flags (orbit ω e k) false ∨
      ω ∈ LostTag sites flags (orbit ω e k) true := by
  classical
  let visits := (finite_orbit_visits he sites).toFinset
  have hne : visits.Nonempty := by
    by_contra hn
    have hflags (i : ℤ) (h : (orbit ω e i).tail ∈ flags) : k + 1 ≤ i ∧ i ≤ k + 1 :=
      (hn ⟨i, (Set.Finite.mem_toFinset _).mpr (hFlags h)⟩).elim
    have hx := sparseErase_extend_window ω e flags hlok le_rfl hhik hflags
    have hmem : orbitVisit ω e (k + 1) ∈
        sparseErase flags (windowVisits ω e (k + 1) (k + 1)) := by
      simp [windowVisits, sparseErase_keep_first]
    apply hlost
    rw [hx]
    exact List.mem_append_left _ (List.mem_append_right _ hmem)
  let a := visits.min' hne
  let b := visits.max' hne
  let root := orbit ω e (a - 1)
  let last := orbit ω e b
  have ha : a ∈ visits := Finset.min'_mem _ _
  have hb : b ∈ visits := Finset.max'_mem _ _
  have hA : lo ≤ a := (hwindow a ((finite_orbit_visits he sites).mem_toFinset.mp ha)).1
  have hB : b + 1 ≤ hi := by
    have h := (hwindow b ((finite_orbit_visits he sites).mem_toFinset.mp hb)).2
    omega
  have hab : a ≤ b := Finset.min'_le _ _ hb
  have hflag (i : ℤ) (hi : (orbit ω e i).tail ∈ flags) : a ≤ i ∧ i ≤ b + 1 := by
    have hm : i ∈ visits := (Set.Finite.mem_toFinset _).mpr (hFlags hi)
    exact ⟨Finset.min'_le _ _ hm, (Finset.le_max' _ _ hm).trans (by omega)⟩
  have herase := sparseErase_extend_window ω e flags hA (by omega : a ≤ b + 1) hB hflag
  have hk₁ : a ≤ k + 1 := by
    by_contra! h
    apply hlost
    rw [herase]
    exact List.mem_append_left _ (List.mem_append_left _
      (mem_windowVisits.mpr ⟨hlok, by change k + 1 ≤ a - 1; omega, rfl⟩))
  have hk₂ : k + 1 ≤ b + 1 := by
    by_contra! h
    apply hlost
    rw [herase]
    exact List.mem_append_right _ (mem_windowVisits.mpr ⟨by change b + 1 + 1 ≤ k + 1; omega, hhik, rfl⟩)
  have hnotMid : orbitVisit ω e (k + 1) ∉ sparseErase flags (windowVisits ω e a (b + 1)) := by
    intro h
    apply hlost
    rw [herase]
    exact List.mem_append_left _ (List.mem_append_right _ h)
  let n := b - (a - 1)
  let m := k - (a - 1)
  have hroot : WindowIncoming ω sites root := by
    refine ⟨?_, fun j hj h ↦ ?_⟩
    · change (orbit ω e (a - 1)).head ∈ sites
      rw [← successor_tail ω, ← orbit_add_one, sub_add_cancel]
      exact (finite_orbit_visits he sites).mem_toFinset.mp ha
    · rw [show orbit ω root j = orbit ω e (a - 1 + j) from orbit_from_orbit ..] at h
      have hj' : (a - 1 + j) ∈ visits := (Set.Finite.mem_toFinset _).mpr h
      have hn := Finset.min'_le visits _ hj'
      change a ≤ _ at hn
      omega
  have hlast : WindowOutgoing ω sites last := by
    refine ⟨(finite_orbit_visits he sites).mem_toFinset.mp hb, fun j hj h ↦ ?_⟩
    rw [show orbit ω last j = orbit ω e (b + j) from orbit_from_orbit ..] at h
    have hj' : (b + j) ∈ visits := (Set.Finite.mem_toFinset _).mpr h
    have hn := Finset.le_max' visits _ hj'
    change _ ≤ b at hn
    omega
  have hn : orbit ω root n = last := by
    dsimp only [root]
    rw [orbit_from_orbit, show a - 1 + n = b by omega]
  have hmark : orbit ω root m = orbit ω e k := by
    dsimp only [root]
    rw [orbit_from_orbit, show a - 1 + m = k by omega]
  have hnp : ¬ Periodic ω root := fun hp ↦ he ((periodic_orbit_iff ω e _).mp hp)
  have hnot : orbitVisit ω root (m + 1) ∉ sparseErase flags (windowVisits ω root 1 (n + 1)) := by
    have hx := sparseErase_reindex_window ω e (a - 1) a (b + 1) flags
    change sparseErase flags (windowVisits ω root _ _) = _ at hx
    rw [show a - (a - 1) = 1 by omega, show b + 1 - (a - 1) = n + 1 by omega] at hx
    rw [hx]
    intro h
    obtain ⟨v, hv, hv'⟩ := List.mem_map.mp h
    have htime := congrArg Prod.fst hv'
    change v.1 - (a - 1) = m + 1 at htime
    have hindex : v.1 = k + 1 := by omega
    have hV := (mem_windowVisits.mp ((sparseErase_sublist _ _).subset hv)).2.2
    rw [hV, hindex] at hv
    exact hnotMid hv
  have hlastFlag : (orbit ω root (n + 1)).tail ∉ flags := fun h ↦ by
    have ht := hlast.2 1 (by omega : (0 : ℤ) < 1)
    rw [← hn, orbit_from_orbit] at ht
    exact ht (hFlags h)
  have hend := retained_window_endpoints ω root 1 (n + 1) (by omega) flags hlastFlag
  have hRemoved := (extractedOmittedIntervals_removed_iff hend.1 hend.2
    (by omega : (1 : ℤ) ≤ m + 1) (by omega : m + 1 ≤ n + 1)).mpr hnot
  obtain ⟨p, hp₁, hp₂⟩ := hRemoved
  have hneD : root ≠ last.reverse := by
    intro h
    have heq := orbit_bond_injective he ((Dart.bond_eq_iff _ _).mpr (Or.inr h))
    change a - 1 = b at heq
    omega
  have hRanks : dartRank root ≠ dartRank last.reverse :=
    fun h ↦ hneD ((@Encodable.encode_injective Dart (Encodable.ofCountable Dart)) h)
  rcases lt_or_gt_of_ne hRanks with h | h
  · exact Or.inl ⟨root, last, n, m, p.val, ⟨hnp, hroot, hlast, ⟨n, hn⟩, h⟩,
      hn, Or.inl hmark, p.property, hp₁, hp₂⟩
  · exact Or.inr ⟨root, last, n, m, p.val, ⟨hnp, hroot, hlast, ⟨n, hn⟩, h⟩,
      hn, Or.inl hmark, p.property, hp₁, hp₂⟩

end Lorentz.UniqueRay
