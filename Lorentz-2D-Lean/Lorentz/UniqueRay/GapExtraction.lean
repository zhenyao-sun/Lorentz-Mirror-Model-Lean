module

public import Lorentz.UniqueRay.Residual
public import Lorentz.UniqueRay.SparseStack

@[expose] public section

namespace Lorentz.UniqueRay

private theorem split_at_adjacent {α : Type*} (time : α → ℤ) {xs : List α} {a b : α}
    (hsorted : xs.Pairwise fun x y ↦ time x < time y) (ha : a ∈ xs) (hb : b ∈ xs)
    (hab : time a < time b)
    (hbetween : ∀ x ∈ xs, ¬ (time a < time x ∧ time x < time b)) :
    ∃ before after, xs = before ++ a :: b :: after := by
  induction xs with
  | nil => simp at ha
  | cons c rest ih =>
    obtain ⟨hs, hrest⟩ := List.pairwise_cons.mp hsorted
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ rest := (List.mem_cons.mp hb).resolve_left (by
        intro h
        rw [h] at hab
        exact (lt_irrefl _) hab)
      cases rest with
      | nil => simp at hb'
      | cons d rest =>
        rcases List.mem_cons.mp hb' with rfl | hb''
        · exact ⟨[], rest, rfl⟩
        · exact (hbetween d (by simp) ⟨hs d (by simp),
            (List.pairwise_cons.mp hrest).1 b hb''⟩).elim
    · have hb' : b ∈ rest := (List.mem_cons.mp hb).resolve_left (by
        intro h
        rw [h] at hab
        exact (lt_asymm hab) (hs a ha'))
      obtain ⟨before, after, h⟩ := ih hrest ha' hb'
        (fun x hx ↦ hbetween x (List.mem_cons_of_mem _ hx))
      exact ⟨c :: before, after, by simp [h]⟩

def orbitVisit (ω : Config) (e : Dart) (i : ℤ) : Visit :=
  (i, (orbit ω e i).tail)

def windowVisits (ω : Config) (e : Dart) (lo hi : ℤ) : List Visit :=
  ((Finset.Icc lo hi).sort (· ≤ ·)).map (orbitVisit ω e)

theorem mem_windowVisits {ω : Config} {e : Dart} {lo hi : ℤ} {a : Visit} :
    a ∈ windowVisits ω e lo hi ↔ lo ≤ a.1 ∧ a.1 ≤ hi ∧ a = orbitVisit ω e a.1 := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact ⟨(Finset.mem_Icc.mp ((Finset.mem_sort _).mp hi)).1,
      (Finset.mem_Icc.mp ((Finset.mem_sort _).mp hi)).2, rfl⟩
  · rintro ⟨hlo, hhi, h⟩
    exact List.mem_map.mpr ⟨a.1, (Finset.mem_sort _).mpr (Finset.mem_Icc.mpr ⟨hlo, hhi⟩), h.symm⟩

theorem windowVisits_ordered (ω : Config) (e : Dart) (lo hi : ℤ) :
    (windowVisits ω e lo hi).Pairwise (fun a b ↦ a.1 < b.1) := by
  unfold windowVisits
  rw [List.pairwise_map]
  exact (Finset.sortedLT_sort (Finset.Icc lo hi)).pairwise

/-- A pair records the first omitted dart and the first subsequent kept
dart. For a gap in the kept visit list, the latter is one less than the
index of the next retained visit. -/
noncomputable def extractedGapPairs (ω : Config) (e : Dart) (lo hi : ℤ)
    (flags : Finset Vertex) : Finset (ℤ × ℤ) := by
  classical
  let retained := (sparseErase flags (windowVisits ω e lo hi)).toFinset
  exact ((retained ×ˢ retained).filter fun ab ↦ ab.1.1 + 1 < ab.2.1 ∧
    ∀ c ∈ retained, ¬ (ab.1.1 < c.1 ∧ c.1 < ab.2.1)).image
      fun ab ↦ (ab.1.1, ab.2.1 - 1)

theorem mem_extractedGapPairs {ω : Config} {e : Dart} {lo hi : ℤ}
    {flags : Finset Vertex} {p : ℤ × ℤ} :
    p ∈ extractedGapPairs ω e lo hi flags ↔
      let retained := sparseErase flags (windowVisits ω e lo hi)
      ∃ a ∈ retained, ∃ b ∈ retained, a.1 + 1 < b.1 ∧
        (∀ c ∈ retained, ¬ (a.1 < c.1 ∧ c.1 < b.1)) ∧ (a.1, b.1 - 1) = p := by
  classical
  simp only [extractedGapPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    List.mem_toFinset, Prod.exists]
  grind

/-- Each actual gap in the sparse erasure joins the two visits of a
flagged base. Its endpoint indices have the right offset for the
corresponding omitted interval of physical darts. -/
theorem extractedGapPairs_closed {ω : Config} {e : Dart} {lo hi : ℤ}
    {flags : Finset Vertex} {p : ℤ × ℤ} (hp : p ∈ extractedGapPairs ω e lo hi flags) :
    (orbit ω e p.1).tail ∈ flags ∧ (orbit ω e p.1).tail = (orbit ω e p.2).tail := by
  let input := windowVisits ω e lo hi
  let retained := sparseErase flags input
  obtain ⟨a, ha, b, hb, htime, hbetween, rfl⟩ := mem_extractedGapPairs.mp hp
  have hsorted : retained.Pairwise (fun a b ↦ a.1 < b.1) :=
    (windowVisits_ordered ω e lo hi).sublist (sparseErase_sublist flags input)
  obtain ⟨oldest, newer, hret⟩ := split_at_adjacent Prod.fst hsorted ha hb (by omega) hbetween
  have haInput := mem_windowVisits.mp ((sparseErase_sublist flags input).subset ha)
  have hbInput := mem_windowVisits.mp ((sparseErase_sublist flags input).subset hb)
  let close := orbitVisit ω e (b.1 - 1)
  have hcInput : close ∈ input := mem_windowVisits.mpr ⟨by
    change lo ≤ b.1 - 1
    omega, by change b.1 - 1 ≤ hi; omega, rfl⟩
  obtain ⟨earlier, later, hsplit⟩ := split_at_adjacent Prod.fst
    (windowVisits_ordered ω e lo hi) hcInput ((sparseErase_sublist flags input).subset hb)
    (by change b.1 - 1 < b.1; omega)
    (fun c _ h ↦ by change b.1 - 1 < c.1 ∧ c.1 < b.1 at h; omega)
  have hnewer : b ∉ newer := by
    rw [hret] at hsorted
    have hh := (List.pairwise_append.mp hsorted).2.1
    exact fun h ↦ (lt_irrefl _) ((List.pairwise_cons.mp
      (List.pairwise_cons.mp hh).2).1 b h)
  have hearlier : b ∉ earlier ++ [close] := by
    have hs := windowVisits_ordered ω e lo hi
    rw [hsplit] at hs
    intro h
    rcases List.mem_append.mp h with h | h
    · exact (lt_irrefl _) ((List.pairwise_append.mp hs).2.2 b h b (by simp))
    · have hc : b.1 = b.1 - 1 := congrArg Prod.fst (List.mem_singleton.mp h)
      omega
  have hlater : b ∉ later := by
    have hs := windowVisits_ordered ω e lo hi
    rw [hsplit] at hs
    exact fun h ↦ (lt_irrefl _) ((List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).2).1 b h)
  have hstack : Surgery.eraseFrom (flagKey flags) [] ((earlier ++ [close]) ++ b :: later) =
      newer.reverse ++ b :: a :: oldest.reverse := by
    have hh := congrArg List.reverse hret
    simp only [retained, sparseErase, Surgery.erase, List.reverse_reverse, List.reverse_append,
      List.reverse_cons, List.append_assoc, List.singleton_append] at hh
    change Surgery.eraseFrom (flagKey flags) [] ((earlier ++ [close]) ++ b :: later) =
      newer.reverse ++ ([b, a] ++ oldest.reverse)
    rw [← hh]
    change _ = Surgery.eraseFrom (flagKey flags) [] (windowVisits ω e lo hi)
    rw [hsplit]
    simp
  have hn : b ∉ newer.reverse := by simpa using hnewer
  have hcl := sparseErase_final_gap_closes flags earlier later newer.reverse oldest.reverse a b close
    (by change a.1 ≠ b.1 - 1; omega) hearlier hlater hn hstack
  have hvertex : a.2 = (orbit ω e a.1).tail := congrArg Prod.snd haInput.2.2
  simpa [close, orbitVisit, ← hvertex] using hcl


theorem extractedGapPairs_disjoint {ω : Config} {e : Dart} {lo hi : ℤ}
    {flags : Finset Vertex} {p t : ℤ × ℤ} (hp : p ∈ extractedGapPairs ω e lo hi flags)
    (ht : t ∈ extractedGapPairs ω e lo hi flags) (hne : p ≠ t) :
    Disjoint (Set.Icc p.1 p.2) (Set.Icc t.1 t.2) := by
  obtain ⟨a, ha, b, hb, hab, hgap, rfl⟩ := mem_extractedGapPairs.mp hp
  obtain ⟨c, hc, d, hd, hcd, hgap', rfl⟩ := mem_extractedGapPairs.mp ht
  apply Set.disjoint_left.mpr
  intro k hk hk'
  obtain ⟨h₁, h₂⟩ := Set.mem_Icc.mp hk
  obtain ⟨h₃, h₄⟩ := Set.mem_Icc.mp hk'
  change a.1 ≤ k at h₁
  change k ≤ b.1 - 1 at h₂
  change c.1 ≤ k at h₃
  change k ≤ d.1 - 1 at h₄
  have hs : a.1 = c.1 := by
    rcases lt_trichotomy a.1 c.1 with h | h | h
    · exact (hgap c hc ⟨h, by omega⟩).elim
    · exact h
    · exact (hgap' a ha ⟨h, by omega⟩).elim
  have he : b.1 = d.1 := by
    rcases lt_trichotomy b.1 d.1 with h | h | h
    · exact (hgap' b hb ⟨by omega, h⟩).elim
    · exact h
    · exact (hgap d hd ⟨by omega, h⟩).elim
  exact hne (Prod.ext hs (by rw [he]))

/-- The chronological sparse erasure of a finite orbit window yields
an admissible family of disjoint omitted intervals for the actual model. -/
noncomputable def extractedOmittedIntervals (ω : Config) (e : Dart)
    (lo hi : ℤ) (flags : Finset Vertex) : OmittedIntervals ω e where
  gaps := extractedGapPairs ω e lo hi flags
  ordered p hp := by
    obtain ⟨a, _, b, _, h, _, rfl⟩ := mem_extractedGapPairs.mp hp
    change a.1 < b.1 - 1
    omega
  closed _ hp := (extractedGapPairs_closed hp).2
  disjoint _ hp _ ht hne := extractedGapPairs_disjoint hp ht hne


/-- Every contact between the omitted interval and an earlier retained
passage is unflagged. In particular the flagged base is its earliest
flagged contact with the retained trajectory in this window. -/
theorem extractedGapPairs_earliest_flagged {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    {lo hi : ℤ} {flags : Finset Vertex} {p : ℤ × ℤ}
    (hp : p ∈ extractedGapPairs ω e lo hi flags)
    {w k : ℤ} (hw : orbitVisit ω e w ∈ sparseErase flags (windowVisits ω e lo hi))
    (hwp : w < p.1) (hlo : p.1 ≤ k) (hhi : k ≤ p.2)
    (hf : (orbit ω e k).tail ∈ flags) :
    (orbit ω e k).tail ≠ (orbit ω e w).tail := by
  have hclosed := (extractedGapPairs_closed hp).2
  obtain ⟨a, ha, b, hb, htime, hbetween, rfl⟩ := mem_extractedGapPairs.mp hp
  change w < a.1 at hwp
  change a.1 ≤ k at hlo
  change k ≤ b.1 - 1 at hhi
  by_cases hka : k = a.1
  · subst k
    intro h
    rcases orbit_visit_only_two he (i := a.1) (j := b.1 - 1) (k := w)
      (by omega) rfl hclosed.symm h.symm with h' | h' <;> omega
  have hlt : a.1 < k := by omega
  let input := windowVisits ω e lo hi
  let retained := sparseErase flags input
  let v := orbitVisit ω e k
  have haI := (sparseErase_sublist flags input).subset ha
  have hbI := (sparseErase_sublist flags input).subset hb
  have hvI : v ∈ input := by
    have ha' := (mem_windowVisits.mp haI).1
    have hb' := (mem_windowVisits.mp hbI).2.1
    exact mem_windowVisits.mpr ⟨by change lo ≤ k; omega, by change k ≤ hi; omega, rfl⟩
  have hsorted := (windowVisits_ordered ω e lo hi).sublist (sparseErase_sublist flags input)
  obtain ⟨old, recent, hret, _⟩ := List.eq_append_cons_of_mem ha
  obtain ⟨earlier, later, hin, hno⟩ := List.eq_append_cons_of_mem haI
  have hinOrder := windowVisits_ordered ω e lo hi
  change input = earlier ++ a :: later at hin
  change input.Pairwise _ at hinOrder
  rw [hin] at hinOrder
  have hla : a ∉ later := fun h ↦ (lt_irrefl _) ((List.pairwise_cons.mp
    (List.pairwise_append.mp hinOrder).2.1).1 a h)
  have hvl : v ∈ later := by
    rw [hin] at hvI
    rcases List.mem_append.mp hvI with hv | hv
    · exact ((lt_asymm hlt) ((List.pairwise_append.mp hinOrder).2.2 v hv a (by simp))).elim
    · exact (List.mem_cons.mp hv).resolve_left (fun h ↦ hka (congrArg Prod.fst h))
  change retained = old ++ a :: recent at hret
  change retained.Pairwise _ at hsorted
  change orbitVisit ω e w ∈ retained at hw
  rw [hret] at hsorted hw
  have hwo : orbitVisit ω e w ∈ old := by
    rcases List.mem_append.mp hw with hw | hw
    · exact hw
    · rcases List.mem_cons.mp hw with hw | hw
      · have heq : w = a.1 := congrArg Prod.fst hw
        omega
      · exact ((lt_asymm hwp) ((List.pairwise_cons.mp
          (List.pairwise_append.mp hsorted).2.1).1 (orbitVisit ω e w) hw)).elim
  have hn : a ∉ recent.reverse := by
    simpa only [List.mem_reverse] using (show a ∉ recent from fun h ↦ (lt_irrefl _)
      ((List.pairwise_cons.mp (List.pairwise_append.mp hsorted).2.1).1 a h))
  have hstack : Surgery.eraseFrom (flagKey flags) [] (earlier ++ a :: later) =
      recent.reverse ++ a :: old.reverse := by
    have hh := congrArg List.reverse hret
    simp only [retained, sparseErase, Surgery.erase, List.reverse_reverse, List.reverse_append,
      List.reverse_cons, List.append_assoc, List.singleton_append] at hh
    rw [← hin]
    exact hh
  exact sparseErase_surviving_visit_avoids_older flags earlier later old.reverse recent.reverse a
    hno hla hn hstack v hvl (orbitVisit ω e w) (by simpa only [List.mem_reverse] using hwo) hf


theorem extractedOmittedIntervals_field_eq_outside_flags (ω : Config) (e : Dart)
    (lo hi : ℤ) (flags : Finset Vertex) {x : Vertex} (hx : x ∉ flags) :
    (extractedOmittedIntervals ω e lo hi flags).field x = ω x := by
  classical
  unfold OmittedIntervals.field
  refine dite_eq_right ?_
  rintro ⟨p, hp⟩
  have hflag := (extractedGapPairs_closed p.property).1
  change (orbit ω e p.val.1).tail = x at hp
  exact hx (hp ▸ hflag)


theorem exists_strict_flag_window {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    (flags : Finset Vertex) :
    ∃ R : ℕ, 0 < R ∧ ∀ k : ℤ, (orbit ω e k).tail ∈ flags →
      -(R : ℤ) < k ∧ k < R := by
  classical
  let visits := (finite_orbit_visits he flags).toFinset
  let R := visits.sup Int.natAbs + 1
  refine ⟨R, by simp [R], fun k hk ↦ ?_⟩
  have hm : k ∈ visits := (Set.Finite.mem_toFinset _).mpr hk
  have hs : k.natAbs ≤ visits.sup Int.natAbs := Finset.le_sup hm
  omega

/-- The first arrival and an unflagged final arrival are retained,
allowing the finite erasure to agree with the unchanged tails. -/
theorem retained_window_endpoints (ω : Config) (e : Dart) (lo hi : ℤ)
    (hle : lo ≤ hi) (flags : Finset Vertex)
    (hhi : (orbit ω e hi).tail ∉ flags) :
    orbitVisit ω e lo ∈ sparseErase flags (windowVisits ω e lo hi) ∧
      orbitVisit ω e hi ∈ sparseErase flags (windowVisits ω e lo hi) := by
  let a := orbitVisit ω e lo
  let b := orbitVisit ω e hi
  have ha : a ∈ windowVisits ω e lo hi := mem_windowVisits.mpr ⟨le_rfl, hle, rfl⟩
  have hb : b ∈ windowVisits ω e lo hi := mem_windowVisits.mpr ⟨hle, le_rfl, rfl⟩
  constructor
  · obtain ⟨earlier, later, h, _⟩ := List.eq_append_cons_of_mem ha
    have hs := windowVisits_ordered ω e lo hi
    rw [h] at hs
    have hnil : earlier = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      have hmem := mem_windowVisits.mp (h.symm ▸ List.mem_append_left (a :: later) hc)
      exact (not_lt_of_ge hmem.1) ((List.pairwise_append.mp hs).2.2 c hc a (by simp))
    rw [h, hnil, List.nil_append]
    exact sparseErase_keep_first flags a later
  · obtain ⟨earlier, later, h, _⟩ := List.eq_append_cons_of_mem hb
    have hs := windowVisits_ordered ω e lo hi
    rw [h] at hs
    have hnil : later = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      have hmem := mem_windowVisits.mp
        (h.symm ▸ List.mem_append_right earlier (List.mem_cons_of_mem _ hc))
      exact (not_lt_of_ge hmem.2.1) ((List.pairwise_cons.mp
        (List.pairwise_append.mp hs).2.1).1 c hc)
    rw [h, hnil]
    apply sparseErase_keep_last_of_fresh_key
    intro c hc hkey
    have hlt := (List.pairwise_append.mp hs).2.2 c hc b (by simp)
    exact hhi ((flagKey_eq_iff_of_index_ne (ne_of_gt hlt)).mp hkey.symm).1


/-- Between retained endpoints of the exploration, a dart is omitted
exactly when its arrival visit is absent from the retained list. -/
theorem extractedOmittedIntervals_removed_iff {ω : Config} {e : Dart} {lo hi k : ℤ}
    {flags : Finset Vertex}
    (hlo : orbitVisit ω e lo ∈ sparseErase flags (windowVisits ω e lo hi))
    (hhi : orbitVisit ω e hi ∈ sparseErase flags (windowVisits ω e lo hi))
    (hlok : lo ≤ k + 1) (hhik : k + 1 ≤ hi) :
    (extractedOmittedIntervals ω e lo hi flags).Removed k ↔
      orbitVisit ω e (k + 1) ∉ sparseErase flags (windowVisits ω e lo hi) := by
  classical
  let visits := sparseErase flags (windowVisits ω e lo hi)
  let kept := visits.toFinset
  constructor
  · rintro ⟨p, hp₁, hp₂⟩ hkept
    have hpair : p.val ∈ extractedGapPairs ω e lo hi flags := p.property
    obtain ⟨a, _, b, _, _, hgap, hp⟩ := mem_extractedGapPairs.mp hpair
    rw [← hp] at hp₁ hp₂
    exact hgap (orbitVisit ω e (k + 1)) hkept ⟨by change a.1 < k + 1; omega,
      by change k + 1 < b.1; omega⟩
  · intro hnot
    have hne (v : Visit) (hv : v ∈ kept) : v.1 ≠ k + 1 := by
      intro h
      have hv' := (mem_windowVisits.mp ((sparseErase_sublist flags (windowVisits ω e lo hi)).subset
        (List.mem_toFinset.mp hv))).2.2
      rw [h] at hv'
      exact hnot (hv' ▸ List.mem_toFinset.mp hv)
    let lower := kept.filter fun v ↦ v.1 < k + 1
    let upper := kept.filter fun v ↦ k + 1 < v.1
    have hloMem : orbitVisit ω e lo ∈ kept := List.mem_toFinset.mpr hlo
    have hhiMem : orbitVisit ω e hi ∈ kept := List.mem_toFinset.mpr hhi
    have hlow : lower.Nonempty :=
      ⟨orbitVisit ω e lo, Finset.mem_filter.mpr ⟨hloMem, lt_of_le_of_ne hlok (hne _ hloMem)⟩⟩
    have hupp : upper.Nonempty :=
      ⟨orbitVisit ω e hi, Finset.mem_filter.mpr ⟨hhiMem,
        lt_of_le_of_ne hhik (hne _ hhiMem).symm⟩⟩
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image lower Prod.fst hlow
    obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image upper Prod.fst hupp
    obtain ⟨ha', haK⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb', hbK⟩ := Finset.mem_filter.mp hb
    have hgap (v : Visit) (hv : v ∈ visits) : ¬(a.1 < v.1 ∧ v.1 < b.1) := by
      intro h
      have hvK : v ∈ kept := List.mem_toFinset.mpr hv
      rcases lt_or_gt_of_ne (hne v hvK) with hv' | hv'
      · exact (not_lt_of_ge (hmax v (Finset.mem_filter.mpr ⟨hvK, hv'⟩))) h.1
      · exact (not_lt_of_ge (hmin v (Finset.mem_filter.mpr ⟨hvK, hv'⟩))) h.2
    have hpair : (a.1, b.1 - 1) ∈ extractedGapPairs ω e lo hi flags :=
      mem_extractedGapPairs.mpr ⟨a, List.mem_toFinset.mp ha', b, List.mem_toFinset.mp hb',
        by omega, hgap, rfl⟩
    exact ⟨⟨(a.1, b.1 - 1), hpair⟩, by change a.1 ≤ k; omega,
      by change k < b.1 - 1; omega⟩

/-- Interior membership in the retained stack agrees exactly with
nonperiodicity in the separated physical field. -/
theorem extractedOmittedIntervals_mem_iff_nonperiodic {ω : Config} {e : Dart} {lo hi k : ℤ}
    {flags : Finset Vertex} (he : ¬ Periodic ω e)
    (hhi : (orbit ω e hi).tail ∉ flags)
    (hlok : lo ≤ k + 1) (hhik : k + 1 ≤ hi) :
    orbitVisit ω e (k + 1) ∈ sparseErase flags (windowVisits ω e lo hi) ↔
      ¬ Periodic (extractedOmittedIntervals ω e lo hi flags).field (orbit ω e k) := by
  have hp := retained_window_endpoints ω e lo hi (hlok.trans hhik) flags hhi
  rw [(extractedOmittedIntervals ω e lo hi flags).periodic_iff_removed he,
    extractedOmittedIntervals_removed_iff hp.1 hp.2 hlok hhik, not_not]


/-- In reverse order the consecutive retained arrivals of a physical
erasure take an admissible backward step in the retention tree. Arrival
index `i` represents the original incoming dart at index `i - 1`. -/
theorem pastStep_of_adjacent_window_retained {ω : Config} {e : Dart} {lo hi : ℤ}
    {flags : Finset Vertex} {a b : Visit}
    (ha : a ∈ sparseErase flags (windowVisits ω e lo hi))
    (hb : b ∈ sparseErase flags (windowVisits ω e lo hi)) (hab : a.1 < b.1)
    (hbetween : ∀ v ∈ sparseErase flags (windowVisits ω e lo hi),
      ¬(a.1 < v.1 ∧ v.1 < b.1)) :
    PastStep ω e (b.1 - 1) (a.1 - 1) := by
  by_cases heq : a.1 + 1 = b.1
  · exact Or.inl (by omega)
  · have hgap : (a.1, b.1 - 1) ∈ extractedGapPairs ω e lo hi flags :=
      mem_extractedGapPairs.mpr ⟨a, ha, b, hb, by omega, hbetween, rfl⟩
    exact Or.inr ⟨a.1, by omega, (extractedGapPairs_closed hgap).2, rfl⟩


/-- Reading the erased physical window backward gives a finite path of
admissible retention steps. -/
theorem erased_window_isChain_pastStep (ω : Config) (e : Dart)
    (lo hi : ℤ) (flags : Finset Vertex) :
    (((sparseErase flags (windowVisits ω e lo hi)).reverse).map (fun a ↦ a.1 - 1)).IsChain
      (PastStep ω e) := by
  rw [List.isChain_map, List.isChain_reverse, List.isChain_iff_getElem]
  let visits := sparseErase flags (windowVisits ω e lo hi)
  have hsort : visits.Pairwise (fun a b ↦ a.1 < b.1) :=
    (windowVisits_ordered ω e lo hi).sublist (sparseErase_sublist flags _)
  intro i hi'
  have hiLast : i + 1 < visits.length := hi'
  apply pastStep_of_adjacent_window_retained (lo := lo) (hi := hi) (flags := flags)
    (List.getElem_mem (by omega : i < visits.length)) (List.getElem_mem hiLast)
    (List.pairwise_iff_getElem.mp hsort _ _ _ _ (by omega : i < i + 1))
  intro v hv hbetween
  change v ∈ visits at hv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hj₁ : i < j := by
    by_contra! h
    rcases lt_or_eq_of_le h with h | rfl
    · exact (lt_asymm hbetween.1) (List.pairwise_iff_getElem.mp hsort _ _ _ _ h)
    · exact (lt_irrefl _) hbetween.1
  have hj₂ : j < i + 1 := by
    by_contra! h
    rcases lt_or_eq_of_le h with h | rfl
    · exact (lt_asymm hbetween.2) (List.pairwise_iff_getElem.mp hsort _ _ _ _ h)
    · exact (lt_irrefl _) hbetween.2
  omega


theorem windowVisits_split (ω : Config) (e : Dart) (lo cut hi : ℤ)
    (hlo : lo ≤ cut + 1) (hhi : cut ≤ hi) :
    windowVisits ω e lo hi = windowVisits ω e lo cut ++ windowVisits ω e (cut + 1) hi := by
  unfold windowVisits
  rw [← List.map_append]
  congr 1
  let left := (Finset.Icc lo cut).sort (· ≤ ·)
  let right := (Finset.Icc (cut + 1) hi).sort (· ≤ ·)
  let whole := (Finset.Icc lo hi).sort (· ≤ ·)
  have hs : (left ++ right).SortedLT := List.Pairwise.sortedLT (List.pairwise_append.mpr
    ⟨(Finset.sortedLT_sort _).pairwise, (Finset.sortedLT_sort _).pairwise, fun x hx y hy ↦ by
      have hxl := (Finset.mem_Icc.mp ((Finset.mem_sort _).mp hx)).2
      have hyr := (Finset.mem_Icc.mp ((Finset.mem_sort _).mp hy)).1
      omega⟩)
  have hwhole : whole.SortedLT := Finset.sortedLT_sort _
  have hp : whole.Perm (left ++ right) :=
    (List.perm_ext_iff_of_nodup hwhole.nodup hs.nodup).mpr fun x ↦ by
      simp only [whole, left, right, List.mem_append, Finset.mem_sort, Finset.mem_Icc]
      omega
  exact List.Perm.eq_of_sortedLE hwhole.sortedLE hs.sortedLE hp


/-- Enlarging an exploration past either endpoint adds its unchanged
unflagged tails. The retained middle and its omitted gaps are independent
of the choice of sufficiently wide window. -/
theorem sparseErase_extend_window (ω : Config) (e : Dart) (flags : Finset Vertex)
    {outerLo lo hi outerHi : ℤ} (hlo : outerLo ≤ lo) (hm : lo ≤ hi) (hhi : hi ≤ outerHi)
    (hFlags : ∀ i : ℤ, (orbit ω e i).tail ∈ flags → lo ≤ i ∧ i ≤ hi) :
    sparseErase flags (windowVisits ω e outerLo outerHi) =
      windowVisits ω e outerLo (lo - 1) ++ sparseErase flags (windowVisits ω e lo hi) ++
        windowVisits ω e (hi + 1) outerHi := by
  let before := windowVisits ω e outerLo (lo - 1)
  let middle := windowVisits ω e lo hi
  let after := windowVisits ω e (hi + 1) outerHi
  have hsplit : windowVisits ω e outerLo outerHi = before ++ middle ++ after := by
    rw [windowVisits_split ω e outerLo (lo - 1) outerHi (by omega) (by omega),
      sub_add_cancel, windowVisits_split ω e lo hi outerHi (by omega) hhi]
    simp [before, middle, after, List.append_assoc]
  have hL (a : Visit) (ha : a ∈ before) : a.2 ∉ flags := by
    have hw := mem_windowVisits.mp ha
    have ha' : a.1 ≤ lo - 1 := hw.2.1
    intro h
    have he : a.2 = (orbit ω e a.1).tail := congrArg Prod.snd hw.2.2
    exact (not_le_of_gt (by omega : a.1 < lo)) (hFlags a.1 (he ▸ h)).1
  have hR (a : Visit) (ha : a ∈ after) : a.2 ∉ flags := by
    have hw := mem_windowVisits.mp ha
    have ha' : hi + 1 ≤ a.1 := hw.1
    intro h
    have he : a.2 = (orbit ω e a.1).tail := congrArg Prod.snd hw.2.2
    exact (not_le_of_gt (by omega : hi < a.1)) (hFlags a.1 (he ▸ h)).2
  have hforce {a b : Visit} (h : a.1 ≠ b.1) (ha : a.2 ∉ flags) :
      flagKey flags a ≠ flagKey flags b :=
    fun he ↦ ha ((flagKey_eq_iff_of_index_ne h).mp he).1
  have hLift {xs : List Visit} (hs : xs.Pairwise (fun a b ↦ a.1 < b.1))
      (hf : ∀ a ∈ xs, a.2 ∉ flags) : (xs.map (flagKey flags)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact hs.imp_of_mem (fun {a b} ha _ h ↦ hforce (ne_of_lt h) (hf a ha))
  have hB := hLift (windowVisits_ordered ω e outerLo (lo - 1)) hL
  have hA := hLift (windowVisits_ordered ω e (hi + 1) outerHi) hR
  have hLeft : List.Disjoint (middle.map (flagKey flags)) (before.map (flagKey flags)) := by
    intro x hx hy
    obtain ⟨a, ha, hax⟩ := List.mem_map.mp hy
    obtain ⟨b, hb, hbx⟩ := List.mem_map.mp hx
    have h₁ : a.1 ≤ lo - 1 := (mem_windowVisits.mp ha).2.1
    have h₂ : lo ≤ b.1 := (mem_windowVisits.mp hb).1
    exact hforce (by omega) (hL a ha) (hax.trans hbx.symm)
  have hRight : List.Disjoint (after.map (flagKey flags)) ((before ++ middle).map (flagKey flags)) := by
    intro x hx hy
    obtain ⟨a, ha, hax⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, hbx⟩ := List.mem_map.mp hy
    have h₁ : hi + 1 ≤ a.1 := (mem_windowVisits.mp ha).1
    have h₂ : b.1 ≤ hi := by
      rcases List.mem_append.mp hb with hb | hb
      · have hh : b.1 ≤ lo - 1 := (mem_windowVisits.mp hb).2.1
        omega
      · exact (mem_windowVisits.mp hb).2.1
    exact hforce (by omega) (hR a ha) (hax.trans hbx.symm)
  rw [hsplit]
  exact sparseErase_extend_fresh flags before middle after hB hA hLeft hRight

end Lorentz.UniqueRay
