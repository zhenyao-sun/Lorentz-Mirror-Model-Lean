module

public import Lorentz.UniqueRay.ContactWindow

@[expose] public section

namespace Lorentz.UniqueRay

open Function

theorem extractedOmittedIntervals_removed_bounds {ω : Config} {e : Dart} {lo hi k : ℤ}
    {flags : Finset Vertex}
    (h : (extractedOmittedIntervals ω e lo hi flags).Removed k) :
    lo ≤ k + 1 ∧ k + 1 ≤ hi := by
  obtain ⟨p, h₁, h₂⟩ := h
  obtain ⟨a, ha, b, hb, _, _, he⟩ := mem_extractedGapPairs.mp p.property
  have ha' := mem_windowVisits.mp ((Surgery.erase_sublist (flagKey flags) _).subset ha)
  have hb' := mem_windowVisits.mp ((Surgery.erase_sublist (flagKey flags) _).subset hb)
  have hp₁ := congrArg Prod.fst he
  have hp₂ := congrArg Prod.snd he
  change a.1 = p.val.1 at hp₁
  change b.1 - 1 = p.val.2 at hp₂
  omega

theorem contactVisitClock_eq_spliceClock_succ (n : ℕ) (i : ℤ) :
    contactVisitClock n (i + 1) = contactSpliceClock n i + 1 := by
  unfold contactVisitClock contactSpliceClock
  split_ifs <;> omega

private theorem orbitVisit_mem_erased_reindex {ω ω' : Config} {e : Dart} {lo hi : ℤ}
    {flags flags' : Finset Vertex} {n : ℕ}
    (hwin : sparseErase flags' (windowVisits ω' e lo (hi + (n : ℤ))) =
      (sparseErase flags (windowVisits ω e lo hi)).map fun a ↦ (contactVisitClock n a.1, a.2))
    {i : ℤ} (hkey : orbitVisit ω' e (contactVisitClock n i) =
      (contactVisitClock n i, (orbitVisit ω e i).2)) :
    orbitVisit ω' e (contactVisitClock n i) ∈ sparseErase flags'
        (windowVisits ω' e lo (hi + (n : ℤ))) ↔
      orbitVisit ω e i ∈ sparseErase flags (windowVisits ω e lo hi) := by
  rw [hwin, hkey, List.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    have hi := (strictMono_contactVisitClock n).injective (congrArg Prod.fst he)
    have ha' := (mem_windowVisits.mp ((Surgery.erase_sublist _ _).subset ha)).2.2
    have hEq : a = orbitVisit ω e i := by rw [ha', hi]
    exact hEq ▸ ha
  · exact fun ha ↦ ⟨orbitVisit ω e i, ha, rfl⟩

theorem SingleContact.splice_orbitVisit_clock {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) (i : ℤ) :
    orbitVisit (contactSplice ω incoming first) incoming (contactVisitClock n i) =
      (contactVisitClock n i, (orbitVisit ω incoming i).2) := by
  have ht : ∀ ξ : Config, (orbit ξ incoming 1).tail = incoming.head := fun ξ ↦
    successor_tail ξ incoming
  by_cases hEq : i = 1
  · subst i
    change orbitVisit (contactSplice ω incoming first) incoming (contactVisitClock n 1) = (contactVisitClock n 1, _)
    rw [show contactVisitClock n 1 = 1 from rfl]
    exact Prod.ext rfl ((ht (contactSplice ω incoming first)).trans (ht ω).symm)
  · have hcl : contactVisitClock n i = contactSpliceClock n i := by
      unfold contactVisitClock contactSpliceClock
      split_ifs <;> omega
    exact Prod.ext rfl (by
      change (orbit (contactSplice ω incoming first) incoming (contactVisitClock n i)).tail = _
      rw [hcl, h.splice_orbit_clock]
      rfl)

/-- The arrival clock carries all old erased/retained decisions through
the one-contact insertion. In terms of physical dart indices, its
clock is the splice clock shifted by one. -/
theorem SingleContact.splice_removed_iff {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) {lo hi k : ℤ} (hlo : lo ≤ 1) (hhi : 1 < hi)
    (flags flags' : Finset Vertex)
    (hstart : orbitVisit ω incoming lo ∈ sparseErase flags (windowVisits ω incoming lo hi))
    (hstop : orbitVisit ω incoming hi ∈ sparseErase flags (windowVisits ω incoming lo hi))
    (hwin : sparseErase flags' (windowVisits (contactSplice ω incoming first) incoming lo (hi + (n : ℤ))) =
      (sparseErase flags (windowVisits ω incoming lo hi)).map fun a ↦ (contactVisitClock n a.1, a.2)) :
    (extractedOmittedIntervals (contactSplice ω incoming first) incoming lo (hi + (n : ℤ)) flags').Removed
        (contactSpliceClock n k) ↔
      (extractedOmittedIntervals ω incoming lo hi flags).Removed k := by
  let ω' := contactSplice ω incoming first
  have hvisit := h.splice_orbitVisit_clock
  have hstart' : orbitVisit ω' incoming lo ∈ sparseErase flags'
      (windowVisits ω' incoming lo (hi + (n : ℤ))) := by
    have hmem := (orbitVisit_mem_erased_reindex hwin (hvisit lo)).mpr hstart
    rw [contactVisitClock, ite_eq_left hlo] at hmem
    exact hmem
  have hstop' : orbitVisit ω' incoming (hi + (n : ℤ)) ∈ sparseErase flags'
      (windowVisits ω' incoming lo (hi + (n : ℤ))) := by
    have ht := (orbitVisit_mem_erased_reindex hwin (hvisit hi)).mpr hstop
    simpa only [show contactVisitClock n hi = hi + (n : ℤ) by
      rw [contactVisitClock, ite_eq_right (by omega)]] using ht
  have htime := contactVisitClock_eq_spliceClock_succ n k
  have hlo' : contactVisitClock n lo = lo := by rw [contactVisitClock, ite_eq_left hlo]
  have hhi' : contactVisitClock n hi = hi + (n : ℤ) := by
    rw [contactVisitClock, ite_eq_right (by omega)]
  have hin (i : ℤ) :
      lo ≤ contactVisitClock n i ∧ contactVisitClock n i ≤ hi + (n : ℤ) ↔ lo ≤ i ∧ i ≤ hi := by
    have h₁ : lo ≤ contactVisitClock n i ↔ lo ≤ i := by
      calc
        _ ↔ contactVisitClock n lo ≤ contactVisitClock n i := by rw [hlo']
        _ ↔ _ := (strictMono_contactVisitClock n).le_iff_le
    have h₂ : contactVisitClock n i ≤ hi + (n : ℤ) ↔ i ≤ hi := by
      calc
        _ ↔ contactVisitClock n i ≤ contactVisitClock n hi := by rw [hhi']
        _ ↔ _ := (strictMono_contactVisitClock n).le_iff_le
    exact and_congr h₁ h₂
  by_cases hw : lo ≤ k + 1 ∧ k + 1 ≤ hi
  · have hw' := (hin (k + 1)).mpr hw
    rw [htime] at hw'
    rw [extractedOmittedIntervals_removed_iff hstart' hstop' hw'.1 hw'.2,
      extractedOmittedIntervals_removed_iff hstart hstop hw.1 hw.2, ← htime,
      orbitVisit_mem_erased_reindex hwin (hvisit (k + 1))]
  · have hw' : ¬ (lo ≤ contactSpliceClock n k + 1 ∧ contactSpliceClock n k + 1 ≤ hi + (n : ℤ)) := by
      rw [← htime, hin]
      exact hw
    exact ⟨fun hn ↦ (hw' (extractedOmittedIntervals_removed_bounds hn)).elim,
      fun ho ↦ (hw (extractedOmittedIntervals_removed_bounds ho)).elim⟩

theorem contactSpliceClock_range_or_inserted (n : ℕ) (k : ℤ) :
    (∃ i : ℤ, contactSpliceClock n i = k) ∨ 1 ≤ k ∧ k ≤ n := by
  by_cases h₀ : k ≤ 0
  · exact Or.inl ⟨k, by simp [contactSpliceClock, h₀]⟩
  · by_cases hn : k ≤ n
    · exact Or.inr ⟨by omega, hn⟩
    · exact Or.inl ⟨k - (n : ℤ), by rw [contactSpliceClock, ite_eq_right (by omega)]; omega⟩

theorem OmittedIntervals.kept_before_base {ω : Config} {e : Dart} (data : OmittedIntervals ω e)
    (p : ↥data.gaps) : ¬ data.Removed (p.val.1 - 1) := by
  rintro ⟨q, h₁, h₂⟩
  have hp := data.ordered p p.property
  have hne : p.val ≠ q.val := by
    intro he
    have he₁ := congrArg Prod.fst he
    omega
  exact Set.disjoint_left.mp (data.disjoint p p.property q q.property hne)
    (show p.val.1 ∈ Set.Icc p.val.1 p.val.2 from ⟨le_rfl, hp.le⟩)
    (show p.val.1 ∈ Set.Icc q.val.1 q.val.2 from ⟨by omega, by omega⟩)

theorem OmittedIntervals.before_base_head {ω : Config} {e : Dart} (data : OmittedIntervals ω e)
    (p : ↥data.gaps) : (orbit ω e (p.val.1 - 1)).head = data.base p := by
  rw [← successor_tail ω, ← orbit_add_one, sub_add_cancel]
  rfl

/-- Exact equality of the two separated fields once replay carries the
old retained times, and every inserted dart is erased. This proves
equality even at vertices shared by the inserted circuit and other
residual circuits. -/
theorem SingleContact.splice_separated_field_eq {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n)
    (old : OmittedIntervals ω incoming)
    (new : OmittedIntervals (contactSplice ω incoming first) incoming)
    (hkeepContact : ¬ old.Removed 0)
    (hcarry : ∀ i, new.Removed (contactSpliceClock n i) ↔ old.Removed i)
    (herase : ∀ k : ℤ, 1 ≤ k → k ≤ n → new.Removed k) :
    new.field = old.field := by
  let ω' := contactSplice ω incoming first
  let clock := contactSpliceClock n
  have hm : StrictMono clock := strictMono_contactSpliceClock n
  have hnext (i : ℤ) (hi : ¬ old.Removed i) :
      successor new.field (orbit ω incoming i) = successor old.field (orbit ω incoming i) := by
    obtain ⟨j, hij, hj, hold, hbetween⟩ := old.exists_next_kept_exact h.infinite hi
    have hnew : successor new.field (orbit ω' incoming (clock i)) =
        orbit ω' incoming (clock j) := by
      apply new.next_kept_eq_of_no_kept_between h.splice_survives
        ((hcarry i).not.mpr hi) ((hcarry j).not.mpr hj) (hm hij)
      intro k hik hkj
      rcases contactSpliceClock_range_or_inserted n k with ⟨l, hl⟩ | ⟨h₁, h₂⟩
      · rw [← hl] at hik hkj ⊢
        exact (hcarry l).mpr (hbetween l (hm.lt_iff_lt.mp hik) (hm.lt_iff_lt.mp hkj))
      · exact herase k h₁ h₂
    rw [h.splice_orbit_clock, h.splice_orbit_clock] at hnew
    exact hnew.trans hold.symm
  funext x
  by_cases hx : ∃ i : ℤ, ¬ old.Removed i ∧ (orbit ω incoming i).head = x
  · obtain ⟨i, hi, he⟩ := hx
    have hd := congrArg Dart.direction (hnext i hi)
    change (new.field (orbit ω incoming i).head).mate _ =
      (old.field (orbit ω incoming i).head).mate _ at hd
    rw [he] at hd
    exact Surgery.pairing_eq_of_mate_eq hd
  · have hOld : old.field x = ω x := by
      classical
      unfold OmittedIntervals.field
      apply dite_eq_right
      rintro ⟨p, hp⟩
      exact hx ⟨p.val.1 - 1, old.kept_before_base p, (old.before_base_head p).trans hp⟩
    have hNew : new.field x = ω' x := by
      classical
      unfold OmittedIntervals.field
      apply dite_eq_right
      rintro ⟨p, hp⟩
      let k := p.val.1 - 1
      have hk : ¬ new.Removed k := new.kept_before_base p
      rcases contactSpliceClock_range_or_inserted n k with ⟨i, hi⟩ | ⟨h₁, h₂⟩
      · have hiKeep : ¬ old.Removed i := by
          rw [← (hcarry i), hi]
          exact hk
        have hd : (orbit ω incoming i).head = x := by
          rw [← h.splice_orbit_clock i, hi]
          exact (new.before_base_head p).trans hp
        exact hx ⟨i, hiKeep, hd⟩
      · exact hk (herase k h₁ h₂)
    have hne : x ≠ incoming.head := by
      intro hEq
      exact hx ⟨0, hkeepContact, by simp [orbit, hEq]⟩
    rw [hNew, hOld, show ω' x = ω x from Surgery.switch_eq_of_ne _ _ _ _ hne]


/-- When the splice anchor is retained, the switched physical field and
enlarged flag set recover exactly the old separated field after the
chronological replay. -/
theorem SingleContact.splice_extracted_field_eq {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) {lo hi : ℤ} (hlo : lo ≤ 1) (hhi : 1 < hi)
    (flags flags' : Finset Vertex)
    (hstart : orbitVisit ω incoming lo ∈ sparseErase flags (windowVisits ω incoming lo hi))
    (hstop : orbitVisit ω incoming hi ∈ sparseErase flags (windowVisits ω incoming lo hi))
    (hanchor : orbitVisit ω incoming 1 ∈ sparseErase flags (windowVisits ω incoming lo hi))
    (hwin : sparseErase flags'
        (windowVisits (contactSplice ω incoming first) incoming lo (hi + (n : ℤ))) =
      (sparseErase flags (windowVisits ω incoming lo hi)).map fun a ↦ (contactVisitClock n a.1, a.2)) :
    (extractedOmittedIntervals (contactSplice ω incoming first) incoming lo (hi + (n : ℤ))
      flags').field = (extractedOmittedIntervals ω incoming lo hi flags).field := by
  let ω' := contactSplice ω incoming first
  let old := extractedOmittedIntervals ω incoming lo hi flags
  let new := extractedOmittedIntervals ω' incoming lo (hi + (n : ℤ)) flags'
  have hstart' : orbitVisit ω' incoming lo ∈ sparseErase flags'
      (windowVisits ω' incoming lo (hi + (n : ℤ))) := by
    have hh := (orbitVisit_mem_erased_reindex hwin (h.splice_orbitVisit_clock lo)).mpr hstart
    simpa only [contactVisitClock, ite_eq_left hlo] using hh
  have hstop' : orbitVisit ω' incoming (hi + (n : ℤ)) ∈ sparseErase flags'
      (windowVisits ω' incoming lo (hi + (n : ℤ))) := by
    have hh := (orbitVisit_mem_erased_reindex hwin (h.splice_orbitVisit_clock hi)).mpr hstop
    simpa only [show contactVisitClock n hi = hi + (n : ℤ) by
      rw [contactVisitClock, ite_eq_right (by omega)]] using hh
  have hold : ¬ old.Removed 0 := by
    intro hrem
    exact (extractedOmittedIntervals_removed_iff hstart hstop hlo hhi.le).mp hrem hanchor
  apply h.splice_separated_field_eq old new hold
    (fun _ ↦ h.splice_removed_iff hlo hhi flags flags' hstart hstop hwin)
  intro k hk₁ hk₂
  rw [extractedOmittedIntervals_removed_iff hstart' hstop' (by omega) (by omega)]
  rw [hwin]
  intro hk
  obtain ⟨a, _, ha⟩ := List.mem_map.mp hk
  have he := congrArg Prod.fst ha
  change contactVisitClock n a.1 = k + 1 at he
  unfold contactVisitClock at he
  split_ifs at he <;> omega


end Lorentz.UniqueRay
