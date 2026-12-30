module

public import Lorentz.UniqueRay.OrientedFlagWindow
public import Lorentz.UniqueRay.ClosedTrailAdapter

@[expose] public section

namespace Lorentz.UniqueRay

open Function
open scoped Classical

theorem SingleContact.orbit_in_splice {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) {i : ℤ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ n) :
    ∃ j : ℕ, j < n ∧ orbit (contactSplice ω incoming first) incoming i =
      (successor ω)^[j] first := by
  let j := (i - 1).toNat
  have hj : (j : ℤ) = i - 1 := Int.toNat_of_nonneg (by omega)
  have htime : i = ((j + 1 : ℕ) : ℤ) := by push_cast; omega
  have hjlt : j < n := by omega
  refine ⟨j, hjlt, ?_⟩
  rw [htime, orbit, zpow_natCast, Equiv.Perm.coe_pow, iterate_succ_apply, h.splice_enter,
    h.splice_inside hjlt]

theorem eq_of_shared_periodic_vertex {ω : Config} {e d : Dart} (he : ¬ Periodic ω e)
    (hd : Periodic ω d) {i j : ℤ}
    (hi : (orbit ω e i).tail = d.tail) (hj : (orbit ω e j).tail = d.tail) : i = j := by
  let incoming := orbit ω e (i - 1)
  have hhead : incoming.head = d.tail := by
    change (orbit ω e (i - 1)).head = _
    rw [← successor_tail ω, ← orbit_add_one, sub_add_cancel, hi]
  have hnon := (periodic_orbit_iff ω e (i - 1)).not.mpr he
  have h := singleContact_of_periodic hnon hd hhead.symm
  have htime : (orbit ω incoming (j - i + 1)).tail = incoming.head := by
    rw [show orbit ω incoming (j - i + 1) = orbit ω e j by
      change orbit ω (orbit ω e (i - 1)) (j - i + 1) = _
      rw [orbit_from_orbit, show i - 1 + (j - i + 1) = j by omega], hj, hhead]
  have hEq := (h.orbit_tail_eq_contact_iff _).mp htime
  omega

/-- A test flag on a separate finite circuit is seen at most once by the
surviving ray, even when it is not the base chosen for the insertion. -/
theorem windowVisits_unique_test_of_periodic {ω : Config} {e d : Dart} (he : ¬ Periodic ω e)
    (hd : Periodic ω d) (lo hi : ℤ) :
    ∀ a ∈ windowVisits ω e lo hi, ∀ b ∈ windowVisits ω e lo hi,
      a.2 = d.tail → b.2 = d.tail → a = b := by
  intro a ha b hb h₁ h₂
  have ha' := (mem_windowVisits.mp ha).2.2
  have hb' := (mem_windowVisits.mp hb).2.2
  have h₁' : (orbit ω e a.1).tail = d.tail := (congrArg Prod.snd ha').symm.trans h₁
  have h₂' : (orbit ω e b.1).tail = d.tail := (congrArg Prod.snd hb').symm.trans h₂
  exact Prod.ext (eq_of_shared_periodic_vertex he hd h₁' h₂') (h₁.trans h₂.symm)

/-- Earliest contact can be tested in the separated field. Since all
decisions refer to its directed retained orbit, the test is independent
of the physical realization of the other omitted intervals. -/
theorem SingleContact.splice_replay_of_earliest_separated {ω : Config}
    {incoming first testDart : Dart} {n : ℕ} {sites flags : Finset Vertex}
    (h : SingleContact ω incoming first n) (W : OrientedFlagWindow ω incoming sites)
    (hflags : flags ⊆ sites) (hsite : incoming.head ∈ sites)
    (htest : Periodic ω testDart)
    (hon : incoming.head ∈ insert testDart.tail flags)
    (hkept : ¬ (W.omitted flags).Removed 0)
    (hEarliest : ∀ (d : Dart) (m : ℕ), 0 < m →
      (successor (W.omitted flags).field)^[m] d = incoming →
      d.head ∈ insert testDart.tail flags →
      ∀ j : ℕ, ((successor ω)^[j] first).tail ≠ d.head) :
    let ω' := contactSplice ω incoming first
    sparseErase (insert testDart.tail flags) (windowVisits ω' incoming W.lo (W.hi + 1 + (n : ℤ))) =
      (sparseErase flags (windowVisits ω incoming W.lo (W.hi + 1))).map
        (fun a ↦ (contactVisitClock n a.1, a.2)) := by
  have h₁ : (orbit ω incoming (1 : ℤ)).tail ∈ sites := hsite
  obtain ⟨hlo, hhi⟩ := W.bounds _ h₁
  obtain ⟨hstart, hstop⟩ := W.endpoints_retained hflags
  have hanchor : orbitVisit ω incoming 1 ∈
      sparseErase flags (windowVisits ω incoming W.lo (W.hi + 1)) := by
    by_contra hn
    exact hkept ((extractedOmittedIntervals_removed_iff hstart hstop hlo (by omega)).mpr hn)
  apply h.splice_window_erase hlo (by omega) flags testDart.tail hon
    (windowVisits_unique_test_of_periodic h.infinite htest _ _)
  intro a ha b hb hflag
  obtain ⟨ha₁, ha₂, hae⟩ := mem_windowVisits.mp ha
  obtain ⟨k, _, hk⟩ := h.orbit_in_splice (by omega) ha₂
  have htail : a.2 = ((successor ω)^[k] first).tail :=
    (congrArg Prod.snd hae).trans (congrArg Dart.tail hk)
  let pre := windowVisits ω incoming W.lo 0
  let post := windowVisits ω incoming 2 (W.hi + 1)
  let anchor := orbitVisit ω incoming 1
  have hscan : windowVisits ω incoming W.lo (W.hi + 1) = pre ++ anchor :: post := by
    rw [windowVisits_split ω incoming W.lo 0 _ (by omega) (by omega), zero_add,
      windowVisits_split ω incoming 1 1 _ (by omega) (by omega), windowVisits_singleton]
    rfl
  have hb_full : b ∈ sparseErase flags (windowVisits ω incoming W.lo (W.hi + 1)) := by
    rw [hscan] at hanchor ⊢
    have hpre : anchor ∉ pre := by
      intro hm
      have hin := (mem_windowVisits.mp hm).2.1
      change 1 ≤ 0 at hin
      omega
    have hpost : anchor ∉ post := by
      intro hm
      have hin := (mem_windowVisits.mp hm).1
      change 2 ≤ 1 at hin
      omega
    obtain ⟨rest, hEq⟩ := sparseErase_split_of_surviving flags pre post anchor hpre hpost hanchor
    rw [hEq]
    exact List.mem_append_left _ hb
  have hb_pre := mem_windowVisits.mp ((Surgery.erase_sublist _ _).subset hb)
  let bi := b.1 - 1
  have hb_keep : ¬ (W.omitted flags).Removed bi := by
    intro hm
    have hb' : orbitVisit ω incoming (bi + 1) ∈
        sparseErase flags (windowVisits ω incoming W.lo (W.hi + 1)) := by
      rw [show bi + 1 = b.1 by dsimp [bi]; omega, ← hb_pre.2.2]
      exact hb_full
    exact (extractedOmittedIntervals_removed_iff hstart hstop
      (by dsimp [bi]; omega) (by dsimp [bi]; omega)).mp hm hb'
  have hb_lt : bi < 0 := by dsimp [bi]; omega
  obtain ⟨m, hm, hpos⟩ := (W.omitted flags).iterate_to_kept h.infinite hb_keep hkept hb_lt.le
  have hm' : (successor (W.omitted flags).field)^[m] (orbit ω incoming bi) = incoming := by
    simpa only [show orbit ω incoming 0 = incoming by simp [orbit]] using hm
  have hhead : (orbit ω incoming bi).head = b.2 := by
    rw [← successor_tail ω, ← orbit_add_one, show bi + 1 = b.1 by dsimp [bi]; omega]
    exact (congrArg Prod.snd hb_pre.2.2).symm
  intro hEq
  have hflag' : (orbit ω incoming bi).head ∈ insert testDart.tail flags := by
    rw [hhead, ← hEq]
    exact hflag
  exact hEarliest (orbit ω incoming bi) m (hpos.mpr hb_lt) hm' hflag' k
    (htail.symm.trans (hEq.trans hhead.symm))

/-- Earliest insertion into a finite circuit recovers the same canonical
field after changing the test flag. The result includes the canonical
orientation and time-window changes through the updated window. -/
theorem SingleContact.splice_earliest_field_eq {ω : Config} {incoming first testDart : Dart}
    {n : ℕ} {sites flags : Finset Vertex}
    (h : SingleContact ω incoming first n) (W : OrientedFlagWindow ω incoming sites)
    (hflags : flags ⊆ sites) (hsite : incoming.head ∈ sites)
    (htest : Periodic ω testDart) (hon : incoming.head ∈ insert testDart.tail flags)
    (hkept : ¬ (W.omitted flags).Removed 0)
    (hinside : ∀ j : ℤ, 1 ≤ j → j ≤ n →
      (orbit (contactSplice ω incoming first) incoming j).tail ∈ sites)
    (hEarliest : ∀ (d : Dart) (m : ℕ), 0 < m →
      (successor (W.omitted flags).field)^[m] d = incoming →
      d.head ∈ insert testDart.tail flags →
      ∀ j : ℕ, ((successor ω)^[j] first).tail ≠ d.head) :
    ((W.splice h hsite hinside).omitted (insert testDart.tail flags)).field =
      (W.omitted flags).field := by
  have h₁ : (orbit ω incoming (1 : ℤ)).tail ∈ sites := hsite
  obtain ⟨hlo, hhi⟩ := W.bounds _ h₁
  obtain ⟨hstart, hstop⟩ := W.endpoints_retained hflags
  have hanchor : orbitVisit ω incoming 1 ∈
      sparseErase flags (windowVisits ω incoming W.lo (W.hi + 1)) := by
    by_contra hn
    exact hkept ((extractedOmittedIntervals_removed_iff hstart hstop hlo (by omega)).mpr hn)
  have hEq := h.splice_extracted_field_eq hlo (show 1 < W.hi + 1 by omega)
    flags (insert testDart.tail flags) hstart hstop hanchor
    (h.splice_replay_of_earliest_separated W hflags hsite htest hon hkept hEarliest)
  simpa only [OrientedFlagWindow.omitted, OrientedFlagWindow.splice,
    show W.hi + (n : ℤ) + 1 = W.hi + 1 + (n : ℤ) by omega] using hEq

theorem OmittedIntervals.field_eq_at_periodic_vertex {ω : Config} {e d : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (hd : Periodic ω d) :
    data.field d.tail = ω d.tail := by
  classical
  unfold OmittedIntervals.field
  apply dite_eq_right
  rintro ⟨p, hp⟩
  exact data.nonperiodic_at_base he p hp.symm hd


end Lorentz.UniqueRay
