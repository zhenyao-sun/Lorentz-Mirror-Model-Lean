module

public import Lorentz.UniqueRay.ContactSplice
public import Lorentz.UniqueRay.GapExtraction
public import Lorentz.UniqueRay.Reinsertion

@[expose] public section

namespace Lorentz.UniqueRay

open Function

/-- The time of an original dart after the circuit has been inserted
immediately after time zero. -/
def contactSpliceClock (length : ℕ) (i : ℤ) : ℤ :=
  if i ≤ 0 then i else i + (length : ℤ)

theorem strictMono_contactSpliceClock (length : ℕ) :
    StrictMono (contactSpliceClock length) := by
  intro i j hij
  unfold contactSpliceClock
  split_ifs <;> omega

theorem SingleContact.splice_orbit_clock {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) (i : ℤ) :
    orbit (contactSplice ω incoming first) incoming (contactSpliceClock n i) =
      orbit ω incoming i := by
  cases i with
  | ofNat j =>
    cases j with
    | zero => simp [contactSpliceClock, orbit]
    | succ j =>
      have hpos : ¬ ((j + 1 : ℕ) : ℤ) ≤ 0 := by omega
      change orbit _ _ (contactSpliceClock n ((j + 1 : ℕ) : ℤ)) = orbit _ _ ((j + 1 : ℕ) : ℤ)
      rw [contactSpliceClock, ite_eq_right hpos, add_comm, ← Nat.cast_add]
      simpa only [orbit, zpow_natCast, Equiv.Perm.coe_pow] using h.splice_after j
  | negSucc j =>
    rw [contactSpliceClock, ite_eq_left (by omega)]
    simpa only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one] using h.splice_before (j + 1)

theorem windowVisits_congr_affine {ω ω' : Config} {e e' : Dart} {lo hi : ℤ}
    (shift : ℤ)
    (hOrbit : ∀ i : ℤ, lo ≤ i → i ≤ hi → (orbit ω' e' (i + shift)).tail = (orbit ω e i).tail) :
    windowVisits ω' e' (lo + shift) (hi + shift) =
      (windowVisits ω e lo hi).map fun a ↦ (a.1 + shift, a.2) := by
  let S := (Finset.Icc lo hi).sort (· ≤ ·)
  let T := (Finset.Icc (lo + shift) (hi + shift)).sort (· ≤ ·)
  have hs : S.SortedLT := Finset.sortedLT_sort _
  have ht : T.SortedLT := Finset.sortedLT_sort _
  have hmap : (S.map (· + shift)).SortedLT := by
    apply List.Pairwise.sortedLT
    rw [List.pairwise_map]
    exact hs.pairwise.imp fun ha ↦ by omega
  have hperm : T.Perm (S.map (· + shift)) := by
    apply (List.perm_ext_iff_of_nodup ht.nodup hmap.nodup).mpr
    intro j
    simp only [T, S, List.mem_map, Finset.mem_sort, Finset.mem_Icc]
    exact ⟨fun ⟨hj₁, hj₂⟩ ↦ ⟨j - shift, ⟨by omega, by omega⟩, by omega⟩,
      fun ⟨i, ⟨hi₁, hi₂⟩, hEq⟩ ↦ ⟨by omega, by omega⟩⟩
  have hEq := hperm.eq_of_sortedLE ht.sortedLE hmap.sortedLE
  change T.map (orbitVisit ω' e') = (S.map (orbitVisit ω e)).map _
  rw [hEq, List.map_map, List.map_map]
  apply List.map_congr_left
  intro j hj
  obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp ((Finset.mem_sort _).mp hj)
  exact Prod.ext rfl (hOrbit j hj₁ hj₂)


theorem windowVisits_singleton (ω : Config) (e : Dart) (t : ℤ) :
    windowVisits ω e t t = [orbitVisit ω e t] := by
  simp [windowVisits]

/-- Exact chronological visit-list form of the one-base insertion.
The first circuit arrival becomes the scan anchor and the return is
the extra visit at the same pairing site. -/
theorem SingleContact.splice_windowVisits {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) {lo hi : ℤ} (hlo : lo ≤ 1) (hhi : 1 ≤ hi) :
    let ω' := contactSplice ω incoming first
    windowVisits ω' incoming lo (hi + (n : ℤ)) =
      windowVisits ω incoming lo 0 ++ orbitVisit ω incoming 1 ::
        (windowVisits ω' incoming 2 (n : ℤ) ++ orbitVisit ω' incoming ((n : ℤ) + 1) ::
          (windowVisits ω incoming 2 hi).map fun a ↦ (a.1 + (n : ℤ), a.2)) := by
  let ω' := contactSplice ω incoming first
  have hn := h.length_pos
  have hpre : windowVisits ω' incoming lo 0 = windowVisits ω incoming lo 0 := by
    have hp := windowVisits_congr_affine (ω := ω) (ω' := ω') (e := incoming) (e' := incoming)
      (lo := lo) (hi := 0) 0 (fun i _ hi ↦ by
        have hh := h.splice_orbit_clock i
        rw [contactSpliceClock, ite_eq_left hi] at hh
        simpa only [add_zero] using congrArg Dart.tail hh)
    simpa using hp
  have hpost : windowVisits ω' incoming (2 + (n : ℤ)) (hi + (n : ℤ)) =
      (windowVisits ω incoming 2 hi).map fun a ↦ (a.1 + (n : ℤ), a.2) :=
    windowVisits_congr_affine (n : ℤ) (fun i hi _ ↦ by
      have hh := h.splice_orbit_clock i
      rw [contactSpliceClock, ite_eq_right (by omega)] at hh
      exact congrArg Dart.tail hh)
  have hanchor : orbitVisit ω' incoming 1 = orbitVisit ω incoming 1 := by
    have h' (ξ : Config) : orbit ξ incoming (1 : ℤ) = successor ξ incoming := rfl
    unfold orbitVisit
    simp only [h', successor_tail]
  change windowVisits ω' incoming lo (hi + (n : ℤ)) = _
  rw [windowVisits_split ω' incoming lo 0 (hi + (n : ℤ)) (by omega) (by omega),
    zero_add, windowVisits_split ω' incoming 1 1 (hi + (n : ℤ)) (by omega) (by omega),
    show (1 : ℤ) + 1 = 2 by decide,
    windowVisits_split ω' incoming 2 (n : ℤ) (hi + (n : ℤ)) (by omega) (by omega),
    windowVisits_split ω' incoming ((n : ℤ) + 1) ((n : ℤ) + 1)
      (hi + (n : ℤ)) (by omega) (by omega),
    windowVisits_singleton, windowVisits_singleton,
    show (n : ℤ) + 1 + 1 = 2 + (n : ℤ) by omega, hpost, hpre, hanchor]
  rfl

theorem SingleContact.splice_window_return_vertex {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) :
    (orbitVisit (contactSplice ω incoming first) incoming ((n : ℤ) + 1)).2 =
      (orbitVisit ω incoming 1).2 := by
  have hh := h.splice_orbit_clock 1
  rw [contactSpliceClock, ite_eq_right (by decide), add_comm] at hh
  exact congrArg Dart.tail hh


theorem SingleContact.orbit_tail_eq_contact_iff {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) (i : ℤ) :
    (orbit ω incoming i).tail = incoming.head ↔ i = 1 := by
  constructor
  · intro hi
    cases i with
    | ofNat k =>
      cases k with
      | zero =>
        have hrew : orbit ω incoming 0 = incoming := by simp [orbit]
        change (orbit ω incoming 0).tail = incoming.head at hi
        rw [hrew] at hi
        exact (h.ray_away_before 0 (by simpa using hi)).elim
      | succ k =>
        by_contra hk
        have hne : k ≠ 0 := by
          intro he
          subst k
          exact hk rfl
        have heq : (orbit ω incoming ((k + 1 : ℕ) : ℤ)).tail =
            ((successor ω)^[k] incoming).head := by
          rw [orbit, zpow_natCast, Equiv.Perm.coe_pow, iterate_succ_apply', successor_tail]
        exact h.ray_away k hne (heq.symm.trans hi)
    | negSucc k =>
      have hr : (orbit ω incoming.reverse ((k + 1 : ℕ) : ℤ)).head = incoming.head := by
        rw [orbit_of_reverse, Dart.head_reverse]
        simpa only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one] using hi
      rw [orbit, zpow_natCast, Equiv.Perm.coe_pow] at hr
      exact (h.ray_away_before (k + 1) hr).elim
  · rintro rfl
    exact successor_tail ω incoming

theorem SingleContact.splice_interior_avoids_base {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) {t : ℤ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ n) :
    (orbit (contactSplice ω incoming first) incoming t).tail ≠ incoming.head := by
  let k := (t - 2).toNat
  have hk : (k : ℤ) = t - 2 := Int.toNat_of_nonneg (by omega)
  have ht : t = ((k + 1 + 1 : ℕ) : ℤ) := by push_cast; omega
  have hlt : k + 1 < n := by omega
  rw [ht, orbit, zpow_natCast, Equiv.Perm.coe_pow, iterate_succ_apply, h.splice_enter,
    h.splice_inside hlt, iterate_succ_apply', successor_tail]
  exact h.circuit_away k hlt

/-- Sparse erasure timestamps keep the original arrival at the contact.
The extra return belongs to the inserted block and is erased. -/
def contactVisitClock (length : ℕ) (i : ℤ) : ℤ :=
  if i ≤ 1 then i else i + (length : ℤ)

theorem strictMono_contactVisitClock (length : ℕ) : StrictMono (contactVisitClock length) := by
  intro i j hij
  unfold contactVisitClock
  split_ifs <;> omega

theorem windowVisits_clock_contactVisit (ω : Config) (e : Dart) {lo hi : ℤ}
    (hlo : lo ≤ 1) (hhi : 1 ≤ hi) (n : ℕ) :
    (windowVisits ω e lo hi).map (fun a ↦ (contactVisitClock n a.1, a.2)) =
      windowVisits ω e lo 0 ++ orbitVisit ω e 1 ::
        (windowVisits ω e 2 hi).map (fun a ↦ (a.1 + (n : ℤ), a.2)) := by
  rw [windowVisits_split ω e lo 0 hi (by omega) (by omega), zero_add,
    windowVisits_split ω e 1 1 hi (by omega) (by omega),
    show (1 : ℤ) + 1 = 2 by decide, windowVisits_singleton]
  simp only [List.map_append, List.singleton_append, List.map_cons]
  have hpre :
      (windowVisits ω e lo 0).map (fun a ↦ (contactVisitClock n a.1, a.2)) =
        windowVisits ω e lo 0 := by
    conv_rhs => rw [← List.map_id (l := windowVisits ω e lo 0)]
    apply List.map_congr_left
    intro a ha
    rw [contactVisitClock, ite_eq_left (by have := (mem_windowVisits.mp ha).2.1; omega)]
    rfl
  rw [hpre]
  congr 2
  apply List.map_congr_left
  intro a ha
  rw [contactVisitClock, ite_eq_right (by have := (mem_windowVisits.mp ha).1; omega)]


/-- Actual finite-window replay under one contact insertion. The only
input conditions beyond the physical splice are the test flag's unique
original visit and the absence of earlier retained flagged contacts of
the inserted circuit. The output list is the original erased list with
the explicit arrival clock change. -/
theorem SingleContact.splice_window_erase {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) {lo hi : ℤ} (hlo : lo ≤ 1) (hhi : 1 ≤ hi)
    (flags : Finset Vertex) (test : Vertex) (hflag : incoming.head ∈ insert test flags)
    (htest : ∀ a ∈ windowVisits ω incoming lo hi, ∀ b ∈ windowVisits ω incoming lo hi,
      a.2 = test → b.2 = test → a = b)
    (hearliest : ∀ a ∈ windowVisits (contactSplice ω incoming first) incoming 2 (n : ℤ),
      ∀ b ∈ sparseErase flags (windowVisits ω incoming lo 0),
        a.2 ∈ insert test flags → a.2 ≠ b.2) :
    sparseErase (insert test flags)
      (windowVisits (contactSplice ω incoming first) incoming lo (hi + (n : ℤ))) =
      (sparseErase flags (windowVisits ω incoming lo hi)).map
        (fun a ↦ (contactVisitClock n a.1, a.2)) := by
  let ω' := contactSplice ω incoming first
  let pre := windowVisits ω incoming lo 0
  let post := (windowVisits ω incoming 2 hi).map fun a ↦ (a.1 + (n : ℤ), a.2)
  let anchor := orbitVisit ω incoming 1
  let close := orbitVisit ω' incoming ((n : ℤ) + 1)
  let middle := windowVisits ω' incoming 2 (n : ℤ)
  let old := windowVisits ω incoming lo hi
  let clock := contactVisitClock n
  let reindex (a : Visit) : Visit := (clock a.1, a.2)
  have hreindex : old.map reindex = pre ++ anchor :: post :=
    windowVisits_clock_contactVisit ω incoming hlo hhi n
  have hwin : windowVisits ω' incoming lo (hi + (n : ℤ)) =
      pre ++ anchor :: (middle ++ close :: post) := h.splice_windowVisits hlo hhi
  rw [hwin, ← sparseErase_reindex flags old clock (strictMono_contactVisitClock n).injective.injOn,
    show old.map (fun a ↦ (clock a.1, a.2)) = pre ++ anchor :: post from hreindex]
  have hold {a b : Visit} (ha : a ∈ old) (hb : b ∈ old) (he : a.1 = b.1) : a = b := by
    have ha' := (mem_windowVisits.mp ha).2.2
    have hb' := (mem_windowVisits.mp hb).2.2
    rw [ha', hb', he]
  apply sparseErase_flag_insert_at_earliest_contact flags test pre post middle anchor close
  · intro a ha b hb he
    rw [← hreindex] at ha hb
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
    exact congrArg reindex (hold ha₀ hb₀ ((strictMono_contactVisitClock n).injective he))
  · intro a ha b hb ha₂ hb₂
    rw [← hreindex] at ha hb
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
    exact congrArg reindex (htest a₀ ha₀ b₀ hb₀ ha₂ hb₂)
  · change (successor ω incoming).tail ∈ insert test flags
    exact hflag
  · exact h.splice_window_return_vertex
  · intro a ha he
    obtain ⟨_, hle, hEq⟩ := mem_windowVisits.mp ha
    have hv : (orbit ω incoming a.1).tail = incoming.head :=
      (congrArg Prod.snd hEq).symm.trans he
    have ht := (h.orbit_tail_eq_contact_iff a.1).mp hv
    omega
  · intro a ha b hb
    have ha' := (mem_windowVisits.mp ha).1
    rcases List.mem_cons.mp hb with rfl | hb
    · change a.1 ≠ 1
      omega
    · have hb' := (mem_windowVisits.mp hb).2.1
      omega
  · intro a ha
    obtain ⟨ha₁, ha₂, haEq⟩ := mem_windowVisits.mp ha
    have hv := h.splice_interior_avoids_base ha₁ ha₂
    rw [haEq]
    exact hv
  · exact hearliest


end Lorentz.UniqueRay
