module

public import Lorentz.UniqueRay.CanonicalRoot
public import Lorentz.UniqueRay.LostTag

@[expose] public section

namespace Lorentz.UniqueRay

open Function
open scoped Classical

/-- First and last visits to the flag square, in the direction of the
tagged ray. Its final scan arrival is one step after the last visit. -/
structure OrientedFlagWindow (ω : Config) (e : Dart) (sites : Finset Vertex) where
  lo : ℤ
  hi : ℤ
  lo_mem : (orbit ω e lo).tail ∈ sites
  hi_mem : (orbit ω e hi).tail ∈ sites
  bounds : ∀ i : ℤ, (orbit ω e i).tail ∈ sites → lo ≤ i ∧ i ≤ hi

theorem OrientedFlagWindow.exists_window {ω : Config} {e : Dart} {sites : Finset Vertex}
    (he : ¬ Periodic ω e) (hvis : ∃ i : ℤ, (orbit ω e i).tail ∈ sites) :
    Nonempty (OrientedFlagWindow ω e sites) := by
  let V := (finite_orbit_visits he sites).toFinset
  have hv : V.Nonempty := by
    obtain ⟨i, hi⟩ := hvis
    exact ⟨i, (Set.Finite.mem_toFinset _).mpr hi⟩
  refine ⟨⟨V.min' hv, V.max' hv, ?_, ?_, ?_⟩⟩
  · exact (Set.Finite.mem_toFinset (finite_orbit_visits he sites)).mp (Finset.min'_mem V hv)
  · exact (Set.Finite.mem_toFinset (finite_orbit_visits he sites)).mp (Finset.max'_mem V hv)
  · intro i hi
    have hi' : i ∈ V := (Set.Finite.mem_toFinset (finite_orbit_visits he sites)).mpr hi
    exact ⟨Finset.min'_le V i hi', Finset.le_max' V i hi'⟩

theorem OrientedFlagWindow.unique {ω : Config} {e : Dart} {sites : Finset Vertex}
    (W W' : OrientedFlagWindow ω e sites) : W = W' := by
  have hlo := le_antisymm (W.bounds _ W'.lo_mem).1 (W'.bounds _ W.lo_mem).1
  have hhi := le_antisymm (W'.bounds _ W.hi_mem).2 (W.bounds _ W'.hi_mem).2
  cases W
  cases W'
  simp_all

noncomputable def OrientedFlagWindow.omitted {ω : Config} {e : Dart} {sites : Finset Vertex}
    (W : OrientedFlagWindow ω e sites) (flags : Finset Vertex) : OmittedIntervals ω e :=
  extractedOmittedIntervals ω e W.lo (W.hi + 1) flags

theorem OrientedFlagWindow.stop_unflagged {ω : Config} {e : Dart} {sites : Finset Vertex}
    (W : OrientedFlagWindow ω e sites) {flags : Finset Vertex} (hflags : flags ⊆ sites) :
    (orbit ω e (W.hi + 1)).tail ∉ flags := by
  intro hf
  have hb := (W.bounds _ (hflags hf)).2
  omega

theorem OrientedFlagWindow.endpoints_retained {ω : Config} {e : Dart} {sites : Finset Vertex}
    (W : OrientedFlagWindow ω e sites) {flags : Finset Vertex} (hflags : flags ⊆ sites) :
    orbitVisit ω e W.lo ∈ sparseErase flags (windowVisits ω e W.lo (W.hi + 1)) ∧
      orbitVisit ω e (W.hi + 1) ∈ sparseErase flags (windowVisits ω e W.lo (W.hi + 1)) := by
  apply retained_window_endpoints
  · have h := (W.bounds _ W.lo_mem).2
    omega
  · exact W.stop_unflagged hflags

theorem OrientedFlagWindow.tag_kept_of_not_lost {ω : Config} {e : Dart} {sites : Finset Vertex}
    (W : OrientedFlagWindow ω e sites) (he : ¬ Periodic ω e) (flags : Finset Vertex)
    (hn : ω ∉ LostTag sites flags e false ∪ LostTag sites flags e true) :
    ¬ (W.omitted flags).Removed 0 := by
  intro hk
  obtain ⟨p, hp₁, hp₂⟩ := hk
  let root := orbit ω e (W.lo - 1)
  let last := orbit ω e W.hi
  let shift := W.lo - 1
  let n := W.hi - shift
  have hroot : WindowIncoming ω sites root := by
    refine ⟨?_, fun i hi h ↦ ?_⟩
    · change (orbit ω e (W.lo - 1)).head ∈ sites
      rw [← successor_tail ω, ← orbit_add_one, sub_add_cancel]
      exact W.lo_mem
    · change (orbit ω (orbit ω e (W.lo - 1)) i).tail ∈ sites at h
      rw [orbit_from_orbit] at h
      have hh := (W.bounds _ h).1
      omega
  have hlast : WindowOutgoing ω sites last := by
    refine ⟨W.hi_mem, fun i hi h ↦ ?_⟩
    change (orbit ω (orbit ω e W.hi) i).tail ∈ sites at h
    rw [orbit_from_orbit] at h
    have hh := (W.bounds _ h).2
    omega
  have hshift (i : ℤ) : orbit ω root i = orbit ω e (shift + i) :=
    orbit_from_orbit ω e _ _
  have hn' : orbit ω root n = last := by
    rw [hshift, show shift + n = W.hi by dsimp [n]; omega]
  have ht : orbit ω root (-shift) = e := by
    rw [hshift, add_neg_cancel]
    simp [orbit]
  have hdist : dartRank root ≠ dartRank last.reverse := by
    intro hEq
    have hEq' : root = last.reverse := (@Encodable.encode_injective Dart (Encodable.ofCountable _)) hEq
    have hSame := orbit_bond_injective he ((Dart.bond_eq_iff _ _).mpr (Or.inr hEq'))
    change W.lo - 1 = W.hi at hSame
    have hle := (W.bounds _ W.lo_mem).2
    omega
  have hp : (p.val.1 - shift, p.val.2 - shift) ∈ extractedGapPairs ω root 1 (n + 1) flags := by
    have h := (mem_extractedGapPairs_reroot_iff ω e W.lo (W.hi + 1) shift flags p.val).mpr
      p.property
    have h₁ : W.lo - shift = 1 := by dsimp [shift]; omega
    have h₂ : W.hi + 1 - shift = n + 1 := by dsimp [n]; omega
    rwa [h₁, h₂] at h
  have hLost (backward : Bool)
      (hord : if backward then dartRank last.reverse < dartRank root
        else dartRank root < dartRank last.reverse) : ω ∈ LostTag sites flags e backward := by
    have he' : ¬ Periodic ω root := (periodic_orbit_iff ω e shift).not.mpr he
    exact ⟨root, last, n, -shift, (p.val.1 - shift, p.val.2 - shift),
      ⟨he', hroot, hlast, ⟨n, hn'⟩, hord⟩, hn', Or.inl ht, hp, by omega, by omega⟩
  rcases lt_or_gt_of_ne hdist with h | h
  · exact hn (Or.inl (hLost false h))
  · exact hn (Or.inr (hLost true h))

/-- The same directed visits, indexed from a different incoming dart. -/
def OrientedFlagWindow.reroot {ω : Config} {e : Dart} {sites : Finset Vertex}
    (W : OrientedFlagWindow ω e sites) (shift : ℤ) :
    OrientedFlagWindow ω (orbit ω e shift) sites where
  lo := W.lo - shift
  hi := W.hi - shift
  lo_mem := by rw [orbit_from_orbit, show shift + (W.lo - shift) = W.lo by omega]; exact W.lo_mem
  hi_mem := by rw [orbit_from_orbit, show shift + (W.hi - shift) = W.hi by omega]; exact W.hi_mem
  bounds i hi := by
    rw [orbit_from_orbit] at hi
    obtain ⟨_, _⟩ := W.bounds _ hi
    omega

theorem OrientedFlagWindow.reroot_field {ω : Config} {e : Dart} {sites : Finset Vertex}
    (W : OrientedFlagWindow ω e sites) (he : ¬ Periodic ω e) (flags : Finset Vertex) (shift : ℤ) :
    ((W.reroot shift).omitted flags).field = (W.omitted flags).field := by
  simpa only [OrientedFlagWindow.reroot, OrientedFlagWindow.omitted,
    show W.hi + 1 - shift = W.hi - shift + 1 by omega]
    using extractedOmittedIntervals_field_reroot ω e he W.lo (W.hi + 1) shift flags

/-- An insertion contained in the flag window leaves its first visit time
unchanged and shifts its final visit time by the length of the circuit. -/
def OrientedFlagWindow.splice {ω : Config} {incoming first : Dart} {n : ℕ} {sites : Finset Vertex}
    (W : OrientedFlagWindow ω incoming sites) (h : SingleContact ω incoming first n)
    (hsite : incoming.head ∈ sites)
    (hinside : ∀ j : ℤ, 1 ≤ j → j ≤ n →
      (orbit (contactSplice ω incoming first) incoming j).tail ∈ sites) :
    OrientedFlagWindow (contactSplice ω incoming first) incoming sites where
  lo := W.lo
  hi := W.hi + (n : ℤ)
  lo_mem := by
    have h₁ : (orbit ω incoming (1 : ℤ)).tail ∈ sites := hsite
    have hlo := (W.bounds _ h₁).1
    by_cases heq : W.lo = 1
    · rw [heq]
      exact hinside 1 le_rfl (by have := h.length_pos; omega)
    · have ht : contactSpliceClock n W.lo = W.lo := by
        rw [contactSpliceClock, ite_eq_left (by omega)]
      rw [← ht, h.splice_orbit_clock]
      exact W.lo_mem
  hi_mem := by
    have h₁ : (orbit ω incoming (1 : ℤ)).tail ∈ sites := hsite
    have hhi := (W.bounds _ h₁).2
    have ht : contactSpliceClock n W.hi = W.hi + (n : ℤ) := by
      rw [contactSpliceClock, ite_eq_right (by omega)]
    rw [← ht, h.splice_orbit_clock]
    exact W.hi_mem
  bounds j hj := by
    have h₁ : (orbit ω incoming (1 : ℤ)).tail ∈ sites := hsite
    obtain ⟨hlo, hhi⟩ := W.bounds _ h₁
    rcases contactSpliceClock_range_or_inserted n j with ⟨i, rfl⟩ | ⟨hl, hu⟩
    · rw [h.splice_orbit_clock] at hj
      obtain ⟨_, _⟩ := W.bounds _ hj
      unfold contactSpliceClock
      split_ifs <;> omega
    · omega


end Lorentz.UniqueRay
