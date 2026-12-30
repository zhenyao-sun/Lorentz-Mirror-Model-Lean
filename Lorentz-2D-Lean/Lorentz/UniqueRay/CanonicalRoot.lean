module

public import Lorentz.UniqueRay.ContactCanonical

@[expose] public section

namespace Lorentz.UniqueRay

open Function

theorem windowVisits_reroot (ω : Config) (e : Dart) (lo hi shift : ℤ) :
    windowVisits ω (orbit ω e shift) (lo - shift) (hi - shift) =
      (windowVisits ω e lo hi).map fun a ↦ (a.1 - shift, a.2) := by
  have h := windowVisits_congr_affine (ω := ω) (ω' := ω)
    (e := e) (e' := orbit ω e shift) (lo := lo) (hi := hi) (-shift)
    (fun i _ _ ↦ by
      rw [orbit_from_orbit, show shift + (i + -shift) = i by omega])
  simpa only [sub_eq_add_neg] using h

theorem sparseErase_windowVisits_reroot (ω : Config) (e : Dart) (lo hi shift : ℤ)
    (flags : Finset Vertex) :
    sparseErase flags (windowVisits ω (orbit ω e shift) (lo - shift) (hi - shift)) =
      (sparseErase flags (windowVisits ω e lo hi)).map fun a ↦ (a.1 - shift, a.2) := by
  rw [windowVisits_reroot]
  apply sparseErase_reindex flags _ (· - shift)
  intro a _ b _ h
  change a - shift = b - shift at h
  omega

theorem mem_extractedGapPairs_reroot_iff (ω : Config) (e : Dart) (lo hi shift : ℤ)
    (flags : Finset Vertex) (p : ℤ × ℤ) :
    (p.1 - shift, p.2 - shift) ∈
      extractedGapPairs ω (orbit ω e shift) (lo - shift) (hi - shift) flags ↔
      p ∈ extractedGapPairs ω e lo hi flags := by
  rw [mem_extractedGapPairs, mem_extractedGapPairs, sparseErase_windowVisits_reroot]
  constructor
  · rintro ⟨a, ha, b, hb, hab, hgap, hEq⟩
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
    change a₀.1 - shift + 1 < b₀.1 - shift at hab
    refine ⟨a₀, ha₀, b₀, hb₀, by omega, ?_, ?_⟩
    · intro c hc hc'
      apply hgap (c.1 - shift, c.2) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      change a₀.1 - shift < c.1 - shift ∧ c.1 - shift < b₀.1 - shift
      omega
    · apply Prod.ext
      · have he := congrArg Prod.fst hEq
        change a₀.1 - shift = p.1 - shift at he
        omega
      · have he := congrArg Prod.snd hEq
        change b₀.1 - shift - 1 = p.2 - shift at he
        omega
  · rintro ⟨a, ha, b, hb, hab, hgap, hEq⟩
    refine ⟨(a.1 - shift, a.2), List.mem_map.mpr ⟨a, ha, rfl⟩,
      (b.1 - shift, b.2), List.mem_map.mpr ⟨b, hb, rfl⟩, ?_, ?_, ?_⟩
    · change a.1 - shift + 1 < b.1 - shift
      omega
    · intro c hc hc'
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      change a.1 - shift < c₀.1 - shift ∧ c₀.1 - shift < b.1 - shift at hc'
      exact hgap c₀ hc₀ (by omega)
    · apply Prod.ext
      · have he := congrArg Prod.fst hEq
        change a.1 - shift = p.1 - shift
        exact congrArg (· - shift) he
      · have he := congrArg Prod.snd hEq
        change b.1 - 1 = p.2 at he
        change b.1 - shift - 1 = p.2 - shift
        omega

/-- The separated pairing field depends on the directed scan, not the
origin chosen for its time coordinates. -/
theorem extractedOmittedIntervals_field_reroot (ω : Config) (e : Dart)
    (he : ¬ Periodic ω e) (lo hi shift : ℤ) (flags : Finset Vertex) :
    (extractedOmittedIntervals ω (orbit ω e shift) (lo - shift) (hi - shift) flags).field =
      (extractedOmittedIntervals ω e lo hi flags).field := by
  let old := extractedOmittedIntervals ω e lo hi flags
  let new := extractedOmittedIntervals ω (orbit ω e shift) (lo - shift) (hi - shift) flags
  have hnew := (periodic_orbit_iff ω e shift).not.mpr he
  let move (p : ↥old.gaps) : ↥new.gaps :=
    ⟨(p.val.1 - shift, p.val.2 - shift),
      (mem_extractedGapPairs_reroot_iff ω e lo hi shift flags p.val).mpr p.property⟩
  have hmove : Surjective move := by
    intro p
    let q := (p.val.1 + shift, p.val.2 + shift)
    have hEq : (q.1 - shift, q.2 - shift) = p.val := by
      apply Prod.ext <;> change _ + shift - shift = _ <;> omega
    have hq : q ∈ old.gaps :=
      (mem_extractedGapPairs_reroot_iff ω e lo hi shift flags q).mp (hEq.symm ▸ p.property)
    exact ⟨⟨q, hq⟩, Subtype.ext hEq⟩
  have hbase (p : ↥old.gaps) : new.base (move p) = old.base p := by
    change (orbit ω (orbit ω e shift) (p.val.1 - shift)).tail = (orbit ω e p.val.1).tail
    rw [orbit_from_orbit, show shift + (p.val.1 - shift) = p.val.1 by omega]
  funext x
  by_cases hx : ∃ p : ↥old.gaps, old.base p = x
  · obtain ⟨p, rfl⟩ := hx
    change new.field (old.base p) = old.field (old.base p)
    rw [← hbase p, new.field_at_base hnew, hbase p, old.field_at_base he]
    change Surgery.pairingFor
        (orbit ω (orbit ω e shift) (p.val.1 - shift - 1)).direction.opposite
        (orbit ω (orbit ω e shift) (p.val.2 - shift)).direction =
      Surgery.pairingFor (orbit ω e (p.val.1 - 1)).direction.opposite
        (orbit ω e p.val.2).direction
    rw [orbit_from_orbit, orbit_from_orbit,
      show shift + (p.val.1 - shift - 1) = p.val.1 - 1 by omega,
      show shift + (p.val.2 - shift) = p.val.2 by omega]
  · have hx' : ¬ ∃ p : ↥new.gaps, new.base p = x := by
      rintro ⟨p, hp⟩
      obtain ⟨q, rfl⟩ := hmove p
      exact hx ⟨q, (hbase q).symm.trans hp⟩
    change new.field x = old.field x
    unfold OmittedIntervals.field
    rw [dite_eq_right hx', dite_eq_right hx]

/-- Every kept original dart is reached by advancing the separated
trajectory from an earlier kept dart. Positivity of the number of
separated steps is equivalent to strict original order. -/
theorem OmittedIntervals.iterate_to_kept {ω : Config} {e : Dart} (data : OmittedIntervals ω e)
    (he : ¬ Periodic ω e) {i j : ℤ} (hi : ¬ data.Removed i) (hj : ¬ data.Removed j)
    (hij : i ≤ j) :
    ∃ m : ℕ, (successor data.field)^[m] (orbit ω e i) = orbit ω e j ∧
      (0 < m ↔ i < j) := by
  have aux (fuel : ℕ) (i : ℤ) (hi : ¬ data.Removed i) (hij : i ≤ j) (hsize : j ≤ i + fuel) :
      ∃ m : ℕ, (successor data.field)^[m] (orbit ω e i) = orbit ω e j ∧
        (0 < m ↔ i < j) := by
    induction fuel generalizing i with
    | zero =>
      have heq : i = j := by omega
      subst i
      exact ⟨0, rfl, by simp⟩
    | succ fuel ih =>
      rcases hij.lt_or_eq with hij | rfl
      · obtain ⟨k, hik, hk, hnext, hgap⟩ := data.exists_next_kept_exact he hi
        have hkj : k ≤ j := by
          by_contra! hlt
          exact hj (hgap j hij hlt)
        obtain ⟨m, hm, _⟩ := ih k hk hkj (by omega)
        exact ⟨m + 1, by rw [iterate_succ_apply, hnext, hm], by simp [hij]⟩
      · exact ⟨0, rfl, by simp⟩
  exact aux (j - i).toNat i hi hij (by omega)

/-- A physical finite contour in the original field remains literally
the same contour after the scan has separated the ray's omitted gaps. -/
theorem OmittedIntervals.forwardOrbit_preserves_periodic {ω : Config} {e d : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (hd : Periodic ω d) (n : ℕ) :
    (successor data.field)^[n] d = (successor ω)^[n] d := by
  simpa only [orbit, zpow_natCast, Equiv.Perm.coe_pow]
    using data.preserves_periodic_orbit he hd (n : ℤ)

theorem OmittedIntervals.periodic_preserves_period {ω : Config} {e d : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (hd : Periodic ω d) :
    Periodic data.field d := by
  obtain ⟨n, hn, hc⟩ := hd
  exact ⟨n, hn, (data.forwardOrbit_preserves_periodic he ⟨n, hn, hc⟩ n).trans hc⟩


theorem OmittedIntervals.exists_previous_kept {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) {k : ℤ}
    (hk : ¬ data.Removed k) :
    ∃ j < k, ¬ data.Removed j ∧ successor data.field (orbit ω e j) = orbit ω e k := by
  by_cases hPrev : data.Removed (k - 1)
  · obtain ⟨p, hp₁, hp₂⟩ := hPrev
    have hpEnd : p.val.2 = k := by
      by_contra hne
      exact hk ⟨p, by omega, by omega⟩
    have hp := data.ordered p p.property
    exact ⟨p.val.1 - 1, by omega, data.kept_before_base p,
      hpEnd ▸ data.next_retained he p⟩
  · exact ⟨k - 1, by omega, hPrev,
      data.next_kept_eq_of_no_kept_between he hPrev hk (by omega) (fun l hl hr ↦ by omega)⟩

/-- The separated trajectory visits only kept darts in both directions,
including at negative separated times. -/
theorem OmittedIntervals.orbit_eq_kept {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) {k : ℤ}
    (hk : ¬ data.Removed k) (n : ℤ) :
    ∃ j : ℤ, ¬ data.Removed j ∧ orbit data.field (orbit ω e k) n = orbit ω e j := by
  induction n using Int.induction_on with
  | zero => exact ⟨k, hk, by simp [orbit]⟩
  | succ n ih =>
    obtain ⟨j, hj, hEq⟩ := ih
    obtain ⟨l, _, hl, hs⟩ := data.exists_next_kept he hj
    exact ⟨l, hl, by rw [orbit_add_one, hEq, hs]⟩
  | pred n ih =>
    obtain ⟨j, hj, hEq⟩ := ih
    obtain ⟨l, _, hl, hs⟩ := data.exists_previous_kept he hj
    refine ⟨l, hl, (successor data.field).injective ?_⟩
    rw [← orbit_add_one, sub_add_cancel, hEq, hs]


end Lorentz.UniqueRay
