module

public import Lorentz.UniqueRay.Fiber

@[expose] public section

namespace Lorentz.UniqueRay

/-- A gap removes darts numbered from the first index up to, and
excluding, the second. The two endpoint passages have the same vertex.
The intervals of passage indices are disjoint. -/
structure OmittedIntervals (ω : Config) (e : Dart) where
  gaps : Finset (ℤ × ℤ)
  ordered : ∀ p ∈ gaps, p.1 < p.2
  closed : ∀ p ∈ gaps, (orbit ω e p.1).tail = (orbit ω e p.2).tail
  disjoint : ∀ p ∈ gaps, ∀ t ∈ gaps, p ≠ t →
    Disjoint (Set.Icc p.1 p.2) (Set.Icc t.1 t.2)

def OmittedIntervals.base {ω : Config} {e : Dart} (data : OmittedIntervals ω e)
    (p : ↥data.gaps) : Vertex :=
  (orbit ω e p.val.1).tail

theorem OmittedIntervals.base_injective {ω : Config} {e : Dart} (data : OmittedIntervals ω e)
    (he : ¬ Periodic ω e) : Function.Injective data.base := by
  intro p t h
  by_contra hne
  have hdis := data.disjoint p p.property t t.property (fun he ↦ hne (Subtype.ext he))
  rcases orbit_visit_only_two he (data.ordered p p.property).ne rfl
    (data.closed p p.property).symm h.symm with hh | hh
  · exact Set.disjoint_left.mp hdis
      (by rw [hh]; exact ⟨le_rfl, (data.ordered p p.property).le⟩)
      ⟨le_rfl, (data.ordered t t.property).le⟩
  · exact Set.disjoint_left.mp hdis
      (by rw [hh]; exact ⟨(data.ordered p p.property).le, le_rfl⟩)
      ⟨le_rfl, (data.ordered t t.property).le⟩

open scoped Classical in
noncomputable def OmittedIntervals.field {ω : Config} {e : Dart} (data : OmittedIntervals ω e) :
    Config := fun x ↦
  if h : ∃ p : ↥data.gaps, data.base p = x then
    let p := (Classical.choose h).val
    Surgery.pairingFor (orbit ω e (p.1 - 1)).direction.opposite (orbit ω e p.2).direction
  else ω x

theorem OmittedIntervals.field_at_base {ω : Config} {e : Dart} (data : OmittedIntervals ω e)
    (he : ¬ Periodic ω e) (p : ↥data.gaps) :
    data.field (data.base p) =
      Surgery.pairingFor (orbit ω e (p.val.1 - 1)).direction.opposite
        (orbit ω e p.val.2).direction := by
  classical
  have hx : ∃ t : ↥data.gaps, data.base t = data.base p := ⟨p, rfl⟩
  rw [OmittedIntervals.field, dite_eq_left hx,
    data.base_injective he (Classical.choose_spec hx)]

theorem OmittedIntervals.field_eq_at_interior {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (p : ↥data.gaps)
    {k : ℤ} (hlo : p.val.1 < k) (hhi : k < p.val.2) :
    data.field (orbit ω e k).tail = ω (orbit ω e k).tail := by
  classical
  unfold OmittedIntervals.field
  refine dite_eq_right ?_
  rintro ⟨t, ht⟩
  have hordered := data.ordered t t.property
  rcases orbit_visit_only_two he hordered.ne rfl (data.closed t t.property).symm ht.symm with h | h
  · have hne : p.val ≠ t.val := by
      intro e
      have heq := congrArg Prod.fst e
      omega
    exact Set.disjoint_left.mp (data.disjoint p p.property t t.property hne)
      ⟨hlo.le, hhi.le⟩ ⟨h.ge, h ▸ hordered.le⟩
  · have hne : p.val ≠ t.val := by
      intro e
      have heq := congrArg Prod.snd e
      omega
    exact Set.disjoint_left.mp (data.disjoint p p.property t t.property hne)
      ⟨hlo.le, hhi.le⟩ ⟨h.symm ▸ hordered.le, h.le⟩

private theorem OmittedIntervals.port_directions_ne {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (p : ↥data.gaps)
    {a b : ℤ × Bool} (ha : a.1 = p.val.1 ∨ a.1 = p.val.2)
    (hb : b.1 = p.val.1 ∨ b.1 = p.val.2) (hne : a ≠ b) :
    (passagePort ω e a.1 a.2).direction ≠ (passagePort ω e b.1 b.2).direction := by
  intro hd
  apply hne
  apply passagePort_injective he
  apply Dart.ext _ hd
  rw [passagePort_tail, passagePort_tail]
  have hclosed := data.closed p p.property
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, hclosed]

theorem OmittedIntervals.next_retained {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (p : ↥data.gaps) :
    successor data.field (orbit ω e (p.val.1 - 1)) = orbit ω e p.val.2 := by
  have ht : (orbit ω e (p.val.1 - 1)).head = data.base p := by
    rw [← successor_tail ω, ← orbit_add_one, sub_add_cancel]
    rfl
  apply Dart.ext (ht.trans (data.closed p p.property)) _
  change (data.field (orbit ω e (p.val.1 - 1)).head).mate _ = _
  rw [ht, data.field_at_base he]
  apply Surgery.pairingFor_mate
  exact data.port_directions_ne he p (a := (p.val.1, true)) (b := (p.val.2, false))
    (Or.inl rfl) (Or.inr rfl) (by simp)

theorem OmittedIntervals.next_closes_gap {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (p : ↥data.gaps) :
    successor data.field (orbit ω e (p.val.2 - 1)) = orbit ω e p.val.1 := by
  have ht : (orbit ω e (p.val.2 - 1)).head = data.base p := by
    rw [← successor_tail ω, ← orbit_add_one, sub_add_cancel]
    exact (data.closed p p.property).symm
  apply Dart.ext ht _
  change (data.field (orbit ω e (p.val.2 - 1)).head).mate _ = _
  rw [ht, data.field_at_base he]
  have hpos := (data.ordered p p.property).ne
  refine Surgery.pairingFor_complement ?_ ?_ ?_ ?_ ?_ ?_
  · exact data.port_directions_ne he p (a := (p.val.1, true)) (b := (p.val.2, false))
      (Or.inl rfl) (Or.inr rfl) (by simp)
  · exact data.port_directions_ne he p (a := (p.val.1, true)) (b := (p.val.2, true))
      (Or.inl rfl) (Or.inr rfl) (by simp [hpos])
  · exact data.port_directions_ne he p (a := (p.val.1, true)) (b := (p.val.1, false))
      (Or.inl rfl) (Or.inl rfl) (by simp)
  · exact data.port_directions_ne he p (a := (p.val.2, false)) (b := (p.val.2, true))
      (Or.inr rfl) (Or.inr rfl) (by simp)
  · exact data.port_directions_ne he p (a := (p.val.2, false)) (b := (p.val.1, false))
      (Or.inr rfl) (Or.inl rfl) (by simp [Ne.symm hpos])
  · exact data.port_directions_ne he p (a := (p.val.2, true)) (b := (p.val.1, false))
      (Or.inr rfl) (Or.inl rfl) (by simp)

theorem OmittedIntervals.iterate_inside_gap {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (p : ↥data.gaps)
    (j : ℕ) (hj : p.val.1 + (j : ℤ) < p.val.2) :
    (successor data.field)^[j] (orbit ω e p.val.1) = orbit ω e (p.val.1 + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have ha : (orbit ω e (p.val.1 + j)).head = (orbit ω e (p.val.1 + (j + 1 : ℕ))).tail := by
      rw [← successor_tail ω, ← orbit_add_one]
      push_cast
      ring_nf
    have hb : data.field (orbit ω e (p.val.1 + j)).head =
        ω (orbit ω e (p.val.1 + j)).head := by
      rw [ha]
      exact data.field_eq_at_interior he p (by omega) hj
    have hc : successor data.field (orbit ω e (p.val.1 + j)) =
        successor ω (orbit ω e (p.val.1 + j)) := by
      apply Dart.ext
      · rfl
      · change (data.field (orbit ω e (p.val.1 + j)).head).mate _ =
          (ω (orbit ω e (p.val.1 + j)).head).mate _
        rw [hb]
    rw [hc, ← orbit_add_one]
    push_cast
    ring_nf

theorem OmittedIntervals.iterate_gap_length {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (p : ↥data.gaps) :
    (successor data.field)^[(p.val.2 - p.val.1).toNat] (orbit ω e p.val.1) =
      orbit ω e p.val.1 := by
  let l := (p.val.2 - p.val.1).toNat
  have hlpos := data.ordered p p.property
  have hl : (l : ℤ) = p.val.2 - p.val.1 := Int.toNat_of_nonneg (by omega)
  have htime : p.val.1 + ((l - 1 : ℕ) : ℤ) = p.val.2 - 1 := by omega
  change (successor data.field)^[l] (orbit ω e p.val.1) = _
  conv_lhs => rw [show l = (l - 1) + 1 by omega, Function.iterate_succ_apply']
  rw [data.iterate_inside_gap he p (l - 1) (by omega), htime]
  exact data.next_closes_gap he p

theorem OmittedIntervals.periodic_gap {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (p : ↥data.gaps) :
    Periodic data.field (orbit ω e p.val.1) := by
  have h := data.ordered p p.property
  exact ⟨(p.val.2 - p.val.1).toNat, by omega, data.iterate_gap_length he p⟩

/-- The complete released circuit consists of precisely the darts of
its omitted interval, in their original orientation. -/
theorem OmittedIntervals.forwardOrbit_gap_eq {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (p : ↥data.gaps) :
    Set.range (fun n : ℕ ↦ (successor data.field)^[n] (orbit ω e p.val.1)) =
      (orbit ω e) '' Set.Ico p.val.1 p.val.2 := by
  let l := (p.val.2 - p.val.1).toNat
  have hpos := data.ordered p p.property
  have hl : (l : ℤ) = p.val.2 - p.val.1 := Int.toNat_of_nonneg (by omega)
  have hp : Function.IsPeriodicPt (successor data.field) l (orbit ω e p.val.1) :=
    data.iterate_gap_length he p
  ext d
  constructor
  · rintro ⟨n, rfl⟩
    have hn : n % l < l := Nat.mod_lt _ (by omega)
    refine ⟨p.val.1 + (n % l : ℕ), ⟨by omega, by omega⟩, ?_⟩
    exact (data.iterate_inside_gap he p (n % l) (by omega)).symm.trans (hp.iterate_mod_apply n)
  · rintro ⟨i, hi, rfl⟩
    change p.val.1 ≤ i ∧ i < p.val.2 at hi
    let n := (i - p.val.1).toNat
    have hn : (n : ℤ) = i - p.val.1 := Int.toNat_of_nonneg (by omega)
    refine ⟨n, ?_⟩
    change (successor data.field)^[n] (orbit ω e p.val.1) = orbit ω e i
    rw [data.iterate_inside_gap he p n (by omega), show p.val.1 + (n : ℤ) = i by omega]

/-- A gap base uses all four ports of the original double ray. No
original finite circuit can read a pairing at a changed base. -/
theorem OmittedIntervals.nonperiodic_at_base {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (p : ↥data.gaps)
    {d : Dart} (hd : d.tail = data.base p) : ¬ Periodic ω d := by
  let time (b : Bool) := if b then p.val.1 else p.val.2
  let port (b : Bool × Bool) := passagePort ω e (time b.1) b.2
  have htime (b : Bool) : time b = p.val.1 ∨ time b = p.val.2 := by
    cases b <;> simp [time]
  have htail (b : Bool × Bool) : (port b).tail = data.base p := by
    change (passagePort ω e (time b.1) b.2).tail = _
    rw [passagePort_tail]
    rcases htime b.1 with h | h
    · rw [h]
      rfl
    · rw [h]
      exact (data.closed p p.property).symm
  have hinj : Function.Injective fun b ↦ (port b).direction := by
    intro a b h
    have hab := @passagePort_injective ω e he (time a.1, a.2) (time b.1, b.2)
      (Dart.ext ((htail a).trans (htail b).symm) h)
    have hx := congrArg Prod.fst hab
    have hy := congrArg Prod.snd hab
    have ht : Function.Injective time := by
      intro u v huv
      cases u <;> cases v <;> simp [time] at huv ⊢ <;> have hp := data.ordered p p.property <;> omega
    exact Prod.ext (ht hx) hy
  have hbij := (Fintype.bijective_iff_injective_and_card
    (fun b ↦ (port b).direction)).mpr ⟨hinj, by decide⟩
  obtain ⟨b, hb⟩ := hbij.surjective d.direction
  have hd' : d = port b := Dart.ext (hd.trans (htail b).symm) hb.symm
  rw [hd']
  rcases b with ⟨i, j⟩
  cases j
  · exact fun h ↦ he ((periodic_orbit_iff ω e (time i)).mp h)
  · exact fun h ↦ he ((periodic_orbit_iff ω e (time i - 1)).mp ((periodic_reverse ω _).mp h))

theorem OmittedIntervals.preserves_periodic_orbit {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e)
    {d : Dart} (hp : Periodic ω d) (n : ℤ) :
    orbit data.field d n = orbit ω d n := by
  have hfield (k : ℤ) : data.field (orbit ω d k).tail = ω (orbit ω d k).tail := by
    classical
    unfold OmittedIntervals.field
    refine dite_eq_right ?_
    rintro ⟨p, h⟩
    exact data.nonperiodic_at_base he p h.symm ((periodic_orbit_iff ω d k).mpr hp)
  have hnext (k : ℤ) : successor data.field (orbit ω d k) = orbit ω d (k + 1) := by
    have hh : (orbit ω d k).head = (orbit ω d (k + 1)).tail := by
      rw [orbit_add_one, successor_tail]
    rw [orbit_add_one]
    apply Dart.ext
    · rfl
    · change (data.field (orbit ω d k).head).mate _ = (ω (orbit ω d k).head).mate _
      rw [hh, hfield]
  have hzero : orbit data.field d 0 = orbit ω d 0 := by simp [orbit]
  induction n using Int.induction_on with
  | zero => exact hzero
  | succ n ih => exact (orbit_add_one data.field d n).trans (ih ▸ hnext n)
  | pred n ih =>
    apply (successor data.field).injective
    rw [← orbit_add_one, sub_add_cancel, hnext, sub_add_cancel, ih]


def OmittedIntervals.Removed {ω : Config} {e : Dart} (data : OmittedIntervals ω e) (k : ℤ) :
    Prop := ∃ p : ↥data.gaps, p.val.1 ≤ k ∧ k < p.val.2

theorem OmittedIntervals.periodic_of_removed {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) {k : ℤ}
    (hk : data.Removed k) : Periodic data.field (orbit ω e k) := by
  obtain ⟨p, hlo, hhi⟩ := hk
  let j := (k - p.val.1).toNat
  have hj : (j : ℤ) = k - p.val.1 := Int.toNat_of_nonneg (by omega)
  have ha := data.iterate_inside_gap he p j (by omega)
  rw [show p.val.1 + (j : ℤ) = k by omega] at ha
  rw [← ha, ← Equiv.Perm.coe_pow, ← zpow_natCast]
  exact (periodic_orbit_iff data.field (orbit ω e p.val.1) (j : ℤ)).mpr
    (data.periodic_gap he p)

/-- On each kept dart, the new successor advances to a later kept dart.
It skips the entire omitted interval at an insertion base. -/
theorem OmittedIntervals.exists_next_kept_exact {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) {k : ℤ}
    (hk : ¬ data.Removed k) :
    ∃ j > k, ¬ data.Removed j ∧ successor data.field (orbit ω e k) = orbit ω e j ∧
      ∀ l, k < l → l < j → data.Removed l := by
  classical
  by_cases hn : ∃ p : ↥data.gaps, p.val.1 = k + 1
  · obtain ⟨p, hp⟩ := hn
    have horder := data.ordered p p.property
    refine ⟨p.val.2, by omega, ?_, ?_, fun l hlo hhi ↦ ⟨p, by omega, hhi⟩⟩
    · rintro ⟨t, ht₁, ht₂⟩
      have hne : p.val ≠ t.val := by
        intro h
        have hv := congrArg Prod.snd h
        omega
      exact Set.disjoint_left.mp (data.disjoint p p.property t t.property hne)
        ⟨horder.le, le_rfl⟩ ⟨ht₁, ht₂.le⟩
    · have heq := data.next_retained he p
      rw [hp, add_sub_cancel_right] at heq
      exact heq
  · refine ⟨k + 1, by omega, ?_, ?_, fun l hlo hhi ↦ by omega⟩
    · rintro ⟨p, hp₁, hp₂⟩
      have hne : p.val.1 ≠ k + 1 := fun h ↦ hn ⟨p, h⟩
      exact hk ⟨p, by omega, by omega⟩
    · have ht : (orbit ω e k).head = (orbit ω e (k + 1)).tail := by
        rw [orbit_add_one, successor_tail]
      have hu : data.field (orbit ω e k).head = ω (orbit ω e k).head := by
        rw [ht, OmittedIntervals.field]
        refine dite_eq_right ?_
        rintro ⟨p, hp⟩
        have horder := data.ordered p p.property
        rcases orbit_visit_only_two he horder.ne rfl (data.closed p p.property).symm hp.symm with h | h
        · exact hn ⟨p, h.symm⟩
        · exact hk ⟨p, by omega, by omega⟩
      rw [orbit_add_one]
      apply Dart.ext
      · rfl
      · change (data.field (orbit ω e k).head).mate _ = (ω (orbit ω e k).head).mate _
        rw [hu]

theorem OmittedIntervals.exists_next_kept {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) {k : ℤ}
    (hk : ¬ data.Removed k) :
    ∃ j > k, ¬ data.Removed j ∧ successor data.field (orbit ω e k) = orbit ω e j := by
  obtain ⟨j, hj, hjKeep, hstep, _⟩ := data.exists_next_kept_exact he hk
  exact ⟨j, hj, hjKeep, hstep⟩

/-- The separated field visits the kept original darts in precisely
their original order. -/
theorem OmittedIntervals.next_kept_eq_of_no_kept_between {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) {i j : ℤ}
    (hi : ¬ data.Removed i) (hj : ¬ data.Removed j) (hij : i < j)
    (hbetween : ∀ k, i < k → k < j → data.Removed k) :
    successor data.field (orbit ω e i) = orbit ω e j := by
  obtain ⟨j', hi', hKeep, hnext, hgap⟩ := data.exists_next_kept_exact he hi
  rcases lt_trichotomy j j' with h | rfl | h
  · exact (hj (hgap j hij h)).elim
  · exact hnext
  · exact (hKeep (hbetween j' hi' h)).elim

theorem OmittedIntervals.nonperiodic_of_kept {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) {k : ℤ}
    (hk : ¬ data.Removed k) : ¬ Periodic data.field (orbit ω e k) := by
  have ht (n : ℕ) : ∃ j : ℤ, k + (n : ℤ) ≤ j ∧ ¬ data.Removed j ∧
      (successor data.field)^[n] (orbit ω e k) = orbit ω e j := by
    induction n with
    | zero => exact ⟨k, by simp, hk, rfl⟩
    | succ n ih =>
      obtain ⟨j, hj, hkeep, hiter⟩ := ih
      obtain ⟨l, hl, hnext, hstep⟩ := data.exists_next_kept he hkeep
      refine ⟨l, by omega, hnext, ?_⟩
      rw [Function.iterate_succ_apply', hiter, hstep]
  rintro ⟨n, hn, hp⟩
  obtain ⟨j, hj, _, heq⟩ := ht n
  have hsame : j = k := orbit_bond_injective he (congrArg Dart.bond (heq.symm.trans hp))
  omega

/-- Separating any admissible finite family of omitted intervals classifies
every dart on the original double ray by whether its index was omitted. -/
theorem OmittedIntervals.periodic_iff_removed {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (k : ℤ) :
    Periodic data.field (orbit ω e k) ↔ data.Removed k :=
  ⟨fun hp ↦ by by_contra h; exact data.nonperiodic_of_kept he h hp, data.periodic_of_removed he⟩


def OmittedIntervals.restrict {ω : Config} {e : Dart} (data : OmittedIntervals ω e)
    (sub : Finset (ℤ × ℤ)) (hsub : sub ⊆ data.gaps) : OmittedIntervals ω e where
  gaps := sub
  ordered p hp := data.ordered p (hsub hp)
  closed p hp := data.closed p (hsub hp)
  disjoint p hp t ht hne := data.disjoint p (hsub hp) t (hsub ht) hne

theorem OmittedIntervals.existsUnique_gap_of_removed {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) {k : ℤ} (hk : data.Removed k) :
    ∃! p : ↥data.gaps, p.val.1 ≤ k ∧ k < p.val.2 := by
  obtain ⟨p, hp₁, hp₂⟩ := hk
  refine ⟨p, ⟨hp₁, hp₂⟩, fun t ht ↦ ?_⟩
  by_contra hne
  have hd := data.disjoint t t.property p p.property (fun h ↦ hne (Subtype.ext h))
  exact Set.disjoint_left.mp hd ⟨ht.1, ht.2.le⟩ ⟨hp₁, hp₂.le⟩

/-- A single changed base releases the circuit containing a specified
omitted dart. Other original pairings are preserved. -/
theorem OmittedIntervals.exists_single_base_separation {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) {k : ℤ} (hk : data.Removed k) :
    ∃ p : ↥data.gaps, ∃ updated : Config,
      Periodic updated (orbit ω e k) ∧
      (∀ x, x ≠ data.base p → updated x = ω x) ∧
      updated (data.base p) =
        Surgery.pairingFor (orbit ω e (p.val.1 - 1)).direction.opposite
          (orbit ω e p.val.2).direction := by
  obtain ⟨p, hp₁, hp₂⟩ := hk
  let sub := data.restrict {p.val} (Finset.singleton_subset_iff.mpr p.property)
  let p' : ↥sub.gaps := ⟨p.val, Finset.mem_singleton_self _⟩
  refine ⟨p, sub.field, sub.periodic_of_removed he ⟨p', hp₁, hp₂⟩, ?_, ?_⟩
  · intro x hx
    classical
    unfold OmittedIntervals.field
    apply dite_eq_right
    rintro ⟨t, ht⟩
    have htval : t.val = p.val := Finset.mem_singleton.mp t.property
    apply hx
    change (orbit ω e t.val.1).tail = x at ht
    rw [htval] at ht
    exact ht.symm
  · exact sub.field_at_base he p'


noncomputable def OmittedIntervals.keptTimes {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (lo hi : ℤ) : List ℤ := by
  classical
  exact ((Finset.Icc lo hi).filter fun t ↦ ¬ data.Removed t).sort (· ≤ ·)

theorem OmittedIntervals.mem_keptTimes {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) {lo hi j : ℤ} :
    j ∈ data.keptTimes lo hi ↔ lo ≤ j ∧ j ≤ hi ∧ ¬ data.Removed j := by
  classical
  simp [OmittedIntervals.keptTimes, and_assoc]

/-- On a finite interval, its kept darts in chronological order form
the actual successor trace in the separated field. -/
theorem OmittedIntervals.follows_keptTimes {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (lo hi : ℤ) :
    TraceSegment.follows data.field ((data.keptTimes lo hi).map (orbit ω e)) := by
  classical
  let times := data.keptTimes lo hi
  have hsorted : times.Pairwise (· < ·) := by
    dsimp [times, OmittedIntervals.keptTimes]
    exact (Finset.sortedLT_sort _).pairwise
  change ((times.map (orbit ω e)).IsChain fun a b ↦ successor data.field a = b)
  rw [List.isChain_map, List.isChain_iff_getElem]
  intro i hi'
  let a := times[i]'(by omega)
  let b := times[i + 1]
  have ha := (data.mem_keptTimes.mp (List.getElem_mem (by omega : i < times.length)))
  have hb := (data.mem_keptTimes.mp (List.getElem_mem hi'))
  have hab : a < b := List.pairwise_iff_getElem.mp hsorted _ _ _ _ (by omega)
  change successor data.field (orbit ω e a) = orbit ω e b
  apply data.next_kept_eq_of_no_kept_between he ha.2.2 hb.2.2 hab
  intro k hk₁ hk₂
  by_contra hnot
  have hk : k ∈ times := data.mem_keptTimes.mpr ⟨by omega, by omega, hnot⟩
  obtain ⟨j, hj, hjk⟩ := List.mem_iff_getElem.mp hk
  have hji : i < j := by
    by_contra! hj'
    rcases lt_or_eq_of_le hj' with h | h
    · have h' : times[j] < times[i] := List.pairwise_iff_getElem.mp hsorted _ _ _ _ h
      change times[j] < a at h'
      rw [hjk] at h'
      omega
    · subst j
      have hh : a = k := hjk
      omega
  have hjj : j < i + 1 := by
    by_contra! hj'
    rcases lt_or_eq_of_le hj' with h | h
    · have h' : times[i + 1] < times[j] := List.pairwise_iff_getElem.mp hsorted _ _ _ _ h
      change b < times[j] at h'
      rw [hjk] at h'
      omega
    · have hh : b = k := by simpa only [← h] using hjk
      omega
  omega


/-- Tracing from any tagged dart of the released circuit recovers
exactly that circuit, independently of its position in the interval. -/
theorem OmittedIntervals.forwardOrbit_of_inside_gap_eq {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (p : ↥data.gaps) {k : ℤ}
    (hlo : p.val.1 ≤ k) (hhi : k < p.val.2) :
    Set.range (fun n : ℕ ↦ (successor data.field)^[n] (orbit ω e k)) =
      (orbit ω e) '' Set.Ico p.val.1 p.val.2 := by
  let l := (p.val.2 - p.val.1).toNat
  let t := (k - p.val.1).toNat
  have hl : (l : ℤ) = p.val.2 - p.val.1 := Int.toNat_of_nonneg (by omega)
  have ht : (t : ℤ) = k - p.val.1 := Int.toNat_of_nonneg (by omega)
  have ht' : t ≤ l := by omega
  have hf := data.iterate_inside_gap he p t (by omega)
  rw [show p.val.1 + (t : ℤ) = k by omega] at hf
  have hr : (successor data.field)^[(l - t)] (orbit ω e k) = orbit ω e p.val.1 := by
    rw [← hf, ← Function.iterate_add_apply, Nat.sub_add_cancel ht']
    exact data.iterate_gap_length he p
  rw [← data.forwardOrbit_gap_eq he p]
  apply Set.Subset.antisymm
  · rintro d ⟨n, rfl⟩
    refine ⟨n + t, ?_⟩
    change (successor data.field)^[n + t] (orbit ω e p.val.1) =
      (successor data.field)^[n] (orbit ω e k)
    rw [Function.iterate_add_apply, hf]
  · rintro d ⟨n, rfl⟩
    refine ⟨n + (l - t), ?_⟩
    change (successor data.field)^[n + (l - t)] (orbit ω e k) =
      (successor data.field)^[n] (orbit ω e p.val.1)
    rw [Function.iterate_add_apply, hr]


theorem OmittedIntervals.field_ne_at_base {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (p : ↥data.gaps) :
    data.field (data.base p) ≠ ω (data.base p) := by
  intro h
  let incoming := orbit ω e (p.val.1 - 1)
  have hTail : incoming.head = data.base p := by
    change (orbit ω e (p.val.1 - 1)).head = _
    rw [← successor_tail ω, ← orbit_add_one, sub_add_cancel]
    rfl
  have hsucc : successor data.field incoming = successor ω incoming := by
    apply Dart.ext
    · rfl
    · change (data.field incoming.head).mate _ = (ω incoming.head).mate _
      rw [hTail, h]
  have hOld : successor ω incoming = orbit ω e p.val.1 := by
    change successor ω (orbit ω e (p.val.1 - 1)) = _
    rw [← orbit_add_one, sub_add_cancel]
  have hNew := data.next_retained he p
  change successor data.field incoming = _ at hNew
  have heq := orbit_bond_injective he (congrArg Dart.bond (hOld.symm.trans (hsucc.symm.trans hNew)))
  exact (data.ordered p p.property).ne heq

end Lorentz.UniqueRay
