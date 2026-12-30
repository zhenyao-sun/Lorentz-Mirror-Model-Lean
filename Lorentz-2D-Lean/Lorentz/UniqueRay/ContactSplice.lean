module

public import Lorentz.UniqueRay.EnclosureMass
public import Lorentz.Surgery

@[expose] public section

namespace Lorentz.UniqueRay

open Function

/-- A directed finite circuit and an infinite trajectory use the two distinct
passages at the contact. The natural-time conditions assert that each uses
the contact once. -/
structure SingleContact (ω : Config) (incoming first : Dart) (length : ℕ) : Prop where
  length_pos : 0 < length
  infinite : ¬ Periodic ω incoming
  first_tail : first.tail = incoming.head
  cycle : (successor ω)^[length] first = first
  circuit_away : ∀ j : ℕ, j + 1 < length →
    ((successor ω)^[j] first).head ≠ incoming.head
  ray_away : ∀ j : ℕ, j ≠ 0 → ((successor ω)^[j] incoming).head ≠ incoming.head
  port_ne : incoming.direction.opposite ≠ first.direction
  exit_ne : (successor ω incoming).direction ≠ first.direction
  entry_return_ne : incoming.direction.opposite ≠
    ((successor ω)^[length - 1] first).direction.opposite
  exit_return_ne : (successor ω incoming).direction ≠
    ((successor ω)^[length - 1] first).direction.opposite

/-- The cross pairing enters the finite circuit and exits it along the
trajectory that originally used the other passage. -/
def contactSplice (ω : Config) (incoming first : Dart) : Config :=
  Surgery.switch ω incoming.head (Surgery.pairingFor incoming.direction.opposite first.direction)

theorem SingleContact.splice_enter {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) :
    successor (contactSplice ω incoming first) incoming = first :=
  Surgery.successor_switch_at ω _ _ incoming first rfl h.first_tail
    (Surgery.pairingFor_mate h.port_ne)

private theorem SingleContact.last_successor {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) :
    successor ω ((successor ω)^[n - 1] first) = first := by
  have hlen : n - 1 + 1 = n := by have := h.length_pos; omega
  calc
    _ = (successor ω)^[n - 1 + 1] first := (iterate_succ_apply' _ _ _).symm
    _ = first := hlen ▸ h.cycle

theorem SingleContact.splice_exit {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) :
    successor (contactSplice ω incoming first) ((successor ω)^[n - 1] first) =
      successor ω incoming := by
  have hreturn : ((successor ω)^[n - 1] first).head = incoming.head := by
    rw [← successor_tail ω, h.last_successor, h.first_tail]
  have hlast : ((successor ω)^[n - 1] first).direction.opposite ≠ first.direction := by
    calc
      _ ≠ (successor ω ((successor ω)^[n - 1] first)).direction :=
        (Pairing.mate_ne _ _).symm
      _ = first.direction := congrArg Dart.direction h.last_successor
  apply Surgery.successor_switch_at ω _ _ _ _ hreturn (successor_tail ω incoming)
  exact Surgery.pairingFor_complement h.port_ne h.entry_return_ne
    (Pairing.mate_ne _ _).symm hlast.symm h.exit_ne.symm h.exit_return_ne.symm

theorem SingleContact.splice_inside {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) {j : ℕ} (hj : j < n) :
    (successor (contactSplice ω incoming first))^[j] first = (successor ω)^[j] first := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih (by omega)]
    exact Surgery.successor_switch_eq_of_ne ω _ _ _ (h.circuit_away j hj)

theorem SingleContact.splice_after {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) (j : ℕ) :
    (successor (contactSplice ω incoming first))^[n + (j + 1)] incoming =
      (successor ω)^[j + 1] incoming := by
  have hn := h.length_pos
  induction j with
  | zero =>
    have htail :
        (successor (contactSplice ω incoming first))^[n] first = successor ω incoming := by
      calc
        _ = (successor (contactSplice ω incoming first))^[n - 1 + 1] first := by
          rw [show n - 1 + 1 = n by omega]
        _ = successor ω incoming := by
          rw [iterate_succ_apply', h.splice_inside (show n - 1 < n by omega), h.splice_exit]
    rw [Nat.add_zero, iterate_succ_apply, h.splice_enter, htail, iterate_one]
  | succ j ih =>
    rw [show n + (j + 1 + 1) = (n + (j + 1)) + 1 by omega,
      iterate_succ_apply', iterate_succ_apply', ih]
    exact Surgery.successor_switch_eq_of_ne ω _ _ _ (h.ray_away (j + 1) (by omega))

theorem SingleContact.splice_survives {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) :
    ¬ Periodic (contactSplice ω incoming first) incoming := by
  intro hp
  apply h.infinite
  rw [periodic_iff_finite_forwardOrbit] at hp ⊢
  refine (hp.insert incoming).subset ?_
  rintro d ⟨j, rfl⟩
  cases j with
  | zero => exact Set.mem_insert _ _
  | succ j => exact Set.mem_insert_of_mem _ ⟨n + (j + 1), h.splice_after j⟩

private theorem direction_eq_or_mate_of_ne {p : Pairing} {a b d : Direction}
    (hab : a ≠ b) (hamb : p.mate a ≠ b) (ha : d ≠ a) (hma : d ≠ p.mate a) :
    d = b ∨ d = p.mate b := by
  cases p <;> cases a <;> cases b <;> cases d <;> simp_all [Pairing.mate, Direction.opposite]

private theorem periodic_port_mate (ω : Config) (d : Dart) :
    Periodic ω (pairAtTail ω d) ↔ Periodic ω d := by
  rw [show pairAtTail ω d = successor ω d.reverse by
    change pairAtTail ω d = pairAtTail ω d.reverse.reverse
    rw [Dart.reverse_reverse]]
  have h : orbit ω d.reverse 1 = successor ω d.reverse := rfl
  rw [← h, periodic_orbit_iff, periodic_reverse]

/-- A physical finite circuit meeting a physical double ray uses the spare
passage at the contact. The least period traverses that passage once. -/
theorem singleContact_of_periodic {ω : Config} {incoming first : Dart}
    (hi : ¬ Periodic ω incoming) (hf : Periodic ω first)
    (hx : first.tail = incoming.head) :
    SingleContact ω incoming first (minimalPeriod (successor ω) first) := by
  let n := minimalPeriod (successor ω) first
  let p := ω incoming.head
  let a := incoming.direction.opposite
  let b := first.direction
  let last := (successor ω)^[n - 1] first
  have hn : 0 < n := minimalPeriod_pos_iff_mem_periodicPts.mpr hf
  have hc : (successor ω)^[n] first = first := isPeriodicPt_minimalPeriod _ _
  have hlast : successor ω last = first := by
    change successor ω ((successor ω)^[n - 1] first) = first
    rw [show successor ω ((successor ω)^[n - 1] first) =
      (successor ω)^[n - 1 + 1] first from (iterate_succ_apply' _ _ _).symm,
      show n - 1 + 1 = n by omega, hc]
  have hlastTail : last.head = incoming.head := by rw [← successor_tail ω, hlast, hx]
  have hlastPort : last.direction.opposite = p.mate b := by
    have hd : p.mate last.direction.opposite = b := by
      have hd := congrArg Dart.direction hlast
      change (ω last.head).mate last.direction.opposite = b at hd
      simpa only [hlastTail] using hd
    rw [← hd, Pairing.mate_mate]
  have hportA : ¬ Periodic ω ⟨incoming.head, a⟩ := (periodic_reverse ω incoming).not.mpr hi
  have hportMA : ¬ Periodic ω ⟨incoming.head, p.mate a⟩ :=
    (periodic_port_mate ω incoming.reverse).not.mpr hportA
  have hportB : Periodic ω ⟨incoming.head, b⟩ := by
    convert hf using 1
    exact Dart.ext hx.symm rfl
  have hportMB : Periodic ω ⟨incoming.head, p.mate b⟩ :=
    (periodic_port_mate ω ⟨incoming.head, b⟩).mpr hportB
  have hne {d₁ d₂ : Direction} (h₁ : ¬ Periodic ω ⟨incoming.head, d₁⟩)
      (h₂ : Periodic ω ⟨incoming.head, d₂⟩) : d₁ ≠ d₂ := fun h ↦ h₁ (h ▸ h₂)
  refine ⟨hn, hi, hx, hc, ?_, ?_, hne hportA hportB, hne hportMA hportB, ?_, ?_⟩
  · intro j hj hsite
    let dj := (successor ω)^[j] first
    have hper : Periodic ω dj.reverse := by
      apply (periodic_reverse ω dj).mpr
      exact ⟨n, hn, (isPeriodicPt_minimalPeriod (successor ω) first).apply_iterate j⟩
    let d := dj.direction.opposite
    have hd : Periodic ω ⟨incoming.head, d⟩ := by
      change dj.head = incoming.head at hsite
      simpa only [Dart.reverse, hsite] using hper
    rcases direction_eq_or_mate_of_ne (hne hportA hportB) (hne hportMA hportB)
      (hne hportA hd).symm (hne hportMA hd).symm with hb | hb
    · have hrev : dj.reverse = first := Dart.ext (hsite.trans hx.symm) hb
      have hdrev := congrArg Dart.reverse hrev
      exact iterate_ne_reverse ω j first (by simpa only [Dart.reverse_reverse] using hdrev)
    · have hrev : dj.reverse = last.reverse := Dart.ext (hsite.trans hlastTail.symm)
        (hb.trans hlastPort.symm)
      have hEq : dj = last := by simpa using congrArg Dart.reverse hrev
      have hidx := (iterate_eq_iterate_iff_of_lt_minimalPeriod
        (show j < n by omega) (show n - 1 < n by omega)).mp hEq
      omega
  · intro j hj hsite
    let dj := (successor ω)^[j] incoming
    have hnonper : ¬ Periodic ω dj.reverse := by
      intro hperiodic
      apply hi
      have hnat : orbit ω incoming (j : ℤ) = dj := by
        rw [orbit, zpow_natCast, Equiv.Perm.coe_pow]
      apply (periodic_orbit_iff ω incoming (j : ℤ)).mp
      rw [hnat]
      exact (periodic_reverse ω dj).mp hperiodic
    let d := dj.direction.opposite
    have hd : ¬ Periodic ω ⟨incoming.head, d⟩ := by
      change dj.head = incoming.head at hsite
      simpa only [Dart.reverse, hsite] using hnonper
    rcases direction_eq_or_mate_of_ne (hne hportA hportB).symm
      (hne hportA hportMB).symm (hne hd hportB) (hne hd hportMB) with ha | ha
    · have hEq : dj.reverse = incoming.reverse := Dart.ext hsite ha
      have hnat : orbit ω incoming (j : ℤ) = dj := by
        rw [orbit, zpow_natCast, Equiv.Perm.coe_pow]
      have hnj : (j : ℤ) = 0 := orbit_bond_injective hi (by
        change (orbit ω incoming (j : ℤ)).bond = (orbit ω incoming 0).bond
        rw [hnat, show orbit ω incoming 0 = incoming by simp [orbit]]
        congr 1
        simpa using congrArg Dart.reverse hEq)
      omega
    · have hEq : dj.reverse = successor ω incoming := Dart.ext hsite ha
      have hj' : j - 1 + 1 = j := by omega
      have hrev : (successor ω)^[j - 1] (successor ω incoming) =
          (successor ω incoming).reverse := by
        rw [← iterate_succ_apply, show (j - 1).succ = j from hj']
        simpa using congrArg Dart.reverse hEq
      exact iterate_ne_reverse ω (j - 1) (successor ω incoming) hrev
  · rw [show ((successor ω)^[n - 1] first).direction.opposite = p.mate b from hlastPort]
    exact hne hportA hportMB
  · rw [show ((successor ω)^[n - 1] first).direction.opposite = p.mate b from hlastPort]
    exact hne hportMA hportMB

private theorem orbit_nat_eq (ω : Config) (e : Dart) (j : ℕ) :
    orbit ω e (j : ℤ) = (successor ω)^[j] e := by
  rw [orbit, zpow_natCast, Equiv.Perm.coe_pow]

/-- The original backward trajectory starting at the contact never
returns there, because the finite circuit uses the other passage. -/
theorem SingleContact.ray_away_before {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) (k : ℕ) :
    ((successor ω)^[k] incoming.reverse).head ≠ incoming.head := by
  let back := (successor ω incoming).reverse
  have hbackHead : back.head = incoming.head := by
    rw [Dart.head_reverse, successor_tail ω]
  have hbackSucc : successor ω back = incoming.reverse := by
    rw [show back = (successor ω).symm incoming.reverse from reverse_successor ω incoming,
      Equiv.apply_symm_apply]
  have hback : ¬ Periodic ω back := by
    unfold back
    rw [periodic_reverse, ← show orbit ω incoming 1 = successor ω incoming from rfl,
      periodic_orbit_iff]
    exact h.infinite
  have hrev := singleContact_of_periodic hback ⟨n, h.length_pos, h.cycle⟩
    (h.first_tail.trans hbackHead.symm)
  rw [← hbackSucc, ← iterate_succ_apply, ← hbackHead]
  exact hrev.ray_away (k + 1) (by omega)

/-- The backward half of the old trajectory is unchanged. -/
theorem SingleContact.splice_before {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) (j : ℕ) :
    orbit (contactSplice ω incoming first) incoming (-(j : ℤ)) =
      orbit ω incoming (-(j : ℤ)) := by

  have hEq (k : ℕ) : (successor (contactSplice ω incoming first))^[k] incoming.reverse =
      (successor ω)^[k] incoming.reverse := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      exact Surgery.successor_switch_eq_of_ne ω _ _ _ (h.ray_away_before k)
  have hEq' : orbit (contactSplice ω incoming first) incoming.reverse (j : ℤ) =
      orbit ω incoming.reverse (j : ℤ) := by simpa only [orbit_nat_eq] using hEq j
  rw [orbit_of_reverse, orbit_of_reverse] at hEq'
  simpa only [Dart.reverse_reverse] using congrArg Dart.reverse hEq'

/-- Every dart of the original directed double ray also occurs on the
new directed double ray, after the corresponding time shift. -/
theorem SingleContact.splice_keeps_orbit {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) (i : ℤ) :
    ∃ k : ℤ, orbit (contactSplice ω incoming first) incoming k = orbit ω incoming i := by
  cases i with
  | ofNat j =>
    cases j with
    | zero => exact ⟨0, by simp [orbit]⟩
    | succ j =>
      refine ⟨((n + (j + 1) : ℕ) : ℤ), ?_⟩
      change _ = orbit ω incoming ((j + 1 : ℕ) : ℤ)
      simpa only [orbit_nat_eq] using h.splice_after j
  | negSucc j =>
    refine ⟨Int.negSucc j, ?_⟩
    simpa only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one] using h.splice_before (j + 1)


theorem SingleContact.splice_walk {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) :
    orbitWalk (contactSplice ω incoming first) incoming 1 n = orbitWalk ω first 0 n := by
  unfold orbitWalk
  apply List.map_congr_left
  intro j hj
  have hjn := List.mem_range.mp hj
  rw [← show ((j + 1 : ℕ) : ℤ) = 1 + (j : ℤ) by push_cast; omega,
    zero_add, orbit_nat_eq, orbit_nat_eq, iterate_succ_apply,
    h.splice_enter, h.splice_inside hjn]

theorem SingleContact.splice_mem_remoteOddInterval {ω : Config} {incoming first : Dart} {n : ℕ}
    (h : SingleContact ω incoming first n) (f : Vertex) (r : ℕ)
    (hDis : Disjoint (walkVertices (orbitWalk ω first 0 n)) (square 0 r))
    (hOdd : eastRayIndex (orbitWalk ω first 0 n) f ≠ 0) :
    contactSplice ω incoming first ∈ RemoteOddInterval incoming f r := by
  refine ⟨h.splice_survives, 1, n, ?_, ?_, ?_⟩
  · have hend := h.splice_after 0
    change (successor (contactSplice ω incoming first))^[n + 1] incoming =
      successor ω incoming at hend
    have htime : ((1 : ℤ) + (n : ℤ)) = ((n + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [htime, orbit_nat_eq, hend, successor_tail ω]
    rw [← zero_add (1 : ℤ), orbit_add_one]
    simp [orbit, successor_tail]
  · rw [h.splice_walk]
    exact hDis
  · rw [h.splice_walk]
    exact hOdd

/-- A remote interval can be witnessed from any directed dart on its infinite
orbit, with its initial time translated by the change of root. -/
theorem remoteOddInterval_orbit_iff (ω : Config) (e : Dart) (i : ℤ) (f : Vertex) (r : ℕ) :
    ω ∈ RemoteOddInterval (orbit ω e i) f r ↔ ω ∈ RemoteOddInterval e f r := by
  have hs := orbit_from_orbit ω e i
  have hw (j : ℤ) (n : ℕ) :
      orbitWalk ω (orbit ω e i) j n = orbitWalk ω e (i + j) n := by
    unfold orbitWalk
    apply List.map_congr_left
    intro k _
    rw [hs, add_assoc]
  constructor
  · rintro ⟨hne, j, n, hclose, hDis, hOdd⟩
    refine ⟨fun hp ↦ hne ((periodic_orbit_iff ω e i).mpr hp), i + j, n, ?_, ?_, ?_⟩
    · simpa only [hs, ← add_assoc] using hclose
    · simpa only [hw] using hDis
    · simpa only [hw] using hOdd
  · rintro ⟨hne, j, n, hclose, hDis, hOdd⟩
    refine ⟨fun hp ↦ hne ((periodic_orbit_iff ω e i).mp hp), j - i, n, ?_, ?_, ?_⟩
    all_goals have hj : i + (j - i) = j := by omega
    · simpa only [hs, ← add_assoc, hj] using hclose
    · simpa only [hw, hj] using hDis
    · simpa only [hw, hj] using hOdd

/-- The inserted interval is witnessed at every original directed root,
including roots on the half before the contact. -/
theorem SingleContact.splice_mem_remoteOddInterval_of_orbit {ω : Config}
    {incoming first : Dart} {n : ℕ} (h : SingleContact ω incoming first n)
    (i : ℤ) (f : Vertex) (r : ℕ)
    (hDis : Disjoint (walkVertices (orbitWalk ω first 0 n)) (square 0 r))
    (hOdd : eastRayIndex (orbitWalk ω first 0 n) f ≠ 0) :
    contactSplice ω incoming first ∈ RemoteOddInterval (orbit ω incoming i) f r := by
  obtain ⟨k, hk⟩ := h.splice_keeps_orbit i
  rw [← hk]
  exact (remoteOddInterval_orbit_iff _ _ _ _ _).mpr
    (h.splice_mem_remoteOddInterval f r hDis hOdd)


end Lorentz.UniqueRay
