module

public import Lorentz.ClosedTrailPhysical
public import Lorentz.UniqueRay.ContactSplice

@[expose] public section

namespace Lorentz.UniqueRay

open Geometry Function Filter

theorem closedTrail_index_eq_eastRayIndex (C : ClosedBondTrail) (f : Vertex) :
    C.index f = eastRayIndex C.darts f := rfl

theorem closedTrail_vertices_eq_walkVertices (C : ClosedBondTrail) :
    C.vertices = walkVertices C.darts := by
  classical
  simp only [ClosedBondTrail.vertices, walkVertices, List.toFinset_append]

theorem closedTrail_leftDualFace_eq_leftFace (e : Dart) : leftDualFace e = leftFace e := by
  cases e with
  | mk v d => cases d <;> rfl

theorem minimalPeriod_eq_find_return (ω : Config) (e : Dart) (h : Periodic ω e) :
    minimalPeriod (successor ω) e = Nat.find h := by
  apply le_antisymm
  · exact IsPeriodicPt.minimalPeriod_le (Nat.find_spec h).1 (Nat.find_spec h).2
  · exact Nat.find_min' h ⟨minimalPeriod_pos_iff_mem_periodicPts.mpr h,
      isPeriodicPt_minimalPeriod _ _⟩

theorem physicalDartPrefix_eq_orbitWalk (ω : Config) (e : Dart) (n : ℕ) :
    physicalDartPrefix ω e n = orbitWalk ω e 0 n := by
  apply List.ext_getElem
  · simp [physicalDartPrefix, orbitWalk]
  · intro j hj hj'
    simp [physicalDartPrefix, orbitWalk, orbit, zpow_natCast, Equiv.Perm.coe_pow]

theorem ofPeriodic_darts_eq_orbitWalk (ω : Config) (e : Dart) (h : Periodic ω e) :
    (ClosedBondTrail.ofPeriodic ω e h).darts =
      orbitWalk ω e 0 (minimalPeriod (successor ω) e) := by
  rw [minimalPeriod_eq_find_return ω e h, ← physicalDartPrefix_eq_orbitWalk]
  rfl

theorem eastRayIndex_orbitWalk_eq_sum (ω : Config) (e : Dart) (i : ℤ) (n : ℕ)
    (f : Vertex) :
    eastRayIndex (orbitWalk ω e i n) f =
      ∑ j ∈ Finset.range n, eastRayTerm f (orbit ω e (i + j)) := by
  simp only [eastRayIndex, orbitWalk, List.map_map]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- A repeated tour can have odd parity only if the actual least-period
physical circuit has odd parity. Its vertices remain in the same annulus. -/
theorem annularOddCircuit_has_leastPeriod (ω : Config) (f : Vertex) (r R : ℕ)
    (h : ω ∈ AnnularOddCircuit f r R) :
    ∃ d : Dart, ∃ hp : Periodic ω d,
      Disjoint (ClosedBondTrail.ofPeriodic ω d hp).vertices (square 0 r) ∧
      (ClosedBondTrail.ofPeriodic ω d hp).vertices ⊆ square 0 R ∧
      (ClosedBondTrail.ofPeriodic ω d hp).index f ≠ 0 := by
  obtain ⟨d, n, hn, hdis, hsq, hodd⟩ := h
  have hpos : 0 < n := by
    by_contra! hzero
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hzero
    exact hodd (by simp [hn0, eastRayIndex, orbitWalk])
  have hret : (successor ω)^[n] d = d := by
    simpa only [orbit, zpow_natCast, Equiv.Perm.coe_pow] using hn
  have hp : Periodic ω d := ⟨n, hpos, hret⟩
  let m := minimalPeriod (successor ω) d
  have hm : 0 < m := minimalPeriod_pos_iff_mem_periodicPts.mpr hp
  have hmle : m ≤ n := IsPeriodicPt.minimalPeriod_le hpos hret
  have hsub : walkVertices (orbitWalk ω d 0 m) ⊆ walkVertices (orbitWalk ω d 0 n) := by
    intro x hx
    obtain ⟨j, hj₁, hj₂, hj⟩ := (mem_orbitWalk_vertices_iff hm).mp hx
    exact (mem_orbitWalk_vertices_iff hpos).mpr ⟨j, hj₁, by omega, hj⟩
  refine ⟨d, hp, ?_, ?_, ?_⟩
  · rw [closedTrail_vertices_eq_walkVertices, ofPeriodic_darts_eq_orbitWalk]
    exact hdis.mono_left hsub
  · rw [closedTrail_vertices_eq_walkVertices, ofPeriodic_darts_eq_orbitWalk]
    exact hsub.trans hsq
  · rw [closedTrail_index_eq_eastRayIndex, ofPeriodic_darts_eq_orbitWalk]
    intro hzero
    have hpₙ : IsPeriodicPt (successor ω) n d := hret
    obtain ⟨k, hk⟩ := hpₙ.minimalPeriod_dvd
    apply hodd
    have hmk : ∀ k : ℕ, eastRayIndex (orbitWalk ω d 0 (m * k)) f = 0 := by
      intro k
      induction k with
      | zero => simp [orbitWalk, eastRayIndex]
      | succ k ih =>
        rw [Nat.mul_succ, eastRayIndex_orbitWalk_eq_sum, Finset.sum_range_add]
        rw [eastRayIndex_orbitWalk_eq_sum] at ih hzero
        rw [ih, zero_add]
        convert hzero using 1
        apply Finset.sum_congr rfl
        intro j _
        simp only [zero_add]
        congr 1
        push_cast
        have hkperiod : IsPeriodicPt (successor ω) (m * k) d :=
          (isPeriodicPt_minimalPeriod (successor ω) d).mul_const k
        rw [← Nat.cast_mul (α := ℤ), ← Nat.cast_add (R := ℤ),
          orbit, zpow_natCast, Equiv.Perm.coe_pow, orbit,
          zpow_natCast, Equiv.Perm.coe_pow, add_comm (m * k) j,
          iterate_add_apply, hkperiod.eq]
    rw [hk]
    exact hmk k


/-- Rerooting a finite physical circuit anywhere in its oriented orbit
permutes the least-period list. This preserves its full contour data. -/
theorem ofPeriodic_darts_perm_iterate (ω : Config) (d : Dart) (hd : Periodic ω d) (k : ℕ)
    (hk : Periodic ω ((successor ω)^[k] d)) :
    List.Perm (ClosedBondTrail.ofPeriodic ω ((successor ω)^[k] d) hk).darts
      (ClosedBondTrail.ofPeriodic ω d hd).darts := by
  apply (List.perm_ext_iff_of_nodup
    ((ClosedBondTrail.ofPeriodic ω _ hk).bondSimple.of_map)
    ((ClosedBondTrail.ofPeriodic ω d hd).bondSimple.of_map)).mpr
  intro e
  rw [ClosedBondTrail.mem_ofPeriodic_iff, ClosedBondTrail.mem_ofPeriodic_iff]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j + k, by rw [iterate_add_apply, hj]⟩
  · rintro ⟨j, hj⟩
    obtain ⟨m, hm, hclose⟩ := hd
    have hp : IsPeriodicPt (successor ω) m d := hclose
    let rem := k % m
    have hrem : rem < m := Nat.mod_lt _ hm
    have hsum : (j + (m - rem)) + rem = j + m := by omega
    refine ⟨j + (m - rem), ?_⟩
    rw [← hp.iterate_mod_apply k, ← iterate_add_apply, hsum, iterate_add_apply, hclose, hj]

theorem ofPeriodic_vertices_index_eq_iterate (ω : Config) (d : Dart) (hd : Periodic ω d)
    (k : ℕ) (hk : Periodic ω ((successor ω)^[k] d)) (f : Vertex) :
    (ClosedBondTrail.ofPeriodic ω ((successor ω)^[k] d) hk).vertices =
      (ClosedBondTrail.ofPeriodic ω d hd).vertices ∧
    (ClosedBondTrail.ofPeriodic ω ((successor ω)^[k] d) hk).index f =
      (ClosedBondTrail.ofPeriodic ω d hd).index f := by
  classical
  have hperm := ofPeriodic_darts_perm_iterate ω d hd k hk
  constructor
  · ext v
    simp only [ClosedBondTrail.vertices, List.mem_toFinset]
    exact ((hperm.map Dart.tail).append (hperm.map Dart.head)).mem_iff
  · exact (hperm.map (eastFaceBit f)).sum_eq


/-- An odd annular contour must meet the retained escaping walk when its
initial vertex and the test face are both in the inner square. The
square constancy proof removes the need to choose a connecting path. -/
theorem odd_annular_contour_meets_escaping_walk (C : ClosedBondTrail) {f : Vertex} {r : ℕ}
    (p : ℕ → Dart) (hproper : EscapingDartWalk p)
    (hjoin : ∀ n, (p n).head = (p (n+1)).tail) (hf : f ∈ square 0 r)
    (hstart : (p 0).tail ∈ square 0 r)
    (hdis : Disjoint C.vertices (square 0 r)) (hodd : C.index f ≠ 0) :
    ∃ n, (p n).tail ∈ C.vertices := by
  have hclose : EdgeWalk C.base C.darts C.base := C.closed
  have hconst : C.index (p 0).tail = C.index f := by
    simp only [closedTrail_index_eq_eastRayIndex] at *
    rw [closedTrail_vertices_eq_walkVertices] at hdis
    exact eastRayIndex_eq_on_square hclose hdis hstart hf
  have hc : EdgeWalk (p 0).tail [] (p 0).tail := EdgeWalk.nil _
  rcases C.separator_meets_connector_or_walk p hproper hjoin hc
      (hconst.symm ▸ hodd) with h | h
  · obtain ⟨e, he, _⟩ := h
    exact (List.not_mem_nil he).elim
  · exact h

/-- The actual retained ray and a separate least-period contour have
a common vertex in the annulus. The two witnesses are outgoing darts
at successive-orbit indices, so the contact carries its passages. -/
theorem odd_annular_physical_contact {ω : Config} {root d : Dart}
    (hr : ¬ Periodic ω root) (hc : Periodic ω d) {f : Vertex} {r : ℕ}
    (hf : f ∈ square 0 r) (hroot : root.tail ∈ square 0 r)
    (hdis : Disjoint (ClosedBondTrail.ofPeriodic ω d hc).vertices (square 0 r))
    (hodd : (ClosedBondTrail.ofPeriodic ω d hc).index f ≠ 0) :
    ∃ i j : ℕ, ((successor ω)^[i] root).tail = ((successor ω)^[j] d).tail := by
  let p (n : ℕ) := (successor ω)^[n] root
  have hproper : EscapingDartWalk p := by
    intro sites
    obtain ⟨B, hB⟩ := (finite_orbit_visits hr sites).bddAbove
    filter_upwards [eventually_ge_atTop (B.toNat + 1)] with n hn hmem
    have hcast : orbit ω root (n : ℤ) = p n := by
      simp [p, orbit, zpow_natCast, Equiv.Perm.coe_pow]
    have hnB : (n : ℤ) ≤ B := hB (by simpa [hcast] using hmem)
    omega
  have hjoin (n : ℕ) : (p n).head = (p (n + 1)).tail := by
    rw [← successor_tail ω]
    exact congrArg Dart.tail ((iterate_succ_apply' _ _ _).symm)
  obtain ⟨i, hi⟩ := odd_annular_contour_meets_escaping_walk
    (ClosedBondTrail.ofPeriodic ω d hc) p hproper hjoin hf hroot hdis hodd
  change (p i).tail ∈ ((ClosedBondTrail.ofPeriodic ω d hc).darts.map Dart.tail ++
    (ClosedBondTrail.ofPeriodic ω d hc).darts.map Dart.head).toFinset at hi
  rw [List.mem_toFinset, List.mem_append, List.mem_map, List.mem_map] at hi
  rcases hi with ⟨c, hc₀, he⟩ | ⟨c, hc₀, he⟩
  · obtain ⟨j, hj⟩ := (ClosedBondTrail.mem_ofPeriodic_iff ω d c hc).mp hc₀
    exact ⟨i, j, by rw [hj, he]⟩
  · obtain ⟨j, hj⟩ := (ClosedBondTrail.mem_ofPeriodic_iff ω d c hc).mp hc₀
    refine ⟨i, j + 1, ?_⟩
    rw [iterate_succ_apply', hj, successor_tail, he]


/-- From an actual odd annular circuit and actual surviving root inside
the annulus, there is a one-site physical insertion into that root.
This deterministic statement is independent of flags. -/
theorem exists_annular_contactSplice {ω : Config} {root : Dart} {f : Vertex} {r R : ℕ}
    (he : ¬ Periodic ω root) (hf : f ∈ square 0 r) (hroot : root.tail ∈ square 0 r)
    (h : ω ∈ AnnularOddCircuit f r R) :
    ∃ incoming first : Dart, incoming.head ∈ square 0 R ∧
      contactSplice ω incoming first ∈ RemoteOddInterval root f r := by
  obtain ⟨d, hd, hdis, hsq, hodd⟩ := annularOddCircuit_has_leastPeriod ω f r R h
  obtain ⟨i, j, hcontact⟩ := odd_annular_physical_contact he hd hf hroot hdis hodd
  let incoming := orbit ω root ((i : ℤ) - 1)
  let first := (successor ω)^[j] d
  have hfirst : Periodic ω first := by
    obtain ⟨n, hn, hc⟩ := hd
    have hp : IsPeriodicPt (successor ω) n d := hc
    exact ⟨n, hn, hp.apply_iterate j⟩
  have hin : ¬ Periodic ω incoming := (periodic_orbit_iff _ _ _).not.mpr he
  have hfirstTail : first.tail = incoming.head := by
    have hStep : orbit ω root (i : ℤ) = successor ω incoming := by
      rw [show (i : ℤ) = (i : ℤ) - 1 + 1 by omega, orbit_add_one]
    rw [← successor_tail ω, ← hStep, orbit, zpow_natCast, Equiv.Perm.coe_pow]
    exact hcontact.symm
  have hs := singleContact_of_periodic hin hfirst hfirstTail
  let C := ClosedBondTrail.ofPeriodic ω first hfirst
  have hC := ofPeriodic_vertices_index_eq_iterate ω d hd j hfirst f
  have hx : first.tail ∈ C.vertices := by
    have hz : first ∈ C.darts :=
      (ClosedBondTrail.mem_ofPeriodic_iff ω first first hfirst).mpr ⟨0, rfl⟩
    unfold ClosedBondTrail.vertices
    exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem hz))
  refine ⟨incoming, first, hfirstTail ▸ hsq (hC.1 ▸ hx), ?_⟩
  have hrootEq : orbit ω incoming (1 - (i : ℤ)) = root := by
    rw [orbit_from_orbit, show (i : ℤ) - 1 + (1 - (i : ℤ)) = 0 by omega]
    simp [orbit]
  rw [← hrootEq]
  apply hs.splice_mem_remoteOddInterval_of_orbit
  · rw [← ofPeriodic_darts_eq_orbitWalk ω first hfirst, ← closedTrail_vertices_eq_walkVertices,
      hC.1]
    exact hdis
  · rw [← ofPeriodic_darts_eq_orbitWalk ω first hfirst, ← closedTrail_index_eq_eastRayIndex,
      hC.2]
    exact hodd


end Lorentz.UniqueRay
