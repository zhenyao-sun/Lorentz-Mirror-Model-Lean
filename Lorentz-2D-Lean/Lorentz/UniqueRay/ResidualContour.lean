module

public import Lorentz.UniqueRay.AnnulusReplay

@[expose] public section

namespace Lorentz.UniqueRay

open Geometry Function
open scoped Classical

private theorem eastFaceBit_reverse_local (f : Vertex) (d : Dart) :
    eastFaceBit f d.reverse = eastFaceBit f d := by
  rw [eastFaceBit, rowCrossing_reverse]
  rcases d with ⟨⟨x, y⟩, dir⟩
  cases dir <;>
    simp [eastFaceBit, Dart.reverse, Dart.head, Direction.step, rowCrossing, rowSide,
      zmodTwo_add_self]

theorem ofPeriodic_reversal (ω : Config) (d : Dart) (hd : Periodic ω d) (f : Vertex) :
    let hr := (periodic_reverse ω d).mpr hd
    (ClosedBondTrail.ofPeriodic ω d.reverse hr).vertices =
      (ClosedBondTrail.ofPeriodic ω d hd).vertices ∧
    (ClosedBondTrail.ofPeriodic ω d.reverse hr).index f =
      (ClosedBondTrail.ofPeriodic ω d hd).index f := by
  let hr := (periodic_reverse ω d).mpr hd
  let C := ClosedBondTrail.ofPeriodic ω d hd
  let D := ClosedBondTrail.ofPeriodic ω d.reverse hr
  change D.vertices = C.vertices ∧ D.index f = C.index f
  have hnodup : (C.darts.map Dart.reverse).Nodup :=
    C.bondSimple.of_map.map (fun _ _ h ↦ by simpa using congrArg Dart.reverse h)
  have hperm : D.darts.Perm (C.darts.map Dart.reverse) := by
    apply (List.perm_ext_iff_of_nodup D.bondSimple.of_map hnodup).mpr
    intro a
    constructor
    · intro ha
      obtain ⟨i, hi⟩ := (ClosedBondTrail.mem_ofPeriodic_iff ω d.reverse a hr).mp ha
      have hOrbit : orbit ω d.reverse (i : ℤ) = a := by
        simpa only [orbit, zpow_natCast, Equiv.Perm.coe_pow] using hi
      rw [orbit_of_reverse] at hOrbit
      obtain ⟨k, hk⟩ := exists_forward_time_of_periodic_orbit hd (-(i : ℤ))
      rw [hk] at hOrbit
      exact List.mem_map.mpr ⟨_, (ClosedBondTrail.mem_ofPeriodic_iff ω d _ hd).mpr ⟨k, rfl⟩, hOrbit⟩
    · rintro ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, hi⟩ := (ClosedBondTrail.mem_ofPeriodic_iff ω d a' hd).mp ha'
      have hOrbit : orbit ω d (i : ℤ) = a' := by
        simpa only [orbit, zpow_natCast, Equiv.Perm.coe_pow] using hi
      have hRev : orbit ω d.reverse (-(i : ℤ)) = a'.reverse := by rw [orbit_of_reverse, neg_neg, hOrbit]
      obtain ⟨k, hk⟩ := exists_forward_time_of_periodic_orbit hr (-(i : ℤ))
      exact (ClosedBondTrail.mem_ofPeriodic_iff ω d.reverse _ hr).mpr ⟨k, hk.symm.trans hRev⟩
  constructor
  · have hverts : D.vertices = ((C.darts.map Dart.reverse).map Dart.tail ++
        (C.darts.map Dart.reverse).map Dart.head).toFinset := by
      ext x
      simp only [ClosedBondTrail.vertices, List.mem_toFinset]
      exact ((hperm.map Dart.tail).append (hperm.map Dart.head)).mem_iff
    rw [hverts]
    ext x
    have hTail (a : Dart) : a.reverse.tail = a.head := rfl
    simp [ClosedBondTrail.vertices, List.map_map, Function.comp_def, hTail, or_comm]
  · have hidx := (hperm.map (eastFaceBit f)).sum_eq
    change D.index f = ((C.darts.map Dart.reverse).map (eastFaceBit f)).sum at hidx
    rw [hidx, List.map_map]
    simp only [Function.comp_def, eastFaceBit_reverse_local]
    rfl

theorem OmittedIntervals.periodic_contour_from_gap {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (p : ↥data.gaps) :
    (ClosedBondTrail.ofPeriodic data.field (orbit ω e p.val.1) (data.periodic_gap he p)).darts =
      orbitWalk ω e p.val.1 (p.val.2 - p.val.1).toNat := by
  let m := (p.val.2 - p.val.1).toNat
  have hp := data.ordered p p.property
  have hm : 0 < m := by dsimp [m]; omega
  have hlen :
      minimalPeriod (successor data.field) (orbit ω e p.val.1) = m := by
    have hCycle := data.iterate_gap_length he p
    apply (IsPeriodicPt.minimalPeriod_le hm hCycle).antisymm
    by_contra! hlt
    have hh := data.iterate_inside_gap he p
      (minimalPeriod (successor data.field) (orbit ω e p.val.1)) (by dsimp [m] at hlt; omega)
    rw [(isPeriodicPt_minimalPeriod (successor data.field) (orbit ω e p.val.1)).eq] at hh
    have heq := orbit_bond_injective he (congrArg Dart.bond hh)
    have hpos : 0 < minimalPeriod (successor data.field) (orbit ω e p.val.1) :=
      minimalPeriod_pos_iff_mem_periodicPts.mpr (data.periodic_gap he p)
    omega
  rw [ofPeriodic_darts_eq_orbitWalk, hlen]
  unfold orbitWalk
  apply List.map_congr_left
  intro j hj
  simp only [zero_add, orbit, zpow_natCast, Equiv.Perm.coe_pow]
  have hlt := List.mem_range.mp hj
  exact data.iterate_inside_gap he p j (by dsimp [m] at hlt; omega)

/-- An annular residual circuit which was not finite before separation
is one of the removed intervals on the actual physical double ray. -/
theorem OmittedIntervals.remoteInterval_of_new_circuit {ω : Config} {e d : Dart}
    (data : OmittedIntervals ω e) (hu : HasUniqueDoubleRay ω) (he : ¬ Periodic ω e)
    (hd : Periodic data.field d) (hdold : ¬ Periodic ω d) (f : Vertex) (r : ℕ)
    (hdis : Disjoint (ClosedBondTrail.ofPeriodic data.field d hd).vertices (square 0 r))
    (hodd : (ClosedBondTrail.ofPeriodic data.field d hd).index f ≠ 0) :
    ω ∈ RemoteOddInterval e f r := by
  have hdirect (k : ℤ) (hp : Periodic data.field (orbit ω e k))
      (hDis : Disjoint (ClosedBondTrail.ofPeriodic data.field (orbit ω e k) hp).vertices (square 0 r))
      (hOdd : (ClosedBondTrail.ofPeriodic data.field (orbit ω e k) hp).index f ≠ 0) :
      ω ∈ RemoteOddInterval e f r := by
    obtain ⟨p, h₀, h₁⟩ := (data.periodic_iff_removed he k).mp hp
    let l := (p.val.2 - p.val.1).toNat
    let j := (k - p.val.1).toNat
    have hj : (j : ℤ) = k - p.val.1 := Int.toNat_of_nonneg (by omega)
    have hjl : j < l := by dsimp [l, j]; omega
    have hEq := data.iterate_inside_gap he p j (by dsimp [l] at hjl; omega)
    rw [show p.val.1 + (j : ℤ) = k by omega] at hEq
    let C := ClosedBondTrail.ofPeriodic data.field (orbit ω e p.val.1) (data.periodic_gap he p)
    have ht : ∃ h' : Periodic data.field ((successor data.field)^[j] (orbit ω e p.val.1)),
        (ClosedBondTrail.ofPeriodic data.field ((successor data.field)^[j] (orbit ω e p.val.1))
          h').vertices = C.vertices ∧
        (ClosedBondTrail.ofPeriodic data.field ((successor data.field)^[j] (orbit ω e p.val.1))
          h').index f = C.index f := by
      have h' : Periodic data.field ((successor data.field)^[j] (orbit ω e p.val.1)) := hEq.symm ▸ hp
      exact ⟨h', ofPeriodic_vertices_index_eq_iterate data.field _ (data.periodic_gap he p) j h' f⟩
    have hrot :
        (ClosedBondTrail.ofPeriodic data.field (orbit ω e k) hp).vertices = C.vertices ∧
        (ClosedBondTrail.ofPeriodic data.field (orbit ω e k) hp).index f = C.index f := by
      rw [hEq] at ht
      obtain ⟨_, hrot⟩ := ht
      exact hrot
    rw [hrot.1] at hDis
    rw [hrot.2] at hOdd
    have hl : (l : ℤ) = p.val.2 - p.val.1 := Int.toNat_of_nonneg (by have := data.ordered p p.property; omega)
    have hEqD := data.periodic_contour_from_gap he p
    have hClose : (orbit ω e p.val.1).tail = (orbit ω e (p.val.1 + (l : ℤ))).tail := by
      rw [hl, show p.val.1 + (p.val.2 - p.val.1) = p.val.2 by omega]
      exact data.closed p p.property
    refine ⟨he, p.val.1, l, hClose, ?_, ?_⟩
    · rw [closedTrail_vertices_eq_walkVertices, hEqD] at hDis
      exact hDis
    · rw [closedTrail_index_eq_eastRayIndex, hEqD] at hOdd
      exact hOdd
  obtain ⟨k, hEq | hEq⟩ := hu.sameRay he hdold
  · subst d
    exact hdirect k hd hdis hodd
  · have hReverse : (orbit ω e k).reverse = d := by
      simpa using congrArg Dart.reverse hEq
    subst d
    have hp := (periodic_reverse data.field (orbit ω e k)).mp hd
    have hC := ofPeriodic_reversal data.field (orbit ω e k) hp f
    rw [hC.1] at hdis
    rw [hC.2] at hodd
    exact hdirect k hp hdis hodd


theorem OmittedIntervals.periodic_contour_preserved {ω : Config} {e d : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) (hd : Periodic ω d) :
    (ClosedBondTrail.ofPeriodic data.field d (data.periodic_preserves_period he hd)).darts =
      (ClosedBondTrail.ofPeriodic ω d hd).darts := by
  let p := minimalPeriod (successor ω) d
  let p' := minimalPeriod (successor data.field) d
  have hp : 0 < p := minimalPeriod_pos_iff_mem_periodicPts.mpr hd
  have hp' : 0 < p' := minimalPeriod_pos_iff_mem_periodicPts.mpr (data.periodic_preserves_period he hd)
  have hEq : p' = p := by
    apply le_antisymm
    · exact IsPeriodicPt.minimalPeriod_le hp
        ((data.forwardOrbit_preserves_periodic he hd p).trans (isPeriodicPt_minimalPeriod _ _))
    · exact IsPeriodicPt.minimalPeriod_le hp'
        ((data.forwardOrbit_preserves_periodic he hd p').symm.trans (isPeriodicPt_minimalPeriod _ _))
  rw [ofPeriodic_darts_eq_orbitWalk, ofPeriodic_darts_eq_orbitWalk]
  change orbitWalk data.field d 0 p' = orbitWalk ω d 0 p
  rw [hEq]
  unfold orbitWalk
  apply List.map_congr_left
  intro j _
  simpa only [zero_add] using data.preserves_periodic_orbit he hd (j : ℤ)

/-- Any odd physical annular witness survives unchanged in the separated field. -/
theorem OmittedIntervals.annularOddCircuit_preserved {ω : Config} {e : Dart}
    (data : OmittedIntervals ω e) (he : ¬ Periodic ω e) {f : Vertex} {r R : ℕ}
    (h : ω ∈ AnnularOddCircuit f r R) : data.field ∈ AnnularOddCircuit f r R := by
  obtain ⟨d, n, hclose, hdis, hsq, hodd⟩ := h
  have hpos : 0 < n := by
    by_contra! hn
    have hzero : n = 0 := Nat.eq_zero_of_le_zero hn
    exact hodd (by simp [hzero, eastRayIndex, orbitWalk])
  have hd : Periodic ω d := ⟨n, hpos, by
    simpa only [orbit, zpow_natCast, Equiv.Perm.coe_pow] using hclose⟩
  have hOrbit : orbitWalk data.field d 0 n = orbitWalk ω d 0 n := by
    unfold orbitWalk
    exact List.map_congr_left (fun j _ ↦ data.preserves_periodic_orbit he hd (0 + (j : ℤ)))
  refine ⟨d, n, (data.preserves_periodic_orbit he hd n).trans hclose, ?_, ?_, ?_⟩
  · rwa [hOrbit]
  · rwa [hOrbit]
  · rwa [hOrbit]


end Lorentz.UniqueRay
