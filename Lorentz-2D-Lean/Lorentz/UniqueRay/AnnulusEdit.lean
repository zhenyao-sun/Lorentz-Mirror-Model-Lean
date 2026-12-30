module

public import Lorentz.UniqueRay.AnnulusSelection
public import Lorentz.UniqueRay.ResidualContour

@[expose] public section

namespace Lorentz.UniqueRay

open Geometry Function
open scoped Classical

private theorem OrientedFlagWindow.transport_field {ω : Config} {e e' : Dart}
    {sites : Finset Vertex} (h : e = e') (W : OrientedFlagWindow ω e sites) (flags : Finset Vertex) :
    ((h ▸ W : OrientedFlagWindow ω e' sites).omitted flags).field = (W.omitted flags).field := by
  cases h
  rfl

set_option maxHeartbeats 600000 in
/-- Physical surgery for a selected residual circuit known to be separate
in the original field. Its base is predicted by the earliest-contact
record in the enlarged flag set, and the canonical field is unchanged. -/
theorem OrientedFlagWindow.exists_annulus_edit {ω : Config} {e : Dart} {f : Vertex} {r R : ℕ}
    (W : OrientedFlagWindow ω e (square 0 R)) (flags : Finset Vertex)
    (he : ¬ Periodic ω e) (hflags : flags ⊆ square 0 R)
    (hkept : ¬ (W.omitted flags).Removed 0)
    (C : AnnulusContact (W.omitted flags).field e f r R)
    (B : C.Earliest (insert C.test flags)) (hSeparate : Periodic ω C.circuit) :
    ∃ pairing : Pairing,
      let x := (orbit (W.omitted flags).field e B.time).head
      let ω' := Surgery.switch ω x pairing
      x ∈ (square 0 R) ∧ ω x = (W.omitted flags).field x ∧
      ω' ∈ RemoteOddInterval e f r ∧
      ∃ W' : OrientedFlagWindow ω' e (square 0 R),
        (W'.omitted (insert C.test flags)).field = (W.omitted flags).field := by
  let data := W.omitted flags
  let τ := data.field
  let x := (orbit τ e B.time).head
  have hx : x ∈ square 0 R := C.within B.on_circuit
  obtain ⟨k, hk, hEq⟩ := data.orbit_eq_kept he hkept B.time
  rw [show orbit ω e 0 = e by simp [orbit]] at hEq
  let incoming := orbit ω e k
  have hin : ¬ Periodic ω incoming := (periodic_orbit_iff _ _ _).not.mpr he
  have hhead : incoming.head = x := congrArg Dart.head hEq.symm
  obtain ⟨j, hj⟩ := exists_cycle_dart_of_mem_vertices C.periodic B.on_circuit
  obtain ⟨t, ht⟩ := exists_cycle_dart_of_mem_vertices C.periodic C.test_on_circuit
  let first := (successor ω)^[j] C.circuit
  let testDart := (successor ω)^[t] C.circuit
  have hfirstTail : first.tail = incoming.head := by
    change ((successor ω)^[j] C.circuit).tail = _
    rw [← data.forwardOrbit_preserves_periodic he hSeparate, hj, hhead]
  have htestTail : testDart.tail = C.test := by
    change ((successor ω)^[t] C.circuit).tail = _
    rw [← data.forwardOrbit_preserves_periodic he hSeparate, ht]
    rfl
  have hp (a : ℕ) : Periodic ω ((successor ω)^[a] C.circuit) := by
    obtain ⟨m, hm, hclose⟩ := hSeparate
    exact ⟨m, hm, (show IsPeriodicPt (successor ω) m C.circuit from hclose).apply_iterate a⟩
  let n := minimalPeriod (successor ω) first
  have hs : SingleContact ω incoming first n := singleContact_of_periodic hin (hp j) hfirstTail
  let pairing := Surgery.pairingFor incoming.direction.opposite first.direction
  let ω' := contactSplice ω incoming first
  have hSwitch : Surgery.switch ω x pairing = ω' := by
    rw [← hhead]
    rfl
  have hfirstContour := ofPeriodic_vertices_index_eq_iterate ω C.circuit hSeparate j (hp j) f
  have hOldDarts := data.periodic_contour_preserved he hSeparate
  have hfirstDarts := ofPeriodic_darts_eq_orbitWalk ω first (hp j)
  have hVerts : walkVertices (orbitWalk ω first 0 n) = C.trail.vertices := by
    rw [← hfirstDarts, ← closedTrail_vertices_eq_walkVertices, hfirstContour.1]
    change (ClosedBondTrail.ofPeriodic ω C.circuit hSeparate).vertices =
      (ClosedBondTrail.ofPeriodic τ C.circuit C.periodic).vertices
    unfold ClosedBondTrail.vertices
    rw [hOldDarts]
  have hIndex : eastRayIndex (orbitWalk ω first 0 n) f = C.trail.index f := by
    rw [← hfirstDarts, ← closedTrail_index_eq_eastRayIndex, hfirstContour.2]
    change (ClosedBondTrail.ofPeriodic ω C.circuit hSeparate).index f =
      (ClosedBondTrail.ofPeriodic τ C.circuit C.periodic).index f
    unfold ClosedBondTrail.index trailFaceIndex
    rw [hOldDarts]
  have hroot : orbit ω incoming (-k) = e := by
    change orbit ω (orbit ω e k) (-k) = e
    rw [orbit_from_orbit, add_neg_cancel]
    simp [orbit]
  have hRemote : ω' ∈ RemoteOddInterval e f r := by
    rw [← hroot]
    exact hs.splice_mem_remoteOddInterval_of_orbit (-k) f r
      (hVerts.symm ▸ C.away) (fun hz ↦ C.odd_index (hIndex.symm.trans hz))
  refine ⟨pairing, hx, ?_, hSwitch.symm ▸ hRemote, ?_⟩
  · change ω x = τ x
    rw [← hhead, ← hfirstTail]
    exact (data.field_eq_at_periodic_vertex he (hp j)).symm
  · have hInside : ∀ i : ℤ, 1 ≤ i → i ≤ n → (orbit ω' incoming i).tail ∈ square 0 R := by
      intro i hi₁ hi₂
      obtain ⟨a, ha, htrace⟩ := hs.orbit_in_splice hi₁ hi₂
      have hC : ((successor ω)^[a] first).tail ∈ C.trail.vertices := by
        rw [← hVerts, ← hfirstDarts, ← closedTrail_vertices_eq_walkVertices]
        apply List.mem_toFinset.mpr
        exact List.mem_append_left _ (List.mem_map.mpr
          ⟨_, (ClosedBondTrail.mem_ofPeriodic_iff ω first _ (hp j)).mpr ⟨a, rfl⟩, rfl⟩)
      rw [htrace]
      exact C.within hC
    let U := W.reroot k
    have hCanonical : (U.omitted flags).field = τ := W.reroot_field he flags k
    have hk' : ¬ (U.omitted flags).Removed 0 := by
      rintro ⟨p, h₀, h₁⟩
      let q := (p.val.1 + k, p.val.2 + k)
      have hpEq : (q.1 - k, q.2 - k) = p.val := by
        apply Prod.ext <;> change _ + k - k = _ <;> omega
      have hq : q ∈ data.gaps := by
        have hpMem := p.property
        change p.val ∈ extractedGapPairs ω incoming (W.lo - k) (W.hi - k + 1) flags at hpMem
        rw [show W.hi - k + 1 = W.hi + 1 - k by omega, ← hpEq] at hpMem
        exact (mem_extractedGapPairs_reroot_iff ω e W.lo (W.hi + 1) k flags q).mp hpMem
      exact hk ⟨⟨q, hq⟩, by change p.val.1 + k ≤ k; omega,
        by change k < p.val.2 + k; omega⟩
    have hEarliest (d : Dart) (m : ℕ) (hm : 0 < m)
        (hFollow : (successor (U.omitted flags).field)^[m] d = incoming)
        (hFlag : d.head ∈ insert testDart.tail flags) :
        ∀ a : ℕ, ((successor ω)^[a] first).tail ≠ d.head := by
      rw [hCanonical] at hFollow
      change (successor τ)^[m] d = orbit ω e k at hFollow
      rw [← hEq] at hFollow
      rw [htestTail] at hFlag
      have hNo := B.no_earlier d m hm hFollow hFlag
      intro a ha
      apply hNo
      rw [← ha, ← hVerts, ← hfirstDarts, ← closedTrail_vertices_eq_walkVertices]
      apply List.mem_toFinset.mpr
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨_, (ClosedBondTrail.mem_ofPeriodic_iff ω first _ (hp j)).mpr ⟨a, rfl⟩, rfl⟩)
    let U' := U.splice hs (hhead.symm ▸ hx) hInside
    have hBaseFlag : incoming.head ∈ insert testDart.tail flags := by
      rw [hhead, htestTail]
      exact B.flagged
    have hStable : (U'.omitted (insert C.test flags)).field = τ := by
      rw [← htestTail, ← hCanonical]
      exact hs.splice_earliest_field_eq U hflags (hhead.symm ▸ hx) (hp t)
        hBaseFlag hk' hInside hEarliest
    have hroot' := hs.splice_orbit_clock (-k)
    rw [hroot] at hroot'
    let Wout := (U'.reroot (contactSpliceClock n (-k)))
    have hWout : (Wout.omitted (insert C.test flags)).field = τ :=
      (U'.reroot_field hs.splice_survives _ _).trans hStable
    change ∃ W' : OrientedFlagWindow (Surgery.switch ω x pairing) e (square 0 R),
      (W'.omitted (insert C.test flags)).field = τ
    rw [hSwitch]
    exact ⟨hroot' ▸ Wout, (OrientedFlagWindow.transport_field hroot' Wout _).trans hWout⟩

end Lorentz.UniqueRay
