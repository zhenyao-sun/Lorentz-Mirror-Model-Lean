module

public import Lorentz.RetentionRecenter
public import Lorentz.UniqueRay.MeasuredRetentionSign
public import Lorentz.UniqueRay.ClosedTrailAdapter

@[expose] public section

namespace Lorentz.UniqueRay

open Geometry Function
open scoped Classical

theorem sameTrajectory_iff_sameRay (ω : Config) (a b : Dart) :
    SameTrajectory ω a b ↔ SameRay ω a b := sameTrajectory_iff_orbit ω a b

/-- The measured paths carry exactly the deterministic retention data. -/
def GoodRetainedPair.cuts {code : Dart ↪ ℕ} {ω : Config} {e : Dart}
    {p m : ℕ → ℤ} (h : GoodRetainedPair code ω e p m) : CutRetentions ω e :=
  ⟨⟨p,h.past_root,fun j => (h.past_steps j).lt,
      fun j => (h.past_steps j).tail_eq_previous_head.symm⟩,
    ⟨m,h.future_root,fun j => (h.future_steps j).lt,
      fun j => (h.future_steps j).tail_eq_previous_head.symm⟩⟩

theorem closedTrail_index_congr_bonds {C D : ClosedBondTrail} (hb : C.bonds = D.bonds)
    (f : Vertex) : C.index f = D.index f := by
  obtain ⟨a,ha⟩ := (C.index_finite_support.image Prod.fst).bddAbove
  obtain ⟨b,hb'⟩ := (D.index_finite_support.image Prod.fst).bddAbove
  let v (n : ℕ) : Vertex := (f.1 + n,f.2)
  have hconst (n : ℕ) : C.index (v n) + D.index (v n) = C.index f + D.index f := by
    induction n with
    | zero => simp [v]
    | succ n ih =>
      have hv : v (n+1) = v n + Direction.east.step := by
        simp [v,Direction.step,add_assoc]
      rw [hv, C.index_step, D.index_step, hb]
      let k : ZMod 2 := if (dualCrossing (v n) Direction.east).bond ∈ D.bonds then 1 else 0
      change C.index (v n) + k + (D.index (v n) + k) = _
      rw [add_add_add_comm, zmodTwo_add_self, add_zero, ih]
  obtain ⟨n,hn⟩ := exists_nat_gt (max a b - f.1)
  have hC : C.index (v n) = 0 := by
    by_contra h
    have hle : (v n).1 ≤ a := ha ⟨v n,h,rfl⟩
    dsimp [v] at hle
    omega
  have hD : D.index (v n) = 0 := by
    by_contra h
    have hle : (v n).1 ≤ b := hb' ⟨v n,h,rfl⟩
    dsimp [v] at hle
    omega
  have h := hconst n
  rw [hC,hD,add_zero] at h
  rw [← add_zero (C.index f), h, ← add_assoc, zmodTwo_add_self, zero_add]

private theorem orbitIntervalDarts_eq_orbitWalk (ω : Config) (e : Dart) (lo : ℤ) (n : ℕ) :
    orbitIntervalDarts ω e lo n = orbitWalk ω e lo n := by
  apply List.ext_getElem
  · simp [orbitIntervalDarts,orbitWalk]
  · intro j hj hj'
    simp [orbitIntervalDarts,orbitWalk]

theorem omittedIndex_compat {ω : Config} {e : Dart} (P : PastRetention ω e)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond) (f : Vertex) (j : ℕ) :
    (P.gapTrail hb j).index f = pastOmittedIndex e P.time ω f j := by
  rw [closedTrail_index_eq_eastRayIndex]
  change eastRayIndex (orbitIntervalDarts ω e (P.time (j+1)+1) _) f =
    eastRayIndex (orbitWalk ω e (P.time (j+1)+1) _) f
  rw [orbitIntervalDarts_eq_orbitWalk]

private theorem exists_circuitRepresentative (code : Dart ↪ ℕ) {ω : Config} {e : Dart}
    (he : Periodic ω e) : ∃ d, CircuitRepresentative code ω d ∧ SameRay ω e d := by
  have H : ∃ n : ℕ, ∃ d : Dart, SameRay ω e d ∧ code d = n := ⟨code e,e,
    (sameTrajectory_iff_sameRay ω e e).mp (SameTrajectory.refl _ _),rfl⟩
  obtain ⟨d,hd,hn⟩ := Nat.find_spec H
  have hdp : Periodic ω d := by
    by_contra h
    let C : PhysicalContour ω := ⟨_,e,he,rfl⟩
    apply no_physicalContour_owner h C
    rw [PhysicalContour.trail_bonds]
    exact (physicalContour_bonds_iff he).mpr ((sameTrajectory_iff_sameRay _ _ _).mpr hd)
  refine ⟨d,⟨hdp,fun other ho => ?_⟩,hd⟩
  rw [hn]
  exact Nat.find_min' H ⟨other,hd.trans ho,rfl⟩

private noncomputable def representativeContour {code : Dart ↪ ℕ} {ω : Config}
    (d : {d // CircuitRepresentative code ω d}) : PhysicalContour ω :=
  ⟨(ClosedBondTrail.ofPeriodic ω d d.property.1).bonds,d,d.property.1,rfl⟩

private theorem representativeContour_bijective (code : Dart ↪ ℕ) (ω : Config) :
    Bijective (representativeContour (code := code) (ω := ω)) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply a.property.eq_of_sameRay b.property
    apply (sameTrajectory_iff_sameRay _ _ _).mp
    have h' := congrArg Subtype.val h
    apply (physicalContour_bonds_iff a.property.1).mp
    change b.val.bond ∈ (representativeContour a).val
    rw [h']
    change b.val.bond ∈ (ClosedBondTrail.ofPeriodic ω b b.property.1).bonds
    exact (physicalContour_bonds_iff b.property.1).mpr (SameTrajectory.refl _ _)
  · intro C
    obtain ⟨e,he,hC⟩ := C.property
    obtain ⟨d,hd,h⟩ := exists_circuitRepresentative code he
    refine ⟨⟨d,hd⟩,Subtype.ext ?_⟩
    change (ClosedBondTrail.ofPeriodic ω d hd.1).bonds = C.val
    rw [← hC]
    ext b
    by_cases heq : ∃ a : Dart, a.bond = b
    · obtain ⟨a,rfl⟩ := heq
      simp only [physicalContour_bonds_iff, sameTrajectory_iff_sameRay]
      exact ⟨fun ha => h.trans ha, fun ha => h.symm.trans ha⟩
    · have hn (T : ClosedBondTrail) : b ∉ T.bonds := by
        intro hm
        obtain ⟨a,_,ha⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
        exact heq ⟨a,ha⟩
      simp [hn]

private theorem representativeContour_index {code : Dart ↪ ℕ} {ω : Config}
    (d : {d // CircuitRepresentative code ω d}) (f : Vertex) :
    (representativeContour d).trail.index f = physicalCircuitIndex code ω d f := by
  unfold physicalCircuitIndex
  rw [ite_eq_left d.property, ← ofPeriodic_darts_eq_orbitWalk ω d d.property.1,
    ← closedTrail_index_eq_eastRayIndex]
  apply closedTrail_index_congr_bonds
  exact PhysicalContour.trail_bonds (representativeContour d)

theorem physicalCircuitIndex_finsum_compat (code : Dart ↪ ℕ) (ω : Config) (f : Vertex) :
    (∑ᶠ d, physicalCircuitIndex code ω d f) =
      ∑ᶠ C : PhysicalContour ω, C.trail.index f := by
  let S := {d | CircuitRepresentative code ω d}
  let F := fun d => physicalCircuitIndex code ω d f
  have hsub : support F ⊆ S := by
    intro d hd
    by_contra hn
    change ¬ CircuitRepresentative code ω d at hn
    exact hd (by simp [F, physicalCircuitIndex, hn])
  have hr : (∑ᶠ d ∈ S, F d) = ∑ᶠ d, F d := by
    rw [← finsum_mem_inter_support, Set.inter_eq_right.mpr hsub, finsum_mem_support]
  change (∑ᶠ d, F d) = _
  rw [← hr, ← finsum_set_coe_eq_finsum_mem]
  exact finsum_eq_of_bijective representativeContour (representativeContour_bijective code ω)
    (fun d => (representativeContour_index d f).symm)

theorem finite_physicalContour_index_support {code : Dart ↪ ℕ} {ω : Config} {f : Vertex}
    (h : (support fun d => physicalCircuitIndex code ω d f).Finite) :
    (support fun C : PhysicalContour ω => C.trail.index f).Finite := by
  have hsub : (support fun C : PhysicalContour ω => C.trail.index f) ⊆
      representativeContour (code := code) ''
        {d : {d // CircuitRepresentative code ω d} | physicalCircuitIndex code ω d f ≠ 0} := by
    intro C hC
    obtain ⟨d,rfl⟩ := (representativeContour_bijective code ω).surjective C
    refine ⟨d,?_,rfl⟩
    exact fun hzero => hC ((representativeContour_index d f).trans hzero)
  exact ((h.preimage Subtype.val_injective.injOn).image _).subset hsub

end Lorentz.UniqueRay
