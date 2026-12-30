module

public import Lorentz.UniqueRay.ClosedTrailAdapter

@[expose] public section

namespace Lorentz.UniqueRay

open Geometry Function
open scoped Classical

/-- A selected residual circuit and a test contact, determined entirely
from the separated field and the oriented tag. -/
structure AnnulusContact (τ : Config) (e : Dart) (f : Vertex) (r R : ℕ) where
  circuit : Dart
  periodic : Periodic τ circuit
  away : Disjoint (ClosedBondTrail.ofPeriodic τ circuit periodic).vertices (square 0 r)
  within : (ClosedBondTrail.ofPeriodic τ circuit periodic).vertices ⊆ square 0 R
  odd_index : (ClosedBondTrail.ofPeriodic τ circuit periodic).index f ≠ 0
  time : ℤ
  test_on_circuit : (orbit τ e time).head ∈ (ClosedBondTrail.ofPeriodic τ circuit periodic).vertices

noncomputable def AnnulusContact.trail {τ : Config} {e : Dart} {f : Vertex} {r R : ℕ}
    (C : AnnulusContact τ e f r R) : ClosedBondTrail :=
  ClosedBondTrail.ofPeriodic τ C.circuit C.periodic

def AnnulusContact.test {τ : Config} {e : Dart} {f : Vertex} {r R : ℕ}
    (C : AnnulusContact τ e f r R) : Vertex := (orbit τ e C.time).head

theorem AnnulusContact.test_mem_square {τ : Config} {e : Dart} {f : Vertex} {r R : ℕ}
    (C : AnnulusContact τ e f r R) : C.test ∈ square 0 R :=
  C.within C.test_on_circuit

theorem AnnulusContact.exists_contact {τ : Config} {e : Dart} {f : Vertex} {r R : ℕ}
    (he : ¬ Periodic τ e) (hf : f ∈ square 0 r) (hroot : e.tail ∈ square 0 r)
    (h : τ ∈ AnnularOddCircuit f r R) : Nonempty (AnnulusContact τ e f r R) := by
  obtain ⟨d, hd, hdis, hsq, hodd⟩ := annularOddCircuit_has_leastPeriod τ f r R h
  obtain ⟨i, j, hcontact⟩ := odd_annular_physical_contact he hd hf hroot hdis hodd
  refine ⟨⟨d, hd, hdis, hsq, hodd, (i : ℤ) - 1, ?_⟩⟩
  have hhead : (orbit τ e ((i : ℤ) - 1)).head = ((successor τ)^[i] e).tail := by
    rw [← successor_tail τ, ← orbit_add_one, sub_add_cancel, orbit, zpow_natCast,
      Equiv.Perm.coe_pow]
  rw [hhead, hcontact, ClosedBondTrail.vertices, List.mem_toFinset]
  exact List.mem_append_left _ (List.mem_map.mpr
    ⟨_, (ClosedBondTrail.mem_ofPeriodic_iff τ d _ hd).mpr ⟨j, rfl⟩, rfl⟩)

noncomputable def selectedAnnulusContact (τ : Config) (e : Dart) (f : Vertex) (r R : ℕ) :
    Option (AnnulusContact τ e f r R) :=
  if h : Nonempty (AnnulusContact τ e f r R) then some (Classical.choice h) else none

theorem selectedAnnulusContact_exists {τ : Config} {e : Dart} {f : Vertex} {r R : ℕ}
    (h : Nonempty (AnnulusContact τ e f r R)) :
    ∃ C, selectedAnnulusContact τ e f r R = some C :=
  ⟨Classical.choice h, by simp [selectedAnnulusContact, h]⟩

/-- The least flagged contact time on the directed separated ray. -/
structure AnnulusContact.Earliest {τ : Config} {e : Dart} {f : Vertex} {r R : ℕ}
    (C : AnnulusContact τ e f r R) (flags : Finset Vertex) where
  time : ℤ
  flagged : (orbit τ e time).head ∈ flags
  on_circuit : (orbit τ e time).head ∈ C.trail.vertices
  earliest : ∀ i : ℤ, (orbit τ e i).head ∈ flags → (orbit τ e i).head ∈ C.trail.vertices → time ≤ i

theorem AnnulusContact.exists_earliest {τ : Config} {e : Dart} {f : Vertex} {r R : ℕ}
    (C : AnnulusContact τ e f r R) (he : ¬ Periodic τ e)
    (flags : Finset Vertex) (htest : C.test ∈ flags) : Nonempty (C.Earliest flags) := by
  let F := {i : ℤ | (orbit τ e i).head ∈ flags ∧ (orbit τ e i).head ∈ C.trail.vertices}
  have hFin : F.Finite := by
    refine ((finite_orbit_visits he C.trail.vertices).preimage
      (f := fun i : ℤ ↦ i + 1) (fun i _ j _ hEq ↦ by change i + 1 = j + 1 at hEq; omega)).subset ?_
    intro i hi
    change (orbit τ e (i + 1)).tail ∈ C.trail.vertices
    exact (by rw [orbit_add_one, successor_tail]; exact hi.2)
  let S := hFin.toFinset
  have hs : S.Nonempty := ⟨C.time, hFin.mem_toFinset.mpr ⟨htest, C.test_on_circuit⟩⟩
  have hm := hFin.mem_toFinset.mp (Finset.min'_mem S hs)
  exact ⟨S.min' hs, hm.1, hm.2, fun i hi hv ↦
    Finset.min'_le _ _ (hFin.mem_toFinset.mpr ⟨hi, hv⟩)⟩

theorem AnnulusContact.Earliest.unique {τ : Config} {e : Dart} {f : Vertex} {r R : ℕ}
    {C : AnnulusContact τ e f r R} {flags : Finset Vertex}
    (a b : C.Earliest flags) : a = b := by
  have heq := le_antisymm (a.earliest _ b.flagged b.on_circuit)
    (b.earliest _ a.flagged a.on_circuit)
  cases a
  cases b
  congr

theorem exists_cycle_dart_of_mem_vertices {τ : Config} {d : Dart} (h : Periodic τ d) {x : Vertex}
    (hx : x ∈ (ClosedBondTrail.ofPeriodic τ d h).vertices) :
    ∃ j : ℕ, ((successor τ)^[j] d).tail = x := by
  rw [ClosedBondTrail.vertices, List.mem_toFinset, List.mem_append, List.mem_map,
    List.mem_map] at hx
  rcases hx with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
  · obtain ⟨j, hj⟩ := (ClosedBondTrail.mem_ofPeriodic_iff τ d a h).mp ha
    exact ⟨j, by rw [hj, he]⟩
  · obtain ⟨j, hj⟩ := (ClosedBondTrail.mem_ofPeriodic_iff τ d a h).mp ha
    exact ⟨j + 1, by rw [iterate_succ_apply', hj, successor_tail, he]⟩

theorem AnnulusContact.Earliest.no_earlier {τ : Config} {e : Dart} {f : Vertex} {r R : ℕ}
    {C : AnnulusContact τ e f r R} {flags : Finset Vertex} (B : C.Earliest flags)
    (d : Dart) (m : ℕ) (hm : 0 < m)
    (hfollow : (successor τ)^[m] d = orbit τ e B.time)
    (hd : d.head ∈ flags) : d.head ∉ C.trail.vertices := by
  intro hv
  have htime : (successor τ)^[m] (orbit τ e (B.time - (m : ℤ))) = orbit τ e B.time := by
    rw [← Equiv.Perm.coe_pow, ← zpow_natCast, ← show orbit τ (orbit τ e (B.time - (m : ℤ))) m =
        (successor τ ^ (m : ℤ)) (orbit τ e (B.time - (m : ℤ))) by rfl, orbit_from_orbit,
      sub_add_cancel]
  have heq := (successor τ).injective.iterate m (hfollow.trans htime.symm)
  rw [heq] at hd hv
  have hh := B.earliest _ hd hv
  omega

end Lorentz.UniqueRay
