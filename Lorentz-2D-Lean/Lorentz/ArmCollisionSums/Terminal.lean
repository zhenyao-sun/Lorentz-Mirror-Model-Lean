module

public import Lorentz.TerminalPacking
public import Lorentz.LocalCounts.TerminalPaths
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Function Lorentz.Surgery Lorentz.LocalCounts
open Classical

/-- Incidence of a lattice site with a physical terminal path. -/
def touches (x : Vertex) (l : List Dart) : Prop :=
  ∃ d ∈ l, d.head = x ∨ d.tail = x

theorem touches_reverse (x : Vertex) (l : List Dart) :
    touches x (l.reverse.map Dart.reverse) ↔ touches x l := by
  unfold touches
  simp only [List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, h⟩
    rw [Dart.head_reverse, show d.reverse.tail = d.head from rfl] at h
    exact ⟨d, hd, h.symm⟩
  · rintro ⟨d, hd, h⟩
    refine ⟨d.reverse, ⟨d, hd, rfl⟩, ?_⟩
    rw [Dart.head_reverse, show d.reverse.tail = d.head from rfl]
    exact h.symm

private theorem incoming_of_touches {inside : Finset Vertex} (ω : Config)
    (a : CutStub inside) {x : Vertex} (hx : x ∈ inside) :
    touches x (a.trace ω) → ∃ d ∈ a.trace ω, d.head = x := by
  rintro ⟨d, hd, hdhead | hdtail⟩
  · exact ⟨d, hd, hdhead⟩
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem hd
  rw [a.trace_getElem] at he
  cases n with
  | zero =>
    rw [iterate_zero_apply] at he
    exact (a.tail_outside (by simpa [he, hdtail] using hx)).elim
  | succ n =>
    have hn' : n < (a.trace ω).length := by omega
    refine ⟨(a.trace ω)[n], List.getElem_mem hn', ?_⟩
    rw [a.trace_getElem]
    rw [iterate_succ_apply'] at he
    exact (successor_tail ω _).symm.trans ((congrArg Dart.tail he).trans hdtail)

/-- Exactly one inward stub is selected per unoriented terminal path. -/
noncomputable def terminals (inside : Finset Vertex) (ω : Config) : Finset (CutStub inside) := by
  classical
  exact Finset.univ.filter fun a =>
    Fintype.equivFin (CutStub inside) a < Fintype.equivFin (CutStub inside) (otherEnd a ω)

/-- Each inside site belongs to at most two terminal paths. Each oriented
incidence has a distinct incoming port, and reversal pairs the incidences. -/
theorem terminals_touching_card_le_two {inside : Finset Vertex} {x : Vertex}
    (hx : x ∈ inside) (ω : Config) :
    ((terminals inside ω).filter fun a : CutStub inside => touches x (a.trace ω)).card ≤ 2 := by
  classical
  let A : Finset (CutStub inside) := Finset.univ.filter (fun a : CutStub inside => touches x (a.trace ω))
  have hin (a : A) : ∃ d ∈ (a : CutStub inside).trace ω, d.head = x :=
    incoming_of_touches ω a hx (Finset.mem_filter.mp a.property).2
  choose d hd hhead using hin
  have hinj : Injective (fun a : A => (d a).direction) := by
    intro a b hab
    have he : d a = d b := by
      have hr : (d a).reverse = (d b).reverse :=
        Dart.ext ((hhead a).trans (hhead b).symm) (congrArg Direction.opposite hab)
      simpa using congrArg Dart.reverse hr
    have hdb : d a ∈ (b : CutStub inside).trace ω := by rw [he]; exact hd b
    have hab' : (a : CutStub inside) = (b : CutStub inside) :=
      eq_stub_of_shared_dart ω (a : CutStub inside) (b : CutStub inside) (d a) (hd a) hdb
    exact Subtype.ext hab'
  have hcard : A.card ≤ 4 := by
    have h := Fintype.card_le_of_injective _ hinj
    rwa [Fintype.card_coe, show Fintype.card Direction = 4 by decide] at h
  have htwo := orientedCount_eq_two_mul (inside := inside) (touches x) (touches_reverse x) ω
  change A.card = 2 * unorientedCount (inside := inside) (touches x) ω at htwo
  have heq : (terminals inside ω).filter (fun a => touches x (a.trace ω)) =
      Finset.univ.filter (fun a : CutStub inside => touches x (a.trace ω) ∧
        Fintype.equivFin (CutStub inside) a < Fintype.equivFin (CutStub inside) (otherEnd a ω)) := by
    unfold terminals
    rw [Finset.filter_filter]
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  rw [heq]
  change unorientedCount (inside := inside) (touches x) ω ≤ 2
  omega

end Lorentz.ArmCollisionSums
