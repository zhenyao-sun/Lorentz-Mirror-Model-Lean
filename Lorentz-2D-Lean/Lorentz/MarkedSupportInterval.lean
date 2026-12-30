module

public import Lorentz.CircuitLossEvent
public import Lorentz.TaggedArcSwitch

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.Surgery

/-- A confined followed interval aligned with its first dart on a terminal
trace occurs there contiguously, in the same orientation. -/
theorem terminal_contains_confined_interval {inside : Finset Vertex} (ω : Config)
    (a : CutStub inside) (l : List Dart) (start : Dart) (hhead : l.head? = some start)
    (hfollow : TraceSegment.follows ω l) (hStart : start ∈ a.trace ω)
    (hinside : ∀ d ∈ l, d.head ∈ inside) : l.IsInfix (a.trace ω) := by
  obtain ⟨n,hn,hD⟩ := List.getElem_of_mem hStart
  rw [a.trace_getElem] at hD
  have hle : n ≤ a.exitIndex ω := by simpa using hn
  have hIter (j : ℕ) (hj : j < l.length) : l[j] = (successor ω)^[j+n] a.dart := by
    rw [follows_getElem_iterate ω start l hhead hfollow, iterate_add_apply, hD]
  have hlen : n + l.length ≤ (a.trace ω).length := by
    by_contra! h
    let j := a.exitIndex ω - n
    have hj : j < l.length := by simp only [CutStub.trace_length] at h; dsimp [j]; omega
    have hm := hinside l[j] (List.getElem_mem hj)
    rw [hIter j hj, Nat.sub_add_cancel hle] at hm
    exact a.head_exitIndex ω hm
  apply List.infix_iff_getElem?.mpr
  refine ⟨n, by omega, ?_⟩
  intro j hj
  rw [List.getElem?_eq_getElem (by omega), a.trace_getElem]
  rw [hIter j hj]

/-- The marked interval in a supporting cut lies either on a terminal in that
cut or on a confined circuit. The result remains valid if the new cut is
larger than the cut used to observe the interval. -/
theorem confined_interval_terminal_or_circuit {inside : Finset Vertex} (ω : Config)
    (l : List Dart) (start : Dart) (hhead : l.head? = some start) (hfollow : TraceSegment.follows ω l)
    (hinside : ∀ d ∈ l, d.tail ∈ inside ∧ d.head ∈ inside) :
    (∃ a : CutStub inside, l.IsInfix (a.trace ω)) ∨
      (Periodic ω start ∧ (∀ d ∈ circuitTrace ω start, d.head ∈ inside ∧ d.tail ∈ inside) ∧
        ∀ d ∈ l, d ∈ circuitTrace ω start) := by
  by_cases h : ∃ a : CutStub inside, ∃ d ∈ a.trace ω, d.bond = start.bond
  · obtain ⟨a,d,hd,he⟩ := h
    rcases (Dart.bond_eq_iff d start).mp he with he | he
    · exact Or.inl ⟨a,terminal_contains_confined_interval ω a l start hhead hfollow
        (he ▸ hd) (fun d hd ↦ (hinside d hd).2)⟩
    · have hm : start ∈ (reverseStub a ω).trace ω := by
        rw [reverseStub_trace]
        exact List.mem_map.mpr ⟨d,List.mem_reverse.mpr hd,by rw [he,Dart.reverse_reverse]⟩
      exact Or.inl ⟨_,terminal_contains_confined_interval ω (reverseStub a ω) l start hhead hfollow hm
        (fun d hd ↦ (hinside d hd).2)⟩
  · have hStart : start ∈ l := List.mem_of_head? hhead
    obtain ⟨hp,hconf⟩ := circuit_of_missing_terminal_tag ω start (hinside start hStart).1 (hinside start hStart).2 h
    refine Or.inr ⟨hp,hconf,?_⟩
    intro d hd
    obtain ⟨j,hj,he⟩ := List.getElem_of_mem hd
    rw [follows_getElem_iterate ω start l hhead hfollow] at he
    exact (mem_circuitTrace_iff hp).mpr ⟨j,he⟩

end Lorentz.Geometry
