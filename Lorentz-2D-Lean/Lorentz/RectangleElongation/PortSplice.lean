module

public import Lorentz.RectangleElongation.Clipping
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical Function Lorentz.Geometry Lorentz.LocalCounts Lorentz.Surgery

theorem trace_support_mono {l r : List Dart} (h : ∀ d ∈ l, d ∈ r) :
    TraceSegment.support l ⊆ TraceSegment.support r := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (h d hd))

theorem trace_support_union {l a b : List Dart} (h : ∀ d ∈ l, d ∈ a ∨ d ∈ b) :
    TraceSegment.support l ⊆ TraceSegment.support a ∪ TraceSegment.support b := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  exact Finset.mem_union.mpr ((h d hd).imp
    (fun h' ↦ List.mem_toFinset.mpr (List.mem_map_of_mem h'))
    (fun h' ↦ List.mem_toFinset.mpr (List.mem_map_of_mem h')))

private theorem terminal_next {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (pre : List Dart) (d f : Dart) (rest : List Dart)
    (he : a.trace ω = pre ++ d :: f :: rest) : successor ω d = f := by
  have h := a.trace_follows ω
  rw [he] at h
  exact (List.isChain_append_cons_cons.mp h).2.1

/-- The two local passages are exchanged at the specified occurrences.
This version leaves the right and left continuation lists intact, which
is needed when their separate interior gate cuts are restored. -/
theorem marked_swap {inside : Finset Vertex} (ω : Config) (a b : CutStub inside)
    (pre post pre' post' : List Dart) (d e : Dart)
    (ha : a.trace ω = pre ++ d :: post) (hb : b.trace ω = pre' ++ e :: post')
    (hna : post ≠ []) (hnb : post' ≠ [])
    (hsite : d.head = e.head)
    (hdis : Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω))) :
    let p := crossPairing (ω d.head) d.direction.opposite e.direction.opposite
    let out := switch ω d.head p
    p ≠ ω d.head ∧ a.trace out = pre ++ d :: post' ∧ b.trace out = pre' ++ e :: post := by
  cases post with
  | nil => exact (hna rfl).elim
  | cons da ra =>
    cases post' with
    | nil => exact (hnb rfl).elim
    | cons eb rb =>
      have haNext := terminal_next a ω pre d da ra ha
      have hbNext := terminal_next b ω pre' e eb rb hb
      subst da
      subst eb
      have hd : d ∈ a.trace ω := by simp [ha]
      have hdn : successor ω d ∈ a.trace ω := by simp [ha]
      have he : e ∈ b.trace ω := by simp [hb]
      obtain ⟨h₁,h₂⟩ := contact_port_hypotheses_of_disjoint ω _ _ d e hd hdn he hsite hdis
      refine ⟨(cross_successors ω d e hsite h₁ h₂).2.2,
        terminal_trace_after_cross_switch a b ω d e pre rb ra pre' ha hb hsite hdis, ?_⟩
      have h := terminal_trace_after_cross_switch b a ω e d pre' ra rb pre hb ha hsite.symm hdis.symm
      dsimp only at h
      rwa [← hsite, ← crossPairing_comm_of_disjoint _ _ _ h₁ h₂] at h

/-- All four bonds at a switch already belong to the two passages. A
third passage disjoint from both has the same finite trace. -/
theorem marked_swap_preserves {inside : Finset Vertex} (ω : Config)
    (a b extra : CutStub inside) (d e : Dart)
    (ha : d ∈ (a.trace ω).dropLast) (hb : e ∈ (b.trace ω).dropLast)
    (hsite : d.head = e.head)
    (hAB : Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω)))
    (hEA : Disjoint (TraceSegment.support (extra.trace ω)) (TraceSegment.support (a.trace ω)))
    (hEB : Disjoint (TraceSegment.support (extra.trace ω)) (TraceSegment.support (b.trace ω)))
    (p : Pairing) : extra.trace (switch ω d.head p) = extra.trace ω := by
  obtain ⟨l,r,hA⟩ := terminal_trace_split_at a ω d ha
  obtain ⟨l',r',hB⟩ := terminal_trace_split_at b ω e hb
  have ha₀ : d ∈ a.trace ω := List.mem_of_mem_dropLast ha
  have ha₁ : successor ω d ∈ a.trace ω := by simp [hA]
  have hb₀ : e ∈ b.trace ω := List.mem_of_mem_dropLast hb
  have hb₁ : successor ω e ∈ b.trace ω := by simp [hB]
  obtain ⟨h₁,h₂⟩ := contact_port_hypotheses_of_disjoint ω _ _ d e ha₀ ha₁ hb₀ hsite hAB
  symm
  apply extra.trace_eq_of_agree_on_reads
  intro v hv
  apply (switch_eq_of_ne _ _ _ _ ?_).symm
  intro heq
  obtain ⟨i,hi,hv⟩ := Finset.mem_image.mp hv
  let f := (successor ω)^[i] extra.dart
  have hi' : i < (extra.trace ω).length := by
    have hh := Finset.mem_range.mp hi
    rw [CutStub.trace_length]
    omega
  have hf : f ∈ extra.trace ω := by
    have hh := List.getElem_mem (l := extra.trace ω) hi'
    rw [extra.trace_getElem] at hh
    exact hh
  have hf' : f.bond ∈ TraceSegment.support (extra.trace ω) :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hf)
  rcases contact_consumes_bonds ω d e f hsite (hv.trans heq) h₁ h₂ with h | h | h | h
  · exact Finset.disjoint_left.mp hEA hf' (h ▸ List.mem_toFinset.mpr (List.mem_map_of_mem ha₀))
  · exact Finset.disjoint_left.mp hEB hf' (h ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hb₀))
  · exact Finset.disjoint_left.mp hEA hf' (h ▸ List.mem_toFinset.mpr (List.mem_map_of_mem ha₁))
  · exact Finset.disjoint_left.mp hEB hf' (h ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hb₁))

theorem mem_dropLast_marked {pre tail : List Dart} {d : Dart} (ht : tail ≠ []) :
    d ∈ (pre ++ d :: tail).dropLast := by
  cases tail with
  | nil => exact (ht rfl).elim
  | cons e rest => simp

theorem terminalParts_last {inside : Finset Vertex} (a b : CutStub inside) {ω ω' : Config}
    {pre pre' tail : List Dart} {d e : Dart} (ht : tail ≠ [])
    (ha : a.trace ω = pre ++ d :: tail) (hb : b.trace ω' = pre' ++ e :: tail) :
    (a.trace ω).getLast? = (b.trace ω').getLast? := by
  cases tail with
  | nil => exact (ht rfl).elim
  | cons f rest =>
    rw [ha,hb,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),List.getLast?_cons_cons,
      List.getLast?_cons_cons]

end Lorentz.RectangleElongation
