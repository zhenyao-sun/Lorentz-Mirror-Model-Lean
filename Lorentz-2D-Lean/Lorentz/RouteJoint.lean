module

public import Lorentz.StripWeights
public import Lorentz.SupportingArc

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery

/-- Move a short-end entry into the common cut of the overlapping strips. -/
def liftCutStub {small whole : Finset Vertex} (hsub : small ⊆ whole)
    (stub : CutStub small) (hin : stub.dart.tail ∉ whole) : CutStub whole :=
  ⟨stub.dart, hsub stub.head_inside, hin⟩

/-- A cut terminal path survives adding vertices to the cut if both its
outside ends remain outside. This is also the removal of unused interior cuts. -/
theorem liftCutStub_trace_eq {small whole : Finset Vertex} (hsub : small ⊆ whole)
    (stub : CutStub small) (hin : stub.dart.tail ∉ whole) (ω : Config) (last : Dart)
    (hlast : (stub.trace ω).getLast? = some last) (hout : last.head ∉ whole) :
    (liftCutStub hsub stub hin).trace ω = stub.trace ω := by
  symm
  refine eq_cutTrace_of_follows_exit (liftCutStub hsub stub hin) ω _ (terminal_head?_eq stub ω)
    (stub.trace_follows ω) ?_ ⟨last, hlast, hout⟩
  intro i hi
  apply hsub
  apply terminal_dropLast_head_inside stub ω
  have hn : i < (stub.trace ω).dropLast.length := by
    rw [List.length_dropLast]
    omega
  simpa only [List.getElem_dropLast] using (List.getElem_mem (l := (stub.trace ω).dropLast) hn)

/-- A concrete joint of two cut strips. The two original terminal lists are
lifted into their union cut, so the switch produces a joined route and one
leftover without any assumptions about continuation beyond the short ends. -/
theorem two_strip_route_switch {horizontal transverse : Finset Vertex}
    (left : CutStub horizontal) (right : CutStub transverse) (ω : Config) (leftLast rightLast : Dart)
    (hlast : (left.trace ω).getLast? = some leftLast)
    (hrlast : (right.trace ω).getLast? = some rightLast)
    (hLeftTail : left.dart.tail ∉ horizontal ∪ transverse)
    (hRightTail : right.dart.tail ∉ horizontal ∪ transverse)
    (hLeftHead : leftLast.head ∉ horizontal ∪ transverse)
    (hRightHead : rightLast.head ∉ horizontal ∪ transverse)
    (hstarts : left.dart ≠ right.dart) (hends : left.dart ≠ rightLast.reverse)
    (hstrip : ∀ d ∈ right.trace ω,
      (left.dart.tail.1 < d.tail.1 ∧ d.tail.1 < leftLast.head.1) ∧
      (left.dart.tail.1 < d.head.1 ∧ d.head.1 < leftLast.head.1))
    (hub : right.dart.tail.2 < left.dart.tail.2)
    (hua : left.dart.tail.2 ≤ rightLast.head.2)
    (hbelow : ∀ d ∈ left.trace ω, right.dart.tail.2 < d.tail.2 ∧ right.dart.tail.2 < d.head.2)
    (habove : ∀ d ∈ left.trace ω, d.tail.2 ≤ rightLast.head.2 ∧ d.head.2 ≤ rightLast.head.2) :
    let L := liftCutStub (Finset.subset_union_left : horizontal ⊆ horizontal ∪ transverse) left hLeftTail
    let R := liftCutStub (Finset.subset_union_right : transverse ⊆ horizontal ∪ transverse) right hRightTail
    ∃ x ∈ horizontal ∪ transverse, ∃ pairing : Pairing, pairing ≠ ω x ∧
      let out := switch ω x pairing
      (L.trace out).getLast? = some rightLast ∧ (R.trace out).getLast? = some leftLast ∧
      (∀ d ∈ L.trace out, d ∈ left.trace ω ∨ d ∈ right.trace ω) ∧
      (∀ d ∈ R.trace out, d ∈ left.trace ω ∨ d ∈ right.trace ω) ∧
      ω ∈ oneSwitchCandidates L out (terminalSites R out) := by
  let U := horizontal ∪ transverse
  let L := liftCutStub (Finset.subset_union_left : horizontal ⊆ U) left hLeftTail
  let R := liftCutStub (Finset.subset_union_right : transverse ⊆ U) right hRightTail
  have hl : L.trace ω = left.trace ω := liftCutStub_trace_eq _ _ _ _ _ hlast hLeftHead
  have hr : R.trace ω = right.trace ω := liftCutStub_trace_eq _ _ _ _ _ hrlast hRightHead
  have hLlast : (L.trace ω).getLast? = some leftLast := by rwa [hl]
  have hRlast : (R.trace ω).getLast? = some rightLast := by rwa [hr]
  have hdis := terminalSupports_disjoint ω L R (fun he ↦ hstarts (congrArg CutStub.dart he)) (by
    intro he
    apply hends
    exact (congrArg CutStub.dart he).trans (reverseStub_dart_of_last R ω rightLast hRlast))
  obtain ⟨base, hfirst⟩ := strip_overlap_firstContact L R ω leftLast rightLast hLlast hRlast
    (by rwa [hr]) hub hua (by rwa [hl]) (by rwa [hl])
  obtain ⟨b, pre, post, before, rest, _, hLeft, hRight, hp, hLeftOut, hRightOut, hinv⟩ :=
    firstContact_terminal_switch_with_inverse L R ω base hfirst hdis
  have hkeep : base ∈ eraseCutTrace L ω := List.mem_of_find?_eq_some hfirst
  have hmem := arrivals_mem_dart ((eraseCutTrace_sublist L ω).subset hkeep)
  refine ⟨base.site, terminal_dropLast_head_inside L ω hmem, _, hp, ?_, ?_, ?_, ?_, hinv⟩
  · rw [hLeftOut]
    rw [hRight] at hRlast
    simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons] using hRlast
  · rw [hRightOut]
    rw [hLeft] at hLlast
    simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons] using hLlast
  · intro d hd
    rw [hLeftOut] at hd
    rw [← hl, ← hr, hLeft, hRight]
    simp only [List.mem_append, List.mem_cons] at hd ⊢
    rcases hd with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · intro d hd
    rw [hRightOut] at hd
    rw [← hl, ← hr, hLeft, hRight]
    simp only [List.mem_append, List.mem_cons] at hd ⊢
    rcases hd with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))

end Lorentz.Geometry
