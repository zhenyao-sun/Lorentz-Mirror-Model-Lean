import LorentzMirror.Escape.RootLate.WitnessContactFirstEntry

namespace LorentzMirror.Retention.BoxOrientation

open ArrowGraph
open scoped Classical

variable {d : ℕ} {region : Finset (Site d)} (B : BoxOrientation region ∅)

/-- A bond touching an erased site yields an erased arrival on the same
physical path. At the outgoing half of an outer face, use the immediately
preceding matching arrow. -/
theorem witnessContact_has_erasedArrival_on_path
    (P : B.graph.DirectedAssignment) (inside : Set (Site d))
    (hsub : inside ⊆ (region : Set (Site d))) (a : B.Label)
    (htouch : (B.travel a).1 ∈ inside ∨ (reverseState (B.travel a)).1 ∈ inside) :
    ∃ e ∈ B.erasedArrival inside, P.Follows B.graph e a := by
  cases a with
  | inl orig =>
    rcases htouch with ht | hh
    · let t : B.graph.Departure := ⟨.inl orig,Option.some_ne_none _⟩
      let e := P.pair.symm t
      have hp : P.pair e = t := P.pair.apply_symm_apply t
      have he : B.graph.head e.val = some orig.val.1 := (P.atVertex e).symm.trans
        (congrArg (fun o : B.graph.Departure => B.graph.tail o.val) hp)
      have hn : P.next B.graph e.val = some (.inl orig) := by
        simp [DirectedAssignment.next,hp,t]
      exact ⟨e.val,⟨orig.val.1,ht,he⟩,.head hn .refl⟩
    · have hk : physicalBond orig.val ∈ keptBonds region ∅ :=
        physicalBond_mem_keptBonds.mpr ⟨Set.notMem_empty _,orig.property.1,hsub hh⟩
      have he : B.graph.head (.inl orig) = some (reverseState orig.val).1 := by
        exact ite_eq_left hk
      exact ⟨.inl orig,⟨(reverseState orig.val).1,hh,he⟩,.refl⟩
  | inr orig =>
    rw [BoxOrientation.travel,reverseState_reverseState] at htouch
    have hh : orig.val.val.1 ∈ inside := htouch.resolve_left (fun ht =>
      orig.property (physicalBond_mem_keptBonds.mpr
        ⟨Set.notMem_empty _,orig.val.property.1,hsub ht⟩))
    exact ⟨.inr orig,⟨orig.val.val.1,hh,rfl⟩,.refl⟩

end LorentzMirror.Retention.BoxOrientation
