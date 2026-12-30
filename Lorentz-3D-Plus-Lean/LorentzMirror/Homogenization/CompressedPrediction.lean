import LorentzMirror.Escape.Retention.PhysicalCompression
import LorentzMirror.Escape.Retention.PhysicalExitLaw
import LorentzMirror.Escape.Retention.TerminalConnection

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention

/-- The conditioning is on the actual marked physical profile, with every
reported transition contracted. There is no restriction on acyclic
completions of the resulting graph. The Green function is taken on its
occupied sites, with terminal-to-terminal labels handled directly. -/
theorem compressed_physical_exit_probability {d : ℕ} {region : Finset (Site d)}
    {cuts : Set (PhysicalBond d)} (B : BoxOrientation region cuts)
    (flags : ↥region → Bool) (known : ↥region → Port d → Option (Port d))
    (p : ℝ) (hW : Nonempty (B.ActiveCompletions flags known))
    (s t : (B.physicalCompression flags known hW).Label)
    (hs : (B.physicalCompression flags known hW).graph.tail s = none)
    (ht : (B.physicalCompression flags known hW).graph.head t = none)
    (hpos : markedProfileLaw (↥region) d p
      (Finset.univ.map (B.compressedPhysicalProfile flags known hW)) ≠ 0) :
    let G := (B.physicalCompression flags known hW).graph
    let D : Finset G.AcyclicAssignments := Finset.univ.filter fun P =>
      EndsAt (P.val.next G) s t
    ((markedProfileLaw (↥region) d p)[
      (↑((D ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
        (B.compressedPhysicalProfile flags known hW)) : Set (MarkedProfile (↥region) d)) |
      (↑(Finset.univ.map (B.compressedPhysicalProfile flags known hW)) :
        Set (MarkedProfile (↥region) d))]).toReal =
      haveI := Fintype.ofFinite (B.physicalCompression flags known hW).Label
      G.supportGraph.connectionValue s t := by
  classical
  let C := B.physicalCompression flags known hW
  let G := C.graph
  let H := G.supportGraph
  letI := Fintype.ofFinite C.Label
  let D : Finset G.AcyclicAssignments := Finset.univ.filter fun P =>
    EndsAt (P.val.next G) s t
  change ((markedProfileLaw (↥region) d p)[
      (↑((D ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
        (B.compressedPhysicalProfile flags known hW)) : Set (MarkedProfile (↥region) d)) |
      (↑(Finset.univ.map (B.compressedPhysicalProfile flags known hW)) :
        Set (MarkedProfile (↥region) d))]).toReal = H.connectionValue s t
  rw [B.compressedPhysicalProfile_cond flags known p hW D hpos, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  let W := (B.compressedCompletionsEquiv flags known hW) (Classical.choice hW)
  let e := G.supportAcyclicEquiv W.val
  let eD : {P : G.AcyclicAssignments // EndsAt (P.val.next G) s t} ≃
      {P : H.DirectedAssignment // P.Acyclic H ∧ EndsAt (P.next H) s t} :=
    (e.subtypeEquiv
      (p := fun P : G.AcyclicAssignments => EndsAt (P.val.next G) s t)
      (q := fun P : H.AcyclicAssignments => EndsAt (P.val.next H) s t)
      (fun P => by
        change EndsAt (P.val.next G) s t ↔
          EndsAt ((G.supportAcyclicEquiv W.val P).val.next G.supportGraph) s t
        rw [G.supportAcyclic_next])).trans
      ⟨fun P => ⟨P.val.val, P.val.property, P.property⟩,
        fun P => ⟨⟨P.val, P.property.1⟩, P.property.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hD : D.card = Nat.card {P : H.DirectedAssignment //
      P.Acyclic H ∧ EndsAt (P.next H) s t} := by
    rw [← Nat.card_congr eD, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hS : H.tail s = none := by
    cases h : H.tail s with
    | none => rfl
    | some x => exact False.elim (Option.some_ne_none _ (((G.support_tail_iff s x).mp h).symm.trans hs))
  have hT : H.head t = none := by
    cases h : H.head t with
    | none => rfl
    | some x => exact False.elim (Option.some_ne_none _ (((G.support_head_iff t x).mp h).symm.trans ht))
  rw [hD, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  exact H.terminal_connection_ratio_all hS hT G.support_has_exit
    (H.balanced_of_assignment (e W).val) ⟨e W⟩

end LorentzMirror.Homogenization
