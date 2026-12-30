import LorentzMirror.Escape.Retention.AssignmentSupport
import LorentzMirror.Escape.Retention.PhysicalExit
import LorentzMirror.Escape.Retention.PhysicalLaw

namespace LorentzMirror.Retention

open scoped Classical

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]

/-- The terminal-connection count on a graph with arbitrary vertex type
is the inverse Laplacian entry on its finite set of occupied sites. -/
theorem ArrowGraph.terminal_connection_ratio_support (G : ArrowGraph V E)
    (P : G.DirectedAssignment) (hP : P.Acyclic G) {s t : E} {x y : G.OccupiedSite}
    (hs : G.tail s = none) (ht : G.head t = none)
    (hx : G.head s = some x.val) (hy : G.tail t = some y.val) :
    (Nat.card {Q : G.DirectedAssignment // Q.Acyclic G ∧ EndsAt (Q.next G) s t} : ℝ) /
      Nat.card {Q : G.DirectedAssignment // Q.Acyclic G} =
    ((exitLaplacian (fun v (a : G.supportGraph.ExitArrow v) => G.supportGraph.head a.val)).map
      (Int.castRingHom ℝ))⁻¹ x y := by
  let H := G.supportGraph
  let R := G.supportAcyclicEquiv P
  let Q := R ⟨P,hP⟩
  have hxs : H.head s = some x := (G.support_head_iff s x).mpr hx
  have hys : H.tail t = some y := (G.support_tail_iff t y).mpr hy
  have hss : H.tail s = none := by
    cases h : H.tail s with
    | none => rfl
    | some v =>
      have ht' := (G.support_tail_iff s v).mp h
      rw [hs] at ht'
      contradiction
  have hts : H.head t = none := by
    cases h : H.head t with
    | none => rfl
    | some v =>
      have ht' := (G.support_head_iff t v).mp h
      rw [ht] at ht'
      contradiction
  have hcard := H.terminal_connection_ratio hss hts hxs hys
    (G.support_has_exit) (H.balanced_of_assignment Q.val) ⟨Q⟩
  let eG : {Q : G.DirectedAssignment // Q.Acyclic G ∧ EndsAt (Q.next G) s t} ≃
      {Q : {Q : G.DirectedAssignment // Q.Acyclic G} // EndsAt (Q.val.next G) s t} :=
    ⟨fun Q => ⟨⟨Q.val,Q.property.1⟩,Q.property.2⟩,
      fun Q => ⟨Q.val.val,Q.val.property,Q.property⟩,fun _ => rfl,fun _ => rfl⟩
  let eH : {Q : H.DirectedAssignment // Q.Acyclic H ∧ EndsAt (Q.next H) s t} ≃
      {Q : {Q : H.DirectedAssignment // Q.Acyclic H} // EndsAt (Q.val.next H) s t} :=
    ⟨fun Q => ⟨⟨Q.val,Q.property.1⟩,Q.property.2⟩,
      fun Q => ⟨Q.val.val,Q.val.property,Q.property⟩,fun _ => rfl,fun _ => rfl⟩
  let e := R.subtypeEquiv
    (p := fun Q : {Q : G.DirectedAssignment // Q.Acyclic G} => EndsAt (Q.val.next G) s t)
    (q := fun Q : {Q : H.DirectedAssignment // Q.Acyclic H} => EndsAt (Q.val.next H) s t)
    (fun Q => by
    change EndsAt (Q.val.next G) s t ↔ EndsAt ((G.supportAcyclicEquiv P Q).val.next H) s t
    rw [G.supportAcyclic_next])
  rw [Nat.card_congr (eG.trans (e.trans eH.symm)), Nat.card_congr R]
  exact hcard


namespace BoxOrientation

open MeasureTheory ProbabilityTheory

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))

/-- When all local restrictions are already encoded in the arrow graph,
the conditional physical exit probability is the inverse Laplacian entry.
The finite physical law supplies the conditional measure and the matching
travels to the same outgoing half-bond as the assigned path. -/
theorem physicalProfile_exit_toReal (p : ℝ)
    (a : B.Entry) (b : B.Out) (hb : physicalBond b.val ∉ keptBonds region cuts)
    (x y : B.graph.OccupiedSite)
    (hx : B.graph.head (Sum.inr a) = some x.val)
    (hy : B.graph.tail (Sum.inl b) = some y.val)
    (P : B.graph.DirectedAssignment) (hP : P.Acyclic B.graph)
    (hall : ∀ Q : B.graph.DirectedAssignment, Q.Acyclic B.graph → B.ActiveReport flags known Q)
    (hpos : markedProfileLaw (↥region) d p
      (Finset.univ.map (B.physicalProfile flags known)) ≠ 0) :
    let W : Finset (B.ActiveCompletions flags known) :=
      Finset.univ.filter fun Q => EndsAt (Q.val.next B.graph) (Sum.inr a) (Sum.inl b)
    ((markedProfileLaw (↥region) d p)[
      (↑((W ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
        (B.physicalProfile flags known)) : Set (MarkedProfile (↥region) d)) |
      (↑(Finset.univ.map (B.physicalProfile flags known)) : Set (MarkedProfile (↥region) d))]).toReal =
      ((exitLaplacian (fun v (c : B.graph.supportGraph.ExitArrow v) =>
        B.graph.supportGraph.head c.val)).map (Int.castRingHom ℝ))⁻¹ x y := by
  let W : Finset (B.ActiveCompletions flags known) :=
    Finset.univ.filter fun Q => EndsAt (Q.val.next B.graph) (Sum.inr a) (Sum.inl b)
  change ((markedProfileLaw (↥region) d p)[
    (↑((W ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
      (B.physicalProfile flags known)) : Set (MarkedProfile (↥region) d)) |
    (↑(Finset.univ.map (B.physicalProfile flags known)) : Set (MarkedProfile (↥region) d))]).toReal = _
  rw [B.physicalProfile_cond flags known p W hpos, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  let e : B.ActiveCompletions flags known ≃ {Q : B.graph.DirectedAssignment // Q.Acyclic B.graph} :=
    (Equiv.refl B.graph.DirectedAssignment).subtypeEquiv
      fun Q => ⟨And.left, fun h => ⟨h,hall Q h⟩⟩
  let W' := {Q : B.graph.DirectedAssignment //
    Q.Acyclic B.graph ∧ EndsAt (Q.next B.graph) (Sum.inr a) (Sum.inl b)}
  let eW : {Q : B.ActiveCompletions flags known //
      EndsAt (Q.val.next B.graph) (Sum.inr a) (Sum.inl b)} ≃ W' :=
    ⟨fun Q => ⟨Q.val.val,Q.val.property.1,Q.property⟩,
      fun Q => ⟨⟨Q.val,Q.property.1,hall _ Q.property.1⟩,Q.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  have hW : W.card = Nat.card W' := by
    rw [← Nat.card_congr eW, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hW, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  exact B.graph.terminal_connection_ratio_support P hP rfl
    (B.head_eq_none_iff.mpr ⟨b,rfl,hb⟩) hx hy

end BoxOrientation

end LorentzMirror.Retention
