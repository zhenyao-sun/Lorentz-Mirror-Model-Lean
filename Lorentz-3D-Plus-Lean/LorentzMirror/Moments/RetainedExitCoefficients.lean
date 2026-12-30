import LorentzMirror.Moments.ConditionalEndpointPayoff
import LorentzMirror.Escape.Retention.TerminalConnection

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open LorentzMirror.Homogenization
open scoped Classical ENNReal BigOperators

namespace ArrowGraph

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] (G : ArrowGraph V E)

theorem supported_connection_ratio_all (P : G.AcyclicAssignments) (s : G.Source) (t : G.Sink) :
    (Nat.card {Q : G.AcyclicAssignments // EndsAt (Q.val.next G) s.val t.val} : ℝ) /
      Nat.card G.AcyclicAssignments = G.supportGraph.connectionValue s.val t.val := by
  let H := G.supportGraph
  let e := G.supportAcyclicEquiv P.val
  let φ : {Q : G.AcyclicAssignments // EndsAt (Q.val.next G) s.val t.val} ≃
      {Q : H.DirectedAssignment // Q.Acyclic H ∧ EndsAt (Q.next H) s.val t.val} :=
    { toFun q := ⟨(e q.val).val,(e q.val).property,by
        rw [G.supportAcyclic_next P.val q.val]
        exact q.property⟩
      invFun q := ⟨e.symm ⟨q.val,q.property.1⟩,by
        have hh := G.supportAcyclic_next P.val (e.symm ⟨q.val,q.property.1⟩)
        change (e (e.symm ⟨q.val,q.property.1⟩)).val.next H = _ at hh
        rw [e.apply_symm_apply] at hh
        rw [← hh]
        exact q.property.2⟩
      left_inv q := by
        apply Subtype.ext
        exact e.symm_apply_apply q.val
      right_inv q := by
        apply Subtype.ext
        exact congrArg (fun a : H.AcyclicAssignments => a.val) (e.apply_symm_apply ⟨q.val,q.property.1⟩) }
  have hs : H.tail s.val = none := by
    cases hh : H.tail s.val with
    | none => rfl
    | some x => exact ((Option.some_ne_none _) (((
        G.support_tail_iff s.val x).mp hh).symm.trans s.property)).elim
  have ht : H.head t.val = none := by
    cases hh : H.head t.val with
    | none => rfl
    | some x => exact ((Option.some_ne_none _) (((
        G.support_head_iff t.val x).mp hh).symm.trans t.property)).elim
  have h := H.terminal_connection_ratio_all hs ht G.support_has_exit
    (H.balanced_of_assignment (e P).val) ⟨e P⟩
  rw [Nat.card_congr φ, Nat.card_congr e]
  exact h

end ArrowGraph

namespace BoxOrientation

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
    (B : BoxOrientation region cuts) (flags : region → Bool)
    (known : region → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known))
    (a : B.Entry) (b : B.Out) (hb : physicalBond b.val ∉ keptBonds region cuts)

/-- The complete fair conditional exit coefficient, including direct
terminal labels and impossible exits into a different direct label. -/
theorem fairPhysicalExit_connectionValue (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0) :
    let C := B.physicalCompression flags known hW
    let E : Set (FairProfile region cuts) := {u | B.ObservedProfile flags known u.1 ∧
      B.SignsAgree u ∧
      boxPartner (profileEnvironment region u.1) (B.entryTerminal a) = B.exitTerminal b hb}
    let F := (↑(Finset.univ.map (B.compressedFairProfile flags known hW)) : Set (FairProfile region cuts))
    ((ProbabilityTheory.cond (fairProfileLaw region cuts p) F) E).toReal =
      C.graph.supportGraph.connectionValue (B.compressedSource flags known hW a).val
        (B.compressedSink flags known hW b hb).val := by
  intro C E F
  let s := B.compressedSource flags known hW a
  let t := B.compressedSink flags known hW b hb
  let D := (Finset.univ : Finset C.graph.AcyclicAssignments).filter fun Q =>
    EndsAt (Q.val.next C.graph) s.val t.val
  have hE : E = (↑((D ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
      (B.compressedFairProfile flags known hW)) : Set (FairProfile region cuts)) := by
    ext u
    exact (B.mem_compressedFairExit_iff flags known hW a b hb u).symm
  rw [hE,B.compressedFairProfile_cond_active flags known hW p D hpos,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [show D.card = Fintype.card {Q : C.graph.AcyclicAssignments //
      EndsAt (Q.val.next C.graph) s.val t.val} from (Fintype.card_subtype _).symm]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact C.graph.supported_connection_ratio_all
    (B.compressedCompletionsEquiv flags known hW (Classical.choice hW)) s t

/-- The weighted pair payoff has the same coefficient for all source
and sink labels. -/
theorem fairPhysicalExit_endpointPower_all (p r : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0) :
    let C := B.physicalCompression flags known hW
    let E : Set (FairProfile region cuts) := {u | B.ObservedProfile flags known u.1 ∧
      B.SignsAgree u ∧
      boxPartner (profileEnvironment region u.1) (B.entryTerminal a) = B.exitTerminal b hb}
    let F := (↑(Finset.univ.map (B.compressedFairProfile flags known hW)) : Set (FairProfile region cuts))
    let q := ‖bondMidpoint b.val - bondMidpoint (B.entryTerminal a).val.val‖^r
    (∫ u, E.indicator (fun _ => q) u ∂ProbabilityTheory.cond (fairProfileLaw region cuts p) F) =
      C.graph.supportGraph.connectionValue (B.compressedSource flags known hW a).val
        (B.compressedSink flags known hW b hb).val * q := by
  intro C E F q
  rw [integral_indicator E.toFinite.measurableSet, setIntegral_const, smul_eq_mul]
  congr 1
  exact B.fairPhysicalExit_connectionValue flags known hW a b hb p hpos

end BoxOrientation

end LorentzMirror.Retention
