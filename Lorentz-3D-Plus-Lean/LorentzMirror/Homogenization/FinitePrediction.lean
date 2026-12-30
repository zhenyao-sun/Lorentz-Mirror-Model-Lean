import LorentzMirror.Moments.FiniteExitLaw

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention
open LorentzMirror.Moments.DirectedNetwork
open scoped Classical

variable {I T E : Type*} (G : DirectedNetwork I T E)

/-- A direct source-to-sink arrow has the same exit in every acyclic
assignment, including graphs with no interior vertices. -/
theorem uniform_assignment_direct_exit [Fintype E] (a : E) (ha : G.arrowGraph.head a = none)
    (hfeas : Nonempty {P : G.arrowGraph.DirectedAssignment // P.Acyclic G.arrowGraph}) :
    (Nat.card {P : G.arrowGraph.DirectedAssignment //
      P.Acyclic G.arrowGraph ∧ EndsAt (P.next G.arrowGraph) a a} : ℝ) /
        Nat.card {P : G.arrowGraph.DirectedAssignment // P.Acyclic G.arrowGraph} = 1 := by
  classical
  let A := {P : G.arrowGraph.DirectedAssignment // P.Acyclic G.arrowGraph}
  let equivalence :
      {P : G.arrowGraph.DirectedAssignment //
        P.Acyclic G.arrowGraph ∧ EndsAt (P.next G.arrowGraph) a a} ≃ A :=
    ⟨fun p => ⟨p.val, p.property.1⟩,
      fun p => ⟨p.val, p.property, EndsAt.terminal (by simp [ArrowGraph.DirectedAssignment.next, ha])⟩,
      fun _ => rfl, fun _ => rfl⟩
  haveI : Finite G.arrowGraph.DirectedAssignment :=
    Finite.of_injective (fun p : G.arrowGraph.DirectedAssignment => p.pair)
      (fun _ _ h => ArrowGraph.DirectedAssignment.ext_pair _ h)
  have hc : Nat.card A ≠ 0 :=
    Nat.card_ne_zero.mpr ⟨hfeas, inferInstance⟩
  rw [Nat.card_congr equivalence]
  exact div_self (by exact_mod_cast hc)


/-- The direct path cannot reach any differently labelled sink. Keeping
labels makes this true even when the terminal locations are equal. -/
theorem uniform_assignment_direct_exit_other (a b : E)
    (ha : G.arrowGraph.head a = none) (hab : a ≠ b) :
    (Nat.card {P : G.arrowGraph.DirectedAssignment //
      P.Acyclic G.arrowGraph ∧ EndsAt (P.next G.arrowGraph) a b} : ℝ) /
        Nat.card {P : G.arrowGraph.DirectedAssignment // P.Acyclic G.arrowGraph} = 0 := by
  classical
  haveI : IsEmpty {P : G.arrowGraph.DirectedAssignment //
      P.Acyclic G.arrowGraph ∧ EndsAt (P.next G.arrowGraph) a b} :=
    ⟨fun p => hab (EndsAt.unique
      (EndsAt.terminal (by simp [ArrowGraph.DirectedAssignment.next, ha])) p.property.2)⟩
  simp

end LorentzMirror.Homogenization
