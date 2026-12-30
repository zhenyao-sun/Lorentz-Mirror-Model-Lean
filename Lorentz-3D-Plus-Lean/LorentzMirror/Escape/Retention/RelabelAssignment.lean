import LorentzMirror.Escape.Retention.AssignmentCount

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical BigOperators

variable {V E F : Type*}

/-- Directed graphs related by a bijective relabelling of the arrows, with
their boundary and interior incidences preserved. -/
structure LabelIso (G : ArrowGraph V E) (H : ArrowGraph V F) where
  equiv : E ≃ F
  tail_eq : ∀ a, H.tail (equiv a) = G.tail a
  head_eq : ∀ a, H.head (equiv a) = G.head a

namespace LabelIso

variable {G : ArrowGraph V E} {H : ArrowGraph V F} (e : LabelIso G H)

def symm : LabelIso H G where
  equiv := e.equiv.symm
  tail_eq a := (e.tail_eq (e.equiv.symm a)).symm.trans (by rw [Equiv.apply_symm_apply])
  head_eq a := (e.head_eq (e.equiv.symm a)).symm.trans (by rw [Equiv.apply_symm_apply])

def arrival : G.Arrival ≃ H.Arrival :=
  e.equiv.subtypeEquiv fun a => (congrArg (· ≠ none) (e.head_eq a)).symm.to_iff

def departure : G.Departure ≃ H.Departure :=
  e.equiv.subtypeEquiv fun a => (congrArg (· ≠ none) (e.tail_eq a)).symm.to_iff

def mapAssignment (P : G.DirectedAssignment) : H.DirectedAssignment where
  pair := e.arrival.symm.trans (P.pair.trans e.departure)
  atVertex a := by
    have h := P.atVertex (e.arrival.symm a)
    change H.tail (e.equiv (P.pair (e.arrival.symm a)).val) = H.head a.val
    rw [e.tail_eq, h]
    exact e.symm.head_eq a.val

theorem mapAssignment_symm (P : G.DirectedAssignment) : e.symm.mapAssignment (e.mapAssignment P) = P := by
  apply DirectedAssignment.ext_pair
  apply Equiv.ext
  intro a
  apply Subtype.ext
  change e.equiv.symm (e.equiv (P.pair ⟨e.equiv.symm (e.equiv a.val), _⟩).val) = (P.pair a).val
  rw [Equiv.symm_apply_apply]
  apply congrArg (fun x : G.Arrival => (P.pair x).val)
  exact Subtype.ext (e.equiv.symm_apply_apply a.val)

variable [DecidableEq V]

theorem mapAssignment_next (P : G.DirectedAssignment) (a : E) :
    (e.mapAssignment P).next H (e.equiv a) = (P.next G a).map e.equiv := by
  unfold DirectedAssignment.next
  by_cases ha : G.head a = none
  · simp [ha, e.head_eq]
  · rw [dite_eq_right ha, dite_eq_right (fun h => ha ((e.head_eq a).symm.trans h))]
    apply congrArg some
    change e.equiv (P.pair ⟨e.equiv.symm (e.equiv a), _⟩).val = e.equiv (P.pair ⟨a, ha⟩).val
    apply congrArg (fun x : G.Arrival => e.equiv (P.pair x).val)
    exact Subtype.ext (e.equiv.symm_apply_apply a)

theorem mapAssignment_acyclic (P : G.DirectedAssignment) (hP : P.Acyclic G) :
    (e.mapAssignment P).Acyclic H := by
  intro b
  obtain ⟨x, rfl⟩ := e.equiv.surjective b
  obtain ⟨y, hy⟩ := EndsAt.exists_of_reachesSink (hP x)
  apply EndsAt.reachesSink (y := e.equiv y) <| ?_
  induction hy with
  | terminal h => exact .terminal (by rw [e.mapAssignment_next, h]; rfl)
  | step h _ ih => exact .step (by rw [e.mapAssignment_next, h]; rfl) ih

/-- Finite acyclic full pairings are invariant under relabelling. -/
def acyclicEquiv : {P : G.DirectedAssignment // P.Acyclic G} ≃
    {P : H.DirectedAssignment // P.Acyclic H} where
  toFun P := ⟨e.mapAssignment P.val, e.mapAssignment_acyclic P.val P.property⟩
  invFun P := ⟨e.symm.mapAssignment P.val, e.symm.mapAssignment_acyclic P.val P.property⟩
  left_inv P := Subtype.ext (e.mapAssignment_symm P.val)
  right_inv P := Subtype.ext (e.symm.mapAssignment_symm P.val)

end LabelIso

variable (G : ArrowGraph V E)

abbrev SourceArrow := {a : E // G.tail a = none}
abbrev ExitArrow (v : V) := {a : E // G.tail a = some v}

/-- Present an arbitrary labelled arrow graph in the source-plus-exits form
used by the forest counting formula. -/
noncomputable def sourceExitLabelIso :
    LabelIso (recordGraph (fun b : G.SourceArrow => G.head b.val)
      (fun v (a : G.ExitArrow v) => G.head a.val)) G where
  equiv := Equiv.ofBijective (Sum.elim (fun b : G.SourceArrow => b.val)
      (fun a : Σ v, G.ExitArrow v => a.2.val)) (by
    constructor
    · rintro (a | ⟨x,a⟩) (b | ⟨y,b⟩) he
      · exact congrArg Sum.inl (Subtype.ext he)
      · have h := a.property
        rw [show a.val = b.val from he, b.property] at h
        contradiction
      · have h := b.property
        rw [← show a.val = b.val from he, a.property] at h
        contradiction
      · have he' : a.val = b.val := he
        have hxy : x = y := Option.some.inj (a.property.symm.trans (he' ▸ b.property))
        subst y
        exact congrArg (fun a : G.ExitArrow x => Sum.inr (⟨x, a⟩ : Σ v, G.ExitArrow v))
          (Subtype.ext he')
    · intro a
      cases h : G.tail a with
      | none => exact ⟨Sum.inl ⟨a, h⟩, rfl⟩
      | some v => exact ⟨Sum.inr ⟨v, ⟨a, h⟩⟩, rfl⟩)
  tail_eq := by
    rintro (a | ⟨v, a⟩)
    · exact a.property
    · exact a.property
  head_eq := by
    rintro (a | ⟨v, a⟩) <;> rfl

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The labelled determinant count for an arbitrary balanced arrow graph
with positive interior degree. -/
theorem card_acyclicAssignments_general
    (hn : ∀ v, Nonempty (G.ExitArrow v))
    (hb : ∀ v, (G.outgoing Finset.univ v).card = (G.incoming Finset.univ v).card) :
    (Nat.card {P : G.DirectedAssignment // P.Acyclic G} : ℤ) =
      (exitLaplacian (fun v (a : G.ExitArrow v) => G.head a.val)).det *
        ∏ v, ((Fintype.card (G.ExitArrow v) - 1).factorial : ℤ) := by
  classical
  let Q := recordGraph (fun b : G.SourceArrow => G.head b.val)
      (fun v (a : G.ExitArrow v) => G.head a.val)
  let e : LabelIso Q G := G.sourceExitLabelIso
  have hq v : (Q.outgoing Finset.univ v).card = (Q.incoming Finset.univ v).card := by
    have hot : Fintype.card {a : NetworkArrow G.SourceArrow (G.ExitArrow) // Q.tail a = v} =
        Fintype.card {a : E // G.tail a = v} :=
      Fintype.card_congr (e.equiv.subtypeEquiv fun a => by rw [e.tail_eq])
    have hin : Fintype.card {a : NetworkArrow G.SourceArrow (G.ExitArrow) // Q.head a = v} =
        Fintype.card {a : E // G.head a = v} :=
      Fintype.card_congr (e.equiv.subtypeEquiv fun a => by rw [e.head_eq])
    rw [Fintype.card_subtype, Fintype.card_subtype] at hot hin
    exact hot.trans ((hb v).trans hin.symm)
  rw [← Nat.card_congr e.acyclicEquiv]
  exact LorentzMirror.Retention.card_acyclicAssignments _ _ hn hq

end LorentzMirror.Retention.ArrowGraph
