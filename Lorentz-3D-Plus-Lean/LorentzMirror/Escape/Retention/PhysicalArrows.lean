import LorentzMirror.Escape.Retention.ActivityMask
import LorentzMirror.Escape.Retention.Box
import LorentzMirror.Escape.Retention.DirectedAssignment

namespace LorentzMirror.Retention

variable {d : ℕ}

/-- Fixed box data of an activity mask and arrow directions on its active
half-incidences. The signs across uncut bonds must be opposite. The two
halves of a cut can have independent signs. -/
structure BoxOrientation (region : Finset (Site d)) (cuts : Set (PhysicalBond d)) where
  active : State d → Prop
  outward : State d → Prop
  terminal : ∀ a : State d, a.1 ∈ region → physicalBond a ∉ keptBonds region cuts → active a
  active_bond : ∀ a : State d, physicalBond a ∈ keptBonds region cuts →
    (active (reverseState a) ↔ active a)
  flip : ∀ a : State d, physicalBond a ∈ keptBonds region cuts → active a →
    (outward (reverseState a) ↔ ¬ outward a)

namespace BoxOrientation

variable {region : Finset (Site d)} {cuts : Set (PhysicalBond d)} (B : BoxOrientation region cuts)

abbrev Out := {a : State d // a.1 ∈ region ∧ B.active a ∧ B.outward a}
abbrev In := {a : State d // a.1 ∈ region ∧ B.active a ∧ ¬ B.outward a}
abbrev Entry := {a : B.In // physicalBond a.val ∉ keptBonds region cuts}

/-- Each outward active incidence labels its own arrow. Each inward terminal
labels a separate boundary-source arrow, even at an internal cut. -/
abbrev Label := B.Out ⊕ B.Entry

private def sitePort (a : {a : State d // a.1 ∈ region}) :
    (↑region : Set (Site d)) × Port d := (⟨a.val.1,a.property⟩,a.val.2)

private theorem sitePort_injective : Function.Injective (sitePort (region := region)) := by
  intro a b h
  exact Subtype.ext (Prod.ext (congrArg (fun x => x.1.val) h) (congrArg (fun x : (↑region : Set (Site d)) × Port d => x.2) h))

noncomputable instance : Fintype B.Out := by
  classical
  exact Fintype.ofInjective (fun a : B.Out => sitePort ⟨a.val,a.property.1⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun x : {a : State d // a.1 ∈ region} => x.val) (sitePort_injective h)))

noncomputable instance : Fintype B.In := by
  classical
  exact Fintype.ofInjective (fun a : B.In => sitePort ⟨a.val,a.property.1⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun x : {a : State d // a.1 ∈ region} => x.val) (sitePort_injective h)))

open scoped Classical

noncomputable def graph : ArrowGraph (Site d) B.Label where
  head
    | .inl a => if physicalBond a.val ∈ keptBonds region cuts then some (reverseState a.val).1 else none
    | .inr a => some a.val.val.1
  tail
    | .inl a => some a.val.1
    | .inr _ => none

/-- Underlying physical direction of travel. Distinct terminal labels can
carry the same state when both halves of a cut face the same direction. -/
def travel : B.Label → State d
  | .inl a => a.val
  | .inr a => reverseState a.val.val

private def inwardAtEnd (a : B.Out) (h : physicalBond a.val ∈ keptBonds region cuts) : B.In :=
  ⟨reverseState a.val, (physicalBond_mem_keptBonds.mp h).2.2,
    (B.active_bond _ h).mpr a.property.2.1,
    fun ho => (B.flip _ h a.property.2.1).mp ho a.property.2.2⟩

private noncomputable def outwardAtStart (a : B.In)
    (h : physicalBond a.val ∈ keptBonds region cuts) : B.Out :=
  ⟨reverseState a.val, (physicalBond_mem_keptBonds.mp h).2.2,
    (B.active_bond _ h).mpr a.property.2.1,
    (B.flip _ h a.property.2.1).mpr a.property.2.2⟩

noncomputable def departurePort : B.graph.Departure ≃ B.Out where
  toFun
    | ⟨.inl a, _⟩ => a
    | ⟨.inr _, h⟩ => False.elim (h rfl)
  invFun a := ⟨.inl a, by simp [graph]⟩
  left_inv a := by
    rcases a with ⟨a,h⟩
    cases a with
    | inl _ => rfl
    | inr _ => exact (h rfl).elim
  right_inv _ := rfl

noncomputable def toInward : B.graph.Arrival → B.In
  | ⟨.inl a, h⟩ => B.inwardAtEnd a (by
    by_contra hn
    exact h (by simp only [graph, if_neg hn]))
  | ⟨.inr a, _⟩ => a.val

noncomputable def fromInward (a : B.In) : B.graph.Arrival :=
  if h : physicalBond a.val ∈ keptBonds region cuts then
    ⟨.inl (B.outwardAtStart a h), by
      have hh : physicalBond (reverseState a.val) ∈ keptBonds region cuts := by simpa using h
      change (if physicalBond (reverseState a.val) ∈ keptBonds region cuts then
        some (reverseState (reverseState a.val)).1 else none) ≠ none
      rw [if_pos hh]
      exact Option.some_ne_none _⟩
  else ⟨.inr ⟨a,h⟩, by simp [graph]⟩

/-- Arrow arrivals are in exact bijection with inward active physical ports. -/
noncomputable def arrivalPort : B.graph.Arrival ≃ B.In where
  toFun := B.toInward
  invFun := B.fromInward
  left_inv a := by
    rcases a with ⟨a,h⟩
    cases a with
    | inl o =>
      have hk : physicalBond o.val ∈ keptBonds region cuts := by
        by_contra hn
        exact h (by simp only [graph, if_neg hn])
      have hr : physicalBond (reverseState o.val) ∈ keptBonds region cuts := by simpa using hk
      apply Subtype.ext
      change Subtype.val (B.fromInward (B.inwardAtEnd o hk)) = Sum.inl o
      unfold fromInward
      have hr' : physicalBond (B.inwardAtEnd o hk).val ∈ keptBonds region cuts := hr
      rw [dite_eq_left hr']
      exact congrArg Sum.inl (Subtype.ext (reverseState_reverseState _))
    | inr i =>
      apply Subtype.ext
      simp [fromInward, toInward, i.property]
  right_inv a := by
    by_cases h : physicalBond a.val ∈ keptBonds region cuts
    · simp only [fromInward, dif_pos h, toInward]
      exact Subtype.ext (reverseState_reverseState _)
    · simp [fromInward, h, toInward]

@[simp] theorem head_arrivalPort (a : B.graph.Arrival) :
    B.graph.head a.val = some (B.arrivalPort a).val.1 := by
  rcases a with ⟨a,h⟩
  cases a with
  | inl o =>
    have hk : physicalBond o.val ∈ keptBonds region cuts := by
      by_contra hn
      exact h (by simp only [graph, if_neg hn])
    change (if physicalBond o.val ∈ keptBonds region cuts then some _ else none) = some _
    rw [if_pos hk]
    rfl
  | inr _ => rfl

@[simp] theorem tail_departurePort (a : B.graph.Departure) :
    B.graph.tail a.val = some (B.departurePort a).val.1 := by
  rcases a with ⟨a,h⟩
  cases a with
  | inl _ => rfl
  | inr _ => exact (h rfl).elim

theorem arrival_reverse_travel (a : B.graph.Arrival) :
    (B.arrivalPort a).val = reverseState (B.travel a.val) := by
  rcases a with ⟨a,h⟩
  cases a with
  | inl _ => rfl
  | inr _ => exact (reverseState_reverseState _).symm

theorem departure_travel (a : B.graph.Departure) :
    (B.departurePort a).val = B.travel a.val := by
  rcases a with ⟨a,h⟩
  cases a with
  | inl _ => rfl
  | inr _ => exact (h rfl).elim

end BoxOrientation

end LorentzMirror.Retention
