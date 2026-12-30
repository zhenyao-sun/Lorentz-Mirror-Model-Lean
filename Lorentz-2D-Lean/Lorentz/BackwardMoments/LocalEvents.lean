module

public import Lorentz.BackwardMoments.Representatives
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.BackwardMoments

open Classical MeasureTheory Lorentz.LocalCounts Lorentz.Surgery

theorem last_trace_eq {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    (a.trace ω).getLast? = some ((successor ω)^[a.exitIndex ω] a.dart) := by
  rw [List.getLast?_eq_getElem?, CutStub.trace_length, Nat.add_sub_cancel,
    List.getElem?_eq_getElem (by simp), a.trace_getElem]

theorem terminals_congr {inside : Finset Vertex} {ω ω' : Config}
    (h : ∀ x ∈ inside, ω x = ω' x) :
    ArmCollisionSums.terminals inside ω = ArmCollisionSums.terminals inside ω' := by
  have hend (a : CutStub inside) : otherEnd a ω = otherEnd a ω' := by
    have hh := congrArg List.getLast? (a.trace_eq_of_agree h)
    rw [last_trace_eq, last_trace_eq] at hh
    exact stub_eq_of_dart_eq (congrArg Dart.reverse (Option.some.inj hh))
  simp only [ArmCollisionSums.terminals, hend]

def eventSites (u v : ℕ) : Finset Vertex := (smallCut u ∪ middleCut u) ∪ outerCut v

theorem belongs_congr {u v cap : ℕ} {ω ω' : Config} (i : Fin cap) (a : CutStub (outerCut v))
    (h : ∀ x ∈ eventSites u v, ω x = ω' x) (picker : RankPicker := infixPicker) : belongs u v cap ω i a picker ↔ belongs u v cap ω' i a picker := by
  have hs x (hx : x ∈ smallCut u) := h x
    (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hm x (hx : x ∈ middleCut u) := h x
    (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have ho x (hx : x ∈ outerCut v) := h x (Finset.mem_union_right _ hx)
  rw [belongs, belongs, terminals_congr ho, picker.congr i hs hm, rankTag_congr i hs,
    a.trace_eq_of_agree ho]

theorem rankSurvives_congr {u v cap : ℕ} {ω ω' : Config} (i : Fin cap)
    (h : ∀ x ∈ eventSites u v, ω x = ω' x) (picker : RankPicker := infixPicker) :
    rankSurvives u v cap ω i picker ↔ rankSurvives u v cap ω' i picker := by
  simp only [rankSurvives, belongs_congr i _ h picker]

theorem measurable_event_of_agree (W : Finset Vertex) (E : Set Config)
    (h : ∀ {ω ω' : Config}, (∀ x ∈ W, ω x = ω' x) → (ω ∈ E ↔ ω' ∈ E)) :
    MeasurableSet E := by
  let ext (p : W → Pairing) : Config := fun x => if hx : x ∈ W then p ⟨x, hx⟩ else .straight
  let T : Set (W → Pairing) := ext ⁻¹' E
  have hT : MeasurableSet T := T.to_countable.measurableSet
  have he : E = W.restrict ⁻¹' T := by
    ext ω
    exact h (ω' := ext (W.restrict ω)) (fun x hx => by simp [ext, hx])
  rw [he]
  exact hT.preimage (Finset.measurable_restrict W)

theorem measurableSet_selected (u cap : ℕ) (i : Fin cap) (picker : RankPicker := infixPicker) :
    MeasurableSet {ω | picker.selects u cap ω i} := by
  apply measurable_event_of_agree (smallCut u ∪ middleCut u)
  intro ω ω' h
  exact picker.congr i (fun x hx => h x (Finset.mem_union_left _ hx))
    (fun x hx => h x (Finset.mem_union_right _ hx))

theorem measurableSet_rankSurvives (u v cap : ℕ) (i : Fin cap) (picker : RankPicker := infixPicker) :
    MeasurableSet {ω | rankSurvives u v cap ω i picker} :=
  measurable_event_of_agree (eventSites u v) _ (fun h => rankSurvives_congr i h picker)

theorem measurableSet_rankLoss (u v cap : ℕ) (i : Fin cap) (picker : RankPicker := infixPicker) :
    MeasurableSet (rankLoss u v cap i picker) :=
  (measurableSet_selected u cap i picker).diff (measurableSet_rankSurvives u v cap i picker)

theorem measurableSet_rankCollision (u v cap : ℕ) (i j : Fin cap) (picker : RankPicker := infixPicker) :
    MeasurableSet (rankCollision u v cap i j picker) := by
  apply measurable_event_of_agree (eventSites u v)
  intro ω ω' h
  change (∃ a, belongs u v cap ω i a picker ∧ belongs u v cap ω j a picker) ↔
    ∃ a, belongs u v cap ω' i a picker ∧ belongs u v cap ω' j a picker
  simp only [belongs_congr i _ h picker, belongs_congr j _ h picker]

end Lorentz.BackwardMoments
