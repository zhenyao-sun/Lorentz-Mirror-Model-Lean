module

public import Lorentz.Transport.ContactClockEdits
public import Lorentz.Transport.ContactInversePool

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Surgery MeasureTheory ScaleParameterBudget Network.PhysicalEnergy Function
open scoped Classical

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

local notation "I" => Center q hq n j

/-- The actual source clock event for one physical retained return and
one fixed output action. A small circuit uses its active nominee; a
large circuit reads the rejected-contact set at that physical site. -/
noncomputable def retainedOutputSource (input : EnergyInput q hq n j) (code : Dart ↪ ℕ)
    (s : ℝ) (count : ℕ) (a : InsertionLawAtom input.tile input.sites) (small : Bool)
    {tag : Dart} {x : Vertex} {v : ℕ}
    {C : RetainedContactChart (fill input.sites input.exterior a.field) tag x (energyRadius n j) v}
    {k : Fin 256} {ret : (C.returns k).returns} (U : C.SlabContact k ret) (edit : InsertionAtomAction I) :
    Set (I ⊕ I → ℝ) :=
  let inside := square input.anchor (energyRadius n j)
  let cap := depthScoreCap (moderate q hq n j)
  let ω := fill input.sites input.exterior a.field
  let circuit := circuitTrace ω tag
  {t | t ∈ a.clockFiber (startTime q hq n j) ∧
    tag ∈ transportCircuits code inside (chosenInsertionAtomSample input s a t).active ω cap ∧
    ¬ circuitHasBadContactBox input code s v count (a.chart t) circuit ∧
    ret ∈ C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (input.tile i))
      (startTime q hq n j) t ((chosenInsertionAtomSample input s a t).active.image (rotateVertex^[C.turn.val])) ∧
    let D := chosenContactClockTest input s (a.chart t)
    if small then
      ∃ i, circuitActiveNominee D.nomination (circuit.map Dart.head).toFinset (D.observe t).active = some i ∧
        D.nomination i = some x ∧ edit = .shift i
    else x = 0 ∧ edit = largeContactAtomAction (rejectedContactNominees D
      (fun i ↦ t (.inl i)) (fun i ↦ t (.inr i)) U.physicalSite)}

set_option maxHeartbeats 520000 in
/-- All parts of the selected source event are measurable on the
actual exposure atom. In particular, no selection function examines
an unrecorded coordinate of the completed physical field. -/
theorem measurableSet_retainedOutputSource (input : EnergyInput q hq n j) (code : Dart ↪ ℕ)
    (s : ℝ) (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j)
    (count : ℕ) (a : InsertionLawAtom input.tile input.sites) (small : Bool)
    {tag : Dart} {x : Vertex} {v : ℕ}
    {C : RetainedContactChart (fill input.sites input.exterior a.field) tag x (energyRadius n j) v}
    {k : Fin 256} {ret : (C.returns k).returns} (U : C.SlabContact k ret) (edit : InsertionAtomAction I) :
    MeasurableSet (retainedOutputSource input code s count a small U edit) := by
  classical
  let inside := square input.anchor (energyRadius n j)
  let cap := depthScoreCap (moderate q hq n j)
  let sample := chosenInsertionAtomSample input s a
  let ω := fill input.sites input.exterior a.field
  let circuit := circuitTrace ω tag
  let D := chosenContactClockTest input s (a.chart (fun _ ↦ 0))
  let base := {t | t ∈ a.clockFiber (startTime q hq n j) ∧
    ret ∈ C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (input.tile i))
      (startTime q hq n j) t ((sample t).active.image (rotateVertex^[C.turn.val]))}
  let contains (sample : SquareSample inside) := tag ∈ transportCircuits code inside sample.active ω cap
  let good := {t | ¬ circuitHasBadContactBox input code s v count (a.chart t) circuit}
  let editSmall := {t | ∃ i, circuitActiveNominee D.nomination (circuit.map Dart.head).toFinset (D.observe t).active = some i ∧
    D.nomination i = some x ∧ edit = .shift i}
  let editLarge := {t : I ⊕ I → ℝ | x = 0 ∧ edit = largeContactAtomAction (rejectedContactNominees D
    (fun i ↦ t (.inl i)) (fun i ↦ t (.inr i)) U.physicalSite)}
  have hEq : retainedOutputSource input code s count a small U edit =
      base ∩ sample ⁻¹' {z | contains z} ∩ good ∩ (if small then editSmall else editLarge) := by
    ext t
    unfold retainedOutputSource base contains good editSmall editLarge
    change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ (((_ ∧ _) ∧ _) ∧ _) ∧ _
    cases small
    · constructor
      · rintro ⟨hFiber,hTag,hGood,hRet,hEdit⟩
        exact ⟨⟨⟨⟨hFiber,hRet⟩,hTag⟩,hGood⟩,hEdit⟩
      · rintro ⟨⟨⟨⟨hFiber,hRet⟩,hTag⟩,hGood⟩,hEdit⟩
        exact ⟨hFiber,hTag,hGood,hRet,hEdit⟩
    · constructor
      · rintro ⟨hFiber,hTag,hGood,hRet,hEdit⟩
        exact ⟨⟨⟨⟨hFiber,hRet⟩,hTag⟩,hGood⟩,hEdit⟩
      · rintro ⟨⟨⟨⟨hFiber,hRet⟩,hTag⟩,hGood⟩,hEdit⟩
        exact ⟨hFiber,hTag,hGood,hRet,hEdit⟩
  have hBase : MeasurableSet base := measurableSet_retainedReturn_atom input hs hM a C k ret
  have hContains : MeasurableSet (sample ⁻¹' {z | contains z}) :=
    (measurable_chosenInsertionAtomSample input hs hM a) trivial
  have hGood : MeasurableSet good := (measurableSet_circuitHasBadContactBox_atom input code s v count a circuit).compl
  have hDStart : D.start ≤ D.time := hs
  have hMono : Monotone D.threshold := proximity_mono q hq n hM
  have hDPos : 0 ≤ D.threshold D.time := proximity_nonneg q hq n hM s
  have hAlpha : 0 ≤ D.alpha := alpha_nonneg q hq n j
  have hEdit : MeasurableSet (if small then editSmall else editLarge) := by
    cases small
    · change MeasurableSet editLarge
      letI : MeasurableSpace (InsertionAtomAction I) := ⊤
      have hm := measurable_largeContactAtomAction D hDStart hMono hDPos hAlpha U.physicalSite
      have hEq' : editLarge = {t | x = (0 : Vertex)} ∩
          (fun t ↦ largeContactAtomAction (rejectedContactNominees D
            (fun i ↦ t (.inl i)) (fun i ↦ t (.inr i)) U.physicalSite)) ⁻¹' {edit} := by
        ext t
        simp [editLarge,eq_comm]
      rw [hEq']
      have hx : MeasurableSet {t : I ⊕ I → ℝ | x = (0 : Vertex)} := by
        by_cases hx : x = 0 <;> simp [hx]
      exact hx.inter (hm trivial)
    · change MeasurableSet editSmall
      letI : MeasurableSpace (Option I) := ⊤
      have hm := measurable_circuitActiveNominee D hDStart hMono hDPos hAlpha (circuit.map Dart.head).toFinset
      have hEq' : editSmall = ⋃ i : I,
          (fun t ↦ circuitActiveNominee D.nomination (circuit.map Dart.head).toFinset (D.observe t).active) ⁻¹' {some i} ∩
            {t | D.nomination i = some x ∧ edit = .shift i} := by
        ext t
        simp [editSmall]
      rw [hEq']
      apply MeasurableSet.iUnion
      intro i
      have hi : MeasurableSet {t : I ⊕ I → ℝ | D.nomination i = some x ∧ edit = .shift i} := by
        by_cases hi : D.nomination i = some x ∧ edit = .shift i <;> simp [hi]
      exact (hm trivial).inter hi
  rw [hEq]
  exact ((hBase.inter hContains).inter hGood).inter hEdit

end Lorentz.Transport
