module

public import Lorentz.Transport.ContactLaneMeasure

@[expose] public section

namespace Lorentz.Transport.ContactSourceLane

open Exposure Geometry MeasureTheory ScaleParameterBudget Function
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
variable {input : EnergyInput q hq n j} {code : Dart ↪ ℕ} {v : ℕ} {hanchor : input.anchor = 0}

local notation "I" => Center q hq n j
local notation "Lane" => ContactSourceLane input code v hanchor

/-- Fixed discrete projection used in a marked output's measure sum.
Neither a retained return choice nor a continuous clock is stored in
this key. -/
structure TransportKey (input : EnergyInput q hq n j) where
  output : InsertionLawAtom input.tile input.sites
  oldField : Config
  site : Vertex
  pairing : Pairing
  tag : Dart
  unit : Fin 256
  edit : InsertionAtomAction I
  restoredNomination : Option Vertex

noncomputable def transportKey (lane : Lane) (hv : 530 ≤ v)
    (hin : square input.anchor (energyRadius n j) ⊆ input.sites) : TransportKey input where
  output := lane.outputAtom hv hin
  oldField := (lane.inverseRecord hv hin).old
  site := (lane.inverseRecord hv hin).site
  pairing := (lane.inverseRecord hv hin).pairing
  tag := lane.1.tag
  unit := lane.2.1
  edit := lane.2.2.2.1
  restoredNomination := lane.2.2.2.1.oldNomination lane.1.source

/-- Within one marked inverse key, all lanes read one and the same
old discrete insertion atom. -/
theorem sourceAtom_eq_of_transportKey {x y : Lane} (hv : 530 ≤ v)
    (hin : square input.anchor (energyRadius n j) ⊆ input.sites)
    (he : x.transportKey hv hin = y.transportKey hv hin) : x.1.source = y.1.source :=
  sourceAtom_eq_of_inverse hv hin (congrArg TransportKey.output he) (congrArg TransportKey.oldField he)
    (congrArg TransportKey.site he) (congrArg TransportKey.pairing he)
    (congrArg TransportKey.edit he) (congrArg TransportKey.restoredNomination he)

/-- Two distinct actual source lanes with the same inverse key have
disjoint clock events. The same old field, tag, action and rounded
unit cannot generate an extra copy of the weighted input. -/
theorem sourceEvents_disjoint_of_transportKey {x y : Lane} (hv : 530 ≤ v)
    (hin : square input.anchor (energyRadius n j) ⊆ input.sites)
    (s : ℝ) (count : ℕ) (small : Bool)
    (he : x.transportKey hv hin = y.transportKey hv hin) (hne : x ≠ y) :
    Disjoint (x.sourceEvent hv s count small) (y.sourceEvent hv s count small) := by
  apply Set.disjoint_left.mpr
  intro t hx hy
  exact hne (sourceLane_eq_of_inverse hv hin s count small t hx hy
    (congrArg TransportKey.output he) (congrArg TransportKey.oldField he)
    (congrArg TransportKey.site he) (congrArg TransportKey.pairing he)
    (congrArg TransportKey.edit he) (congrArg TransportKey.restoredNomination he)
    (congrArg TransportKey.tag he) (congrArg TransportKey.unit he))

/-- The finite union of the actual measurable source events for a
single marked inverse record. The caller may restrict the lane list
to rays carrying a given marked charge. -/
def unionSourceEvent (F : Finset Lane) (hv : 530 ≤ v) (s : ℝ) (count : ℕ) (small : Bool) :
    Set (I ⊕ I → ℝ) :=
  ⋃ x : F, x.val.sourceEvent hv s count small

theorem measurableSet_unionSourceEvent (F : Finset Lane) (hv : 530 ≤ v) (s : ℝ)
    (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j) (count : ℕ) (small : Bool) :
    MeasurableSet (unionSourceEvent F hv s count small) :=
  MeasurableSet.iUnion (fun x ↦ x.val.measurableSet_sourceEvent hv s hs hM count small)

theorem unionSourceEvent_subset_clockFiber (F : Finset Lane) (hv : 530 ≤ v)
    (hin : square input.anchor (energyRadius n j) ⊆ input.sites)
    (s : ℝ) (count : ℕ) (small : Bool) (x : Lane)
    (hF : ∀ y ∈ F, y.transportKey hv hin = x.transportKey hv hin) :
    unionSourceEvent F hv s count small ⊆ x.1.source.clockFiber (startTime q hq n j) := by
  intro t ht
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp ht
  have hA := sourceAtom_eq_of_transportKey hv hin (hF y.val y.property)
  exact hA ▸ (y.val.sourceEvent_base hv s count small t hy).1

/-- The exact summed clock pushforward counts each inverse key once.
The other return and circuit selectors have been incorporated by
disjoint measurable restrictions of the same weighted source atom. -/
theorem transportedClockLaw_sum_fiber (F : Finset Lane) (hv : 530 ≤ v)
    (hin : square input.anchor (energyRadius n j) ⊆ input.sites)
    (s : ℝ) (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j)
    (count : ℕ) (small : Bool) (x : Lane)
    (hF : ∀ y ∈ F, y.transportKey hv hin = x.transportKey hv hin) :
    let a := x.1.source
    let μ := insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination • clockLaw I
    (∑ y : F, y.val.transportedClockLaw hv s count small) =
      (μ.restrict (unionSourceEvent F hv s count small)).map x.2.2.2.1.clocks := by
  classical
  intro a μ
  let E (y : F) := y.val.sourceEvent hv s count small
  let lift := x.2.2.2.1.clocks
  have hD : Pairwise (Disjoint on E) := by
    intro i j hne
    exact sourceEvents_disjoint_of_transportKey hv hin s count small
      ((hF i.val i.property).trans (hF j.val j.property).symm)
      (fun e ↦ hne (Subtype.ext e))
  have hE (y : F) : MeasurableSet (E y) := y.val.measurableSet_sourceEvent hv s hs hM count small
  have hLaw (y : F) : y.val.transportedClockLaw hv s count small = (μ.restrict (E y)).map lift := by
    have he := hF y.val y.property
    have hA := sourceAtom_eq_of_transportKey hv hin he
    have hEdit := congrArg TransportKey.edit he
    change y.val.2.2.2.1 = x.2.2.2.1 at hEdit
    change Measure.map y.val.2.2.2.1.clocks
      ((insertionAtomWeight input.exterior input.tile q input.mass
        y.val.1.source.retained y.val.1.source.field y.val.1.source.nomination • clockLaw I).restrict (E y)) = _
    have hW := congrArg (fun b : InsertionLawAtom input.tile input.sites ↦
      insertionAtomWeight input.exterior input.tile q input.mass b.retained b.field b.nomination) hA
    rw [hW,hEdit]
  have hR : μ.restrict (unionSourceEvent F hv s count small) = Measure.sum fun y : F ↦ μ.restrict (E y) :=
    Measure.restrict_iUnion hD hE
  simp_rw [hLaw]
  rw [hR,Measure.map_sum x.2.2.2.1.measurable_clocks.aemeasurable,Measure.sum_fintype]

end Lorentz.Transport.ContactSourceLane
