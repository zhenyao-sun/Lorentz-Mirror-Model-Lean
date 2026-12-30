module

public import Lorentz.Transport.ContactLaneFibers

@[expose] public section

namespace Lorentz.Transport.ContactSourceLane

open Exposure Geometry MeasureTheory ScaleParameterBudget Network.PhysicalEnergy Surgery UniqueRay
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
variable {input : EnergyInput q hq n j} {code : Dart ↪ ℕ} {v : ℕ} {hanchor : input.anchor = 0}

local notation "I" => Center q hq n j
local notation "Lane" => ContactSourceLane input code v hanchor
local notation "Atom" => InsertionLawAtom input.tile input.sites
local notation "cut" => square input.anchor (energyRadius n j)

/-- Discrete physical head marks can be registered before observing
an output clock. Active scores away from the switch use these marks. -/
def HasHeadMark (x : Lane) (hv : 530 ≤ v) (y : Vertex) : Prop :=
  y ≠ (x.contact hv).physicalSite ∧
    ∃ e ∈ circuitTrace (fill input.sites input.exterior x.1.source.field) x.1.tag, e.head = y

/-- The static head catalogue covers every actually scored physical
head of a source lane, including after its one-site switch. -/
theorem hasHeadMark_of_activeHead (x : Lane) (hv : 530 ≤ v) (s : ℝ) (count : ℕ) (small : Bool)
    (t : I ⊕ I → ℝ) (ht : t ∈ x.sourceEvent hv s count small)
    (y : Active cut (chosenInsertionAtomSample input s x.1.source t).active)
    (hy : y ∈ contactArcHeads cut (chosenInsertionAtomSample input s x.1.source t).active
      (circuitTrace (fill input.sites input.exterior x.1.source.field) x.1.tag)) :
    x.HasHeadMark hv y.val := by
  let U := x.contact hv
  have hRet := (x.sourceEvent_base hv s count small t ht).2
  refine ⟨?_,(contactArcHeads_mem_iff _ _).mp hy⟩
  intro h
  have hInactive := (U.physicalRetainedMask input.tile (startTime q hq n j) t hRet).1
  exact hInactive (h ▸ (Finset.mem_inter.mp y.property).2)

set_option maxHeartbeats 450000 in
/-- The finite four-normal passage pool covers every static head mark
of a lane whose clock source is nonempty. -/
theorem inverseRecord_mem_headPool_of_mark (x : Lane) (hv : 530 ≤ v)
    (hin : cut ⊆ input.sites) (s : ℝ) (count : ℕ) (small : Bool)
    (t : I ⊕ I → ℝ) (ht : t ∈ x.sourceEvent hv s count small)
    (y : Vertex) (hy : x.HasHeadMark hv y) :
    (x.inverseRecord hv hin,x.1.tag) ∈ restoredHeadPool code cut (energyRadius n j) v y
      (admissibleRestoredContact (x.outputAtom hv hin)) := by
  let U := x.contact hv
  let ω := fill input.sites input.exterior x.1.source.field
  have hInv := U.physicalHeadInverse_of_head_ne x.1.circuitInBin hv x.2.2.2.2 y hy.1 hy.2
  dsimp only at hInv
  have hOut : fill input.sites input.exterior (x.outputAtom hv hin).field =
      switch ω U.physicalSite (x.outputPairing hv) :=
    x.2.2.2.1.output_field x.1.source (x.site hv hin) (x.outputPairing hv) input.exterior
  obtain ⟨hD,hRep,hIn,_⟩ := Finset.mem_filter.mp x.1.property
  obtain ⟨hB,_⟩ := U.physicalCircuit_eq_circuitTrace
  apply (mem_restoredTagPool code cut _ _ _ _).mpr
  refine ⟨?_,x.inverseRecord_admissible_of_source hv hin s count small t ht,hD,hRep,hIn,_,hB,?_⟩
  · change ω ∈ orientedPassageCandidates (energyRadius n j) v
      (fill input.sites input.exterior (x.outputAtom hv hin).field) y
    rwa [hOut]
  · exact U.physicalSections.2.2.2.1.trans U.physicalSections.2.2.2.2

/-- Both depth stubs on a lane have explicit physical marks, independent
of its clock coordinates. -/
noncomputable def depthMark (x : Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites) (reverse : Bool) :
    CutStub (orientedDepthSlab (energyRadius n j) v (x.1.chart hanchor).turn x.2.1
      ((x.1.chart hanchor).row x.2.1)) :=
  if reverse then reverseStub (x.contact hv).physicalScoringStub
    (fill input.sites input.exterior (x.outputAtom hv hin).field)
  else (x.contact hv).physicalScoringStub

set_option maxHeartbeats 450000 in
theorem inverseRecord_mem_stubPool (x : Lane) (hv : 530 ≤ v)
    (hin : cut ⊆ input.sites) (s : ℝ) (count : ℕ) (small : Bool)
    (t : I ⊕ I → ℝ) (ht : t ∈ x.sourceEvent hv s count small) (reverse : Bool) :
    (x.inverseRecord hv hin,x.1.tag) ∈ restoredOrientedStubPool code cut (energyRadius n j) v
      (x.1.chart hanchor).turn x.2.1 ((x.1.chart hanchor).row x.2.1) (x.depthMark hv hin reverse)
      (admissibleRestoredContact (x.outputAtom hv hin)) := by
  obtain ⟨hT,hRet⟩ := x.sourceEvent_base hv s count small t ht
  exact (x.contact hv).outputRestoredContact_mem_stubPool code cut
    (chosenInsertionAtomSample input s x.1.source t).active x.2.2.2.1 (x.site hv hin) rfl
    x.2.2.2.2 reverse t hT hRet x.1.property

end Lorentz.Transport.ContactSourceLane
