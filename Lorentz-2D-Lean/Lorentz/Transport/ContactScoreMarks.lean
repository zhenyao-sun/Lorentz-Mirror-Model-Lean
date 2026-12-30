module

public import Lorentz.Transport.ContactLaneMarks

@[expose] public section

namespace Lorentz.Transport.ContactSourceLane

open Exposure Geometry MeasureTheory ScaleParameterBudget Network.PhysicalEnergy Surgery
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
variable {input : EnergyInput q hq n j} {code : Dart ↪ ℕ} {v : ℕ} {hanchor : input.anchor = 0}

local notation "I" => Center q hq n j
local notation "Lane" => ContactSourceLane input code v hanchor
local notation "cut" => square input.anchor (energyRadius n j)
local notation "Atom" => InsertionLawAtom input.tile input.sites
local notation "geo" => energyGeometry q hq n input.anchor j
local notation "cap" => depthScoreCap (moderate q hq n j)

/-- The two types of pointwise charge read at a fixed physical active
head, after the actual clock and field edits. -/
noncomputable def completedHeadCharge (b : Atom) (s : ℝ) (B : Bool → ℕ) (hweak : 0 < (geo).weak)
    (y : Vertex) (t : I ⊕ I → ℝ) : ℝ :=
  let a := chosenInsertionAtomSample input s b t
  let ω := fill input.sites input.exterior b.field
  if hy : y ∈ cut ∩ a.active then
    H geo ω ⟨y,hy⟩ + ∑ axis : Bool, completedResponseHeadScore cut a.active geo axis hweak cap (B axis) ω y
  else 0

theorem completedHeadCharge_nonneg (b : Atom) (s : ℝ) (B : Bool → ℕ) (hweak : 0 < (geo).weak)
    (y : Vertex) (t : I ⊕ I → ℝ) : 0 ≤ completedHeadCharge b s B hweak y t := by
  unfold completedHeadCharge
  dsimp only
  split
  · apply add_nonneg
    · unfold H activeStar stepSq
      positivity
    · exact Finset.sum_nonneg fun _ _ ↦ completedResponseHeadScore_nonneg _ _ _ _ _ _ _ _ _
  · exact le_rfl

/-- A physical marked head's completed score is measurable along the
finite physical energy statistic of the same output atom. -/
theorem measurable_completedHeadCharge (b : Atom) (s : ℝ) (hs : startTime q hq n j ≤ s)
    (hM : 0 < moderate q hq n j) (B : Bool → ℕ) (hweak : 0 < (geo).weak) (y : Vertex) :
    Measurable (completedHeadCharge b s B hweak y) := by
  let ω := fill input.sites input.exterior b.field
  let F (a : SquareSample cut) := if hy : y ∈ cut ∩ a.active then
    H geo ω ⟨y,hy⟩ + ∑ axis : Bool, completedResponseHeadScore cut a.active geo axis hweak cap (B axis) ω y
    else 0
  change Measurable (F ∘ chosenInsertionAtomSample input s b)
  exact (measurable_of_finite F).comp (measurable_chosenInsertionAtomSample input hs hM b)

/-- The actual star part at one physical head is the corresponding
singleton regional cost in the completed-output law. -/
theorem completedHeadCharge_le_scores (b : Atom) (s : ℝ) (B : Bool → ℕ) (hweak : 0 < (geo).weak)
    (y : Vertex) (t : I ⊕ I → ℝ) :
    let a := chosenInsertionAtomSample input s b t
    let ω := fill input.sites input.exterior b.field
    completedHeadCharge b s B hweak y t ≤ physicalRegionalStar geo input.exterior {y} a +
      ∑ axis : Bool, completedResponseHeadScore cut a.active geo axis hweak cap (B axis) ω y := by
  intro a ω
  unfold completedHeadCharge
  dsimp only
  split
  · rename_i hy
    refine add_le_add ?_ le_rfl
    let w : Active cut a.active := ⟨y,hy⟩
    have he (x : Vertex) (hx : x ∈ cut) : ω x = a.field input.exterior x :=
      (SquareSample.fromExposure_field_eq_of_mem _ _ _ _ _ _ _ _ _ (b.chart t) hx).symm
    rw [outputEnergy_H_eq_of_visible (fun x hx ↦ he x (Finset.mem_sdiff.mp hx).1) geo w]
    unfold physicalRegionalStar
    exact Finset.single_le_sum (fun _ _ ↦ by unfold H activeStar stepSq; positivity)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ w,Finset.mem_singleton_self y⟩)
  · exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ by unfold H activeStar stepSq; positivity)
      (Finset.sum_nonneg fun _ _ ↦ completedResponseHeadScore_nonneg _ _ _ _ _ _ _ _ _)

/-- All axes of the depth charge at a fixed physical inward stub. -/
noncomputable def completedMarkedDepthCharge (b : Atom) (s : ℝ) (turn : Fin 4) (unit : Fin 256)
    (row : ℤ) (stub : CutStub (orientedDepthSlab (energyRadius n j) v turn unit row)) (t : I ⊕ I → ℝ) : ℝ :=
  ∑ axis : Bool, completedDepthStubScore cut (chosenInsertionAtomSample input s b t).active geo axis
    stub (orientedSlabDepth v turn unit row) Set.univ cap (fill input.sites input.exterior b.field)

theorem completedMarkedDepthCharge_nonneg (b : Atom) (s : ℝ) (turn : Fin 4) (unit : Fin 256)
    (row : ℤ) (stub : CutStub (orientedDepthSlab (energyRadius n j) v turn unit row)) (t : I ⊕ I → ℝ) :
    0 ≤ completedMarkedDepthCharge b s turn unit row stub t :=
  Finset.sum_nonneg fun _ _ ↦ completedDepthStubScore_nonneg _ _ _ _ _ _ _ _ _

theorem measurable_completedMarkedDepthCharge (b : Atom) (s : ℝ) (hs : startTime q hq n j ≤ s)
    (hM : 0 < moderate q hq n j) (turn : Fin 4) (unit : Fin 256) (row : ℤ)
    (stub : CutStub (orientedDepthSlab (energyRadius n j) v turn unit row)) :
    Measurable (completedMarkedDepthCharge b s turn unit row stub) := by
  let F (a : SquareSample cut) := ∑ axis : Bool, completedDepthStubScore cut a.active geo axis
    stub (orientedSlabDepth v turn unit row) Set.univ cap (fill input.sites input.exterior b.field)
  change Measurable (F ∘ chosenInsertionAtomSample input s b)
  exact (measurable_of_finite F).comp (measurable_chosenInsertionAtomSample input hs hM b)

/-- On the actual pushed clock law the inactive switched vertex remains
outside the completed active mask. -/
theorem switchedSite_inactive_ae (x : Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (s : ℝ) (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j) (count : ℕ) (small : Bool)
    (hCert : ∀ t, (∀ i, 0 ≤ t (.inr i)) → t ∈ x.sourceEvent hv s count small → LaneEditCertificate x hv hin s t) :
    ∀ᵐ u ∂x.transportedClockLaw hv s count small,
      (x.contact hv).physicalSite ∉ (chosenInsertionAtomSample input s (x.outputAtom hv hin) u).active := by
  let a := x.1.source
  let b := x.outputAtom hv hin
  let edit := x.2.2.2.1
  let E := x.sourceEvent hv s count small
  let ν := clockLaw I
  let W := insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination
  let μ : Measure (I ⊕ I → ℝ) := W • ν
  have hE : MeasurableSet E := x.measurableSet_sourceEvent hv s hs hM count small
  let P (u : I ⊕ I → ℝ) := (x.contact hv).physicalSite ∉ (chosenInsertionAtomSample input s b u).active
  have hP : MeasurableSet {u | P u} := (measurable_chosenInsertionAtomSample input hs hM b)
    (show MeasurableSet {a : SquareSample cut | (x.contact hv).physicalSite ∉ a.active} from trivial)
  change ∀ᵐ u ∂(μ.restrict E).map edit.clocks, P u
  apply (ae_map_iff edit.measurable_clocks.aemeasurable hP).mpr
  have hN : ∀ᵐ t : I ⊕ I → ℝ ∂ν, ∀ i, 0 ≤ t (.inr i) :=
    clockLaw_ae_nonnegative.mono (fun _ ht i ↦ ht (.inr i))
  have hN' : ∀ᵐ t : I ⊕ I → ℝ ∂μ.restrict E, ∀ i, 0 ≤ t (.inr i) :=
    ae_restrict_of_ae (Measure.ae_smul_measure hN W)
  filter_upwards [ae_restrict_mem hE,hN'] with t ht hn
  have hRet := (x.sourceEvent_base hv s count small t ht).2
  change (x.contact hv).physicalSite ∉ (chosenInsertionAtomSample input s b (edit.clocks t)).active
  rw [(hCert t hn ht).activity]
  exact ((x.contact hv).physicalRetainedMask input.tile (startTime q hq n j) t hRet).1

set_option maxHeartbeats 650000 in
/-- The completed two-axis charge is the sum of its fixed marked
head charges and the two marked inward depths. -/
theorem completedLaneCharge_eq_marks (x : Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (s : ℝ) (B : Bool → ℕ) (hweak : 0 < (geo).weak) (t : I ⊕ I → ℝ)
    (hSite : (x.contact hv).physicalSite ∉ (chosenInsertionAtomSample input s (x.outputAtom hv hin) t).active) :
    x.completedLaneCharge hv hin s B hweak t =
      (∑ y ∈ (cut).filter (x.HasHeadMark hv), ENNReal.ofReal (completedHeadCharge (x.outputAtom hv hin) s B hweak y t)) +
      ∑ reverse : Bool, ENNReal.ofReal (completedMarkedDepthCharge (v := v) (x.outputAtom hv hin) s
        (x.1.chart hanchor).turn x.2.1 ((x.1.chart hanchor).row x.2.1) (x.depthMark hv hin reverse) t) := by
  classical
  let b := x.outputAtom hv hin
  let a := chosenInsertionAtomSample input s b t
  let old := fill input.sites input.exterior x.1.source.field
  let ω := fill input.sites input.exterior b.field
  let C := x.1.chart hanchor
  let P := contactArcHeads cut a.active (circuitTrace old x.1.tag)
  let headRead (y : Active cut a.active) := H geo ω y + ∑ axis : Bool,
    completedResponseHeadScore cut a.active geo axis hweak cap (B axis) ω y.val
  let headCost (y : Vertex) := completedHeadCharge b s B hweak y t
  let F := (cut).filter (x.HasHeadMark hv)
  let A := F.filter (fun y ↦ y ∈ a.active)
  have hHeads : (∑ y ∈ P, headRead y) = ∑ y ∈ F, headCost y := by
    calc
      _ = ∑ y ∈ A, headCost y := by
        apply Finset.sum_bij (fun w _ ↦ w.val)
        · intro w hw
          obtain ⟨hCut,hActive⟩ := Finset.mem_inter.mp w.property
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hCut,
            fun he ↦ hSite (he ▸ hActive),(contactArcHeads_mem_iff _ _).mp hw⟩,hActive⟩
        · exact fun _ _ _ _ he ↦ Subtype.ext he
        · intro y hy
          obtain ⟨hF,hActive⟩ := Finset.mem_filter.mp hy
          obtain ⟨hCut,hMark⟩ := Finset.mem_filter.mp hF
          let w : Active cut a.active := ⟨y,Finset.mem_inter.mpr ⟨hCut,hActive⟩⟩
          exact ⟨w,(contactArcHeads_mem_iff _ _).mpr hMark.2,rfl⟩
        · intro w _
          unfold headCost completedHeadCharge
          dsimp only
          rw [dite_eq_left w.property]
      _ = _ := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro y hy hNot
        have hn : y ∉ cut ∩ a.active := fun he ↦ hNot (Finset.mem_filter.mpr ⟨hy,(Finset.mem_inter.mp he).2⟩)
        unfold headCost completedHeadCharge
        dsimp only
        rw [dite_eq_right hn]
  let depthCost (reverse : Bool) :=
    completedMarkedDepthCharge (v := v) b s C.turn x.2.1 (C.row x.2.1) (x.depthMark hv hin reverse) t
  have hField : switch (fill input.sites input.exterior x.1.source.field) (x.contact hv).physicalSite
      (RetainedContactChart.SlabContact.physicalPairing (C := C)
        (if x.2.2.2.2 then (x.contact hv).pairing₂ else (x.contact hv).pairing₁)) = ω :=
    (x.2.2.2.1.output_field x.1.source (x.site hv hin) (x.outputPairing hv) input.exterior).symm
  have hEq : (∑ axis : Bool, (x.contact hv).outputScore cut a.active geo axis hweak cap (B axis) Set.univ x.2.2.2.2) =
      (∑ y ∈ P, headRead y) + ∑ reverse : Bool, depthCost reverse := by
    unfold RetainedContactChart.SlabContact.outputScore depthCost completedMarkedDepthCharge depthMark
    simp only [headRead,H,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,hField,Finset.sum_add_distrib]
    abel
  change ENNReal.ofReal (∑ axis : Bool,
    (x.contact hv).outputScore cut a.active geo axis hweak cap (B axis) Set.univ x.2.2.2.2) = _
  rw [hEq,hHeads,ENNReal.ofReal_add (Finset.sum_nonneg fun y _ ↦ completedHeadCharge_nonneg b s B hweak y t)
    (Finset.sum_nonneg fun reverse _ ↦ completedMarkedDepthCharge_nonneg b s _ _ _ _ t),
    ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ completedHeadCharge_nonneg b s B hweak y t),
    ENNReal.ofReal_sum_of_nonneg (fun reverse _ ↦ completedMarkedDepthCharge_nonneg b s _ _ _ _ t)]

end Lorentz.Transport.ContactSourceLane
