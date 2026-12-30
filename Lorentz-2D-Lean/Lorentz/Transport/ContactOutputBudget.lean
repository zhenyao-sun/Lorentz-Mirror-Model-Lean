module

public import Lorentz.Transport.ContactInversePool
public import Lorentz.Transport.ChosenResponseOutput

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry MeasureTheory Network.PhysicalEnergy ScaleParameterBudget
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

local notation "I" => Center q hq n j

/-- All possible rounded rows of a contained physical chart. The
canonical supporting vertex belongs to the centered energy cut. -/
noncomputable def physicalContactRows (r v : ℕ) (unit : Fin 256) : Finset ℤ :=
  (square 0 r).image (fun x ↦ -externalLineIndex (-x.2) (transportRouteUnit v unit))

theorem RetainedContactChart.row_mem_physicalContactRows {ω : Config} {tag : Dart} {mark : Vertex} {r v : ℕ}
    (C : RetainedContactChart ω tag mark r v) (unit : Fin 256) :
    C.row unit ∈ physicalContactRows r v unit :=
  Finset.mem_image.mpr ⟨C.near,C.near_mem,rfl⟩

/-- The joint completed-output budget for a chart's physical depth
stubs, over the four orientations and all 256 rounded units. The
number of rows has no effect on the bound. -/
theorem chosenOutputDepthCatalog_atoms_le (input : EnergyInput q hq n j)
    (hanchor : input.anchor = 0) (hb : selectedMeshIndex q hq n j ≤ n j)
    (hpad : square 0 (1024 * 2^(n j)) ⊆ input.sites)
    (htile : ∀ (i : I) x, x ∈ (input.tile i).sites →
      dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ mesh q hq n j)
    (hM : 1 ≤ moderate q hq n j) (hα : alpha q hq n j ≤ 1/4)
    {s : ℝ} (hs : startTime q hq n j ≤ s) (r v : ℕ) (hv : 530 ≤ v) :
    let inside := square input.anchor (energyRadius n j)
    let geo := energyGeometry q hq n input.anchor j
    let cap := depthScoreCap (moderate q hq n j)
    let depthBudget := 2048 * (300 * transportLineBound * (2 + (4 / Real.log 3 + 5) / 4))
    (∑ axis : Bool, ∑ turn : Fin 4, ∑ unit : Fin 256,
      ∑ a : InsertionLawAtom input.tile input.sites,
        insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
        ∫⁻ t in a.clockFiber (startTime q hq n j), ENNReal.ofReal (∑ row ∈ physicalContactRows r v unit,
          completedDepthScore inside (chosenInsertionAtomSample input s a t).active geo axis (orientedDepthSlab r v turn unit row)
            (orientedSlabDepth v turn unit row) Set.univ cap (fill input.sites input.exterior a.field))
            ∂clockLaw I) ≤ ENNReal.ofReal (depthBudget * input.expectedEnergy s) := by
  intro inside geo cap depthBudget
  let En := input.expectedEnergy s
  let C : ℝ := 300 * transportLineBound * (2 + (4 / Real.log 3 + 5) / 4)
  calc
    _ ≤ ∑ _ : Bool, ∑ _ : Fin 4, ∑ _ : Fin 256, ENNReal.ofReal (C * En) :=
      Finset.sum_le_sum fun axis _ ↦ Finset.sum_le_sum fun turn _ ↦ Finset.sum_le_sum fun unit _ ↦
        chosenOrientedDepthSlabs_atoms_le input hanchor hb hpad htile hM hα hs
          axis Set.univ r v hv turn unit (physicalContactRows r v unit)
    _ = ENNReal.ofReal (depthBudget * En) := by
      simp only [Finset.sum_const,Fintype.card_fin,Fintype.card_bool,Finset.card_univ,nsmul_eq_mul,Nat.cast_ofNat]
      rw [← mul_assoc,← mul_assoc,show (2 : ℝ≥0∞) * 4 * 256 = 2048 by norm_num,
        ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2048 : ℝ))]
      congr 1
      unfold depthBudget C En
      ring

/-- The actual fixed response-head scores, summed over the physical
cut and both axes, have a uniform output-law budget. -/
theorem chosenOutputResponseHeads_atoms_le (input : EnergyInput q hq n j)
    (hanchor : input.anchor = 0) (hb : selectedMeshIndex q hq n j ≤ n j)
    (hpad : square 0 (1024 * 2^(n j)) ⊆ input.sites)
    (htile : ∀ (i : I) x, x ∈ (input.tile i).sites →
      dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ mesh q hq n j)
    (hM : 1 ≤ moderate q hq n j) (hα : alpha q hq n j ≤ 1/4)
    {s : ℝ} (hs : startTime q hq n j ≤ s) (cap : ℕ) (B : Bool → ℕ)
    (hweak : 0 < (energyGeometry q hq n input.anchor j).weak) :
    let inside := square input.anchor (energyRadius n j)
    let geo := energyGeometry q hq n input.anchor j
    (∑ axis : Bool, ∑ a : InsertionLawAtom input.tile input.sites,
      insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
      ∑ y ∈ inside, ∫⁻ t in a.clockFiber (startTime q hq n j), ENNReal.ofReal
        (completedResponseHeadScore inside (chosenInsertionAtomSample input s a t).active
          geo axis hweak cap (B axis) (fill input.sites input.exterior a.field) y) ∂clockLaw I) ≤
      ENNReal.ofReal (147456 * input.expectedEnergy s) := by
  intro inside geo
  let score (axis : Bool) (a : InsertionLawAtom input.tile input.sites) (y : Vertex)
      (t : I ⊕ I → ℝ) := completedResponseHeadScore inside (chosenInsertionAtomSample input s a t).active
        geo axis hweak cap (B axis) (fill input.sites input.exterior a.field) y
  change (∑ axis : Bool, ∑ a : InsertionLawAtom input.tile input.sites, _ * ∑ y ∈ inside,
    ∫⁻ t in a.clockFiber (startTime q hq n j), ENNReal.ofReal (score axis a y t) ∂clockLaw I) ≤ _
  have hSum (axis : Bool) (a : InsertionLawAtom input.tile input.sites) :
      (∑ y ∈ inside, ∫⁻ t in a.clockFiber (startTime q hq n j), ENNReal.ofReal (score axis a y t) ∂clockLaw I) =
        ∫⁻ t in a.clockFiber (startTime q hq n j), ∑ y ∈ inside, ENNReal.ofReal (score axis a y t) ∂clockLaw I :=
    (lintegral_finsetSum inside fun y _ ↦
      (measurable_of_finite (fun z : SquareSample inside ↦ ENNReal.ofReal
        (completedResponseHeadScore inside z.active geo axis hweak cap (B axis) (fill input.sites input.exterior a.field) y))).comp
        (measurable_chosenInsertionAtomSample input hs (zero_lt_one.trans_le hM) a)).symm
  simp_rw [hSum]
  have hBound (axis : Bool) :
      (∑ a : InsertionLawAtom input.tile input.sites, insertionAtomWeight input.exterior input.tile q input.mass
        a.retained a.field a.nomination * ∫⁻ t in a.clockFiber (startTime q hq n j),
          ∑ y ∈ inside, ENNReal.ofReal (score axis a y t) ∂clockLaw I) ≤
        ENNReal.ofReal (73728 * input.expectedEnergy s) := by
    refine (?_ : _ ≤ _).trans (chosenResponseEnvelope_atoms_le input hanchor hb hpad htile hM hα hs axis cap (B axis) hweak)
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul' le_rfl
    apply lintegral_mono
    intro t
    have hNon (y : Vertex) (_ : y ∈ inside) : 0 ≤ score axis a y t := completedResponseHeadScore_nonneg ..
    change (∑ y ∈ inside, ENNReal.ofReal (score axis a y t)) ≤ _
    rw [← ENNReal.ofReal_sum_of_nonneg hNon]
    exact ENNReal.ofReal_le_ofReal (sum_completedResponseHeadScores_le ..)
  calc
    _ ≤ ∑ _ : Bool, ENNReal.ofReal (73728 * input.expectedEnergy s) := Finset.sum_le_sum fun axis _ ↦ hBound axis
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

end Lorentz.Transport
