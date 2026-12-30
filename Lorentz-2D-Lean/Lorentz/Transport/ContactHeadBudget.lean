module

public import Lorentz.Transport.ContactMarkCatalog

@[expose] public section

namespace Lorentz.Transport.ContactSourceLane

open Exposure Geometry MeasureTheory ScaleParameterBudget Network.PhysicalEnergy
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
variable (input : EnergyInput q hq n j)

local notation "I" => Center q hq n j
local notation "cut" => square input.anchor (energyRadius n j)
local notation "Atom" => InsertionLawAtom input.tile input.sites
local notation "geo" => energyGeometry q hq n input.anchor j
local notation "cap" => depthScoreCap (moderate q hq n j)

set_option maxHeartbeats 750000 in
/-- The full physical head catalogue pays only the star budget and
stopped-response budget for the completed atom law. -/
theorem completedHeadCharges_atoms_le
    (hanchor : input.anchor = 0) (hb : selectedMeshIndex q hq n j ≤ n j)
    (hpad : square 0 (1024 * 2^(n j)) ⊆ input.sites)
    (htile : ∀ (i : I) x, x ∈ (input.tile i).sites →
      dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ mesh q hq n j)
    (hM : 1 ≤ moderate q hq n j) (hα : alpha q hq n j ≤ 1/4)
    {s : ℝ} (hs : startTime q hq n j ≤ s) (B : Bool → ℕ) (hweak : 0 < (geo).weak) :
    (∑ b : Atom, insertionAtomWeight input.exterior input.tile q input.mass b.retained b.field b.nomination *
      ∑ y ∈ cut, ∫⁻ t in b.clockFiber (startTime q hq n j),
        ENNReal.ofReal (completedHeadCharge b s B hweak y t) ∂clockLaw I) ≤
    ENNReal.ofReal (147458 * input.expectedEnergy s) := by
  classical
  let W (b : Atom) := insertionAtomWeight input.exterior input.tile q input.mass b.retained b.field b.nomination
  let S := startTime q hq n j
  let ν := clockLaw I
  let energy := input.expectedEnergy s
  let stars (b : Atom) (y : Vertex) (t : I ⊕ I → ℝ) :=
    physicalRegionalStar geo input.exterior {y} (chosenInsertionAtomSample input s b t)
  let resp (axis : Bool) (b : Atom) (y : Vertex) (t : I ⊕ I → ℝ) :=
    completedResponseHeadScore cut (chosenInsertionAtomSample input s b t).active geo axis hweak
      cap (B axis) (fill input.sites input.exterior b.field) y
  have hStar (b : Atom) (y : Vertex) (t : I ⊕ I → ℝ) : 0 ≤ stars b y t :=
    Finset.sum_nonneg (fun _ _ ↦ by unfold H activeStar stepSq; positivity)
  have hResp (axis : Bool) (b : Atom) (y : Vertex) (t : I ⊕ I → ℝ) : 0 ≤ resp axis b y t :=
    completedResponseHeadScore_nonneg _ _ _ _ _ _ _ _ _
  have hM₀ : 0 < moderate q hq n j := zero_lt_one.trans_le hM
  have hStarMeas (b : Atom) (y : Vertex) : Measurable (fun t ↦ ENNReal.ofReal (stars b y t)) :=
    (measurable_of_finite (fun a : SquareSample cut ↦ ENNReal.ofReal (physicalRegionalStar geo input.exterior {y} a))).comp
      (measurable_chosenInsertionAtomSample input hs hM₀ b)
  have hRespMeas (axis : Bool) (b : Atom) (y : Vertex) : Measurable (fun t ↦ ENNReal.ofReal (resp axis b y t)) :=
    (measurable_of_finite (fun a : SquareSample cut ↦ ENNReal.ofReal
      (completedResponseHeadScore cut a.active geo axis hweak cap (B axis) (fill input.sites input.exterior b.field) y))).comp
      (measurable_chosenInsertionAtomSample input hs hM₀ b)
  let starSum (b : Atom) (y : Vertex) := ∫⁻ t in b.clockFiber S, ENNReal.ofReal (stars b y t) ∂ν
  let respSum (axis : Bool) (b : Atom) (y : Vertex) := ∫⁻ t in b.clockFiber S, ENNReal.ofReal (resp axis b y t) ∂ν
  have hPoint (b : Atom) (y : Vertex) : (∫⁻ t in b.clockFiber S,
      ENNReal.ofReal (completedHeadCharge b s B hweak y t) ∂ν) ≤ starSum b y + ∑ axis : Bool, respSum axis b y := by
    calc
      _ ≤ ∫⁻ t in b.clockFiber S, ENNReal.ofReal (stars b y t) + ∑ axis : Bool, ENNReal.ofReal (resp axis b y t) ∂ν := by
        apply lintegral_mono
        intro t
        change _ ≤ ENNReal.ofReal (stars b y t) + ∑ axis : Bool, ENNReal.ofReal (resp axis b y t)
        rw [← ENNReal.ofReal_sum_of_nonneg (fun axis _ ↦ hResp axis b y t),
          ← ENNReal.ofReal_add (hStar b y t) (Finset.sum_nonneg fun axis _ ↦ hResp axis b y t)]
        exact ENNReal.ofReal_le_ofReal (completedHeadCharge_le_scores b s B hweak y t)
      _ = _ := by
        rw [lintegral_add_left (hStarMeas b y),lintegral_finsetSum _ (fun axis _ ↦ hRespMeas axis b y)]
  have hStarBudget : (∑ b : Atom, W b * ∑ y ∈ cut, starSum b y) ≤ ENNReal.ofReal (2 * energy) :=
    chosenOutputStars_atoms_le input hs hM₀
  have hRespBudget : (∑ axis : Bool, ∑ b : Atom, W b * ∑ y ∈ cut, respSum axis b y) ≤ ENNReal.ofReal (147456 * energy) :=
    chosenOutputResponseHeads_atoms_le input hanchor hb hpad htile hM hα hs cap B hweak
  change (∑ b : Atom, W b * ∑ y ∈ cut, ∫⁻ t in b.clockFiber S,
    ENNReal.ofReal (completedHeadCharge b s B hweak y t) ∂ν) ≤ _
  calc
    _ ≤ ∑ b : Atom, W b * ∑ y ∈ cut, (starSum b y + ∑ axis : Bool, respSum axis b y) :=
      Finset.sum_le_sum fun b _ ↦ mul_le_mul' le_rfl (Finset.sum_le_sum fun y _ ↦ hPoint b y)
    _ = (∑ b : Atom, W b * ∑ y ∈ cut, starSum b y) + ∑ axis : Bool, ∑ b : Atom, W b * ∑ y ∈ cut, respSum axis b y := by
      simp only [Finset.sum_add_distrib,mul_add,Finset.mul_sum]
      congr 1
      calc
        _ = ∑ b : Atom, ∑ axis : Bool, ∑ y ∈ cut, W b * respSum axis b y := by
          apply Finset.sum_congr rfl
          intro b _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ ENNReal.ofReal (2 * energy) + ENNReal.ofReal (147456 * energy) := add_le_add hStarBudget hRespBudget
    _ = _ := by
      have hE : 0 ≤ energy := zero_le_one.trans (input.one_le_expectedEnergy hM₀ hs)
      rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hE)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 147456) hE),← add_mul]
      congr 1
      norm_num [energy]

end Lorentz.Transport.ContactSourceLane
