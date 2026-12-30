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

/-- The physical rounded depth budget, over both axes and every
orientation and unit. This value is independent of the number of rows. -/
noncomputable def contactDepthBudget : ℝ :=
  2048 * (300 * transportLineBound * (2 + (4 / Real.log 3 + 5) / 4))

theorem contactDepthBudget_nonneg : 0 ≤ contactDepthBudget := by
  unfold contactDepthBudget
  have hlog := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  positivity

set_option maxHeartbeats 1000000 in
/-- Summing the finite depth mark catalogue under the completed law
uses exactly the existing all-row, all-orientation depth budget. -/
theorem completedMarkedDepthCharges_atoms_le
    (hanchor : input.anchor = 0) (hb : selectedMeshIndex q hq n j ≤ n j)
    (hpad : square 0 (1024 * 2^(n j)) ⊆ input.sites)
    (htile : ∀ (i : I) x, x ∈ (input.tile i).sites →
      dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ mesh q hq n j)
    (hM : 1 ≤ moderate q hq n j) (hα : alpha q hq n j ≤ 1/4)
    {s : ℝ} (hs : startTime q hq n j ≤ s) (r v : ℕ) (hv : 530 ≤ v) :
    (∑ z : ContactDepthMark r v, ∑ b : Atom,
      insertionAtomWeight input.exterior input.tile q input.mass b.retained b.field b.nomination *
      ∫⁻ t in b.clockFiber (startTime q hq n j),
        ENNReal.ofReal (∑ axis : Bool, completedDepthStubScore cut (chosenInsertionAtomSample input s b t).active geo axis
          z.2.2.2 (orientedSlabDepth v z.1 z.2.1 z.2.2.1.val) Set.univ cap (fill input.sites input.exterior b.field)) ∂clockLaw I) ≤
      ENNReal.ofReal (contactDepthBudget * input.expectedEnergy s) := by
  classical
  let W (b : Atom) := insertionAtomWeight input.exterior input.tile q input.mass b.retained b.field b.nomination
  let S := startTime q hq n j
  let ν := clockLaw I
  let point (axis : Bool) (z : ContactDepthMark r v) (b : Atom) (t : I ⊕ I → ℝ) :=
    completedDepthStubScore cut (chosenInsertionAtomSample input s b t).active geo axis
      z.2.2.2 (orientedSlabDepth v z.1 z.2.1 z.2.2.1.val) Set.univ cap (fill input.sites input.exterior b.field)
  have hPoint (axis : Bool) (z : ContactDepthMark r v) (b : Atom) (t : I ⊕ I → ℝ) : 0 ≤ point axis z b t :=
    completedDepthStubScore_nonneg _ _ _ _ _ _ _ _ _
  have hMeas (axis : Bool) (z : ContactDepthMark r v) (b : Atom) :
      Measurable (fun t ↦ ENNReal.ofReal (point axis z b t)) :=
    (measurable_of_finite (fun a : SquareSample cut ↦ ENNReal.ofReal
      (completedDepthStubScore cut a.active geo axis z.2.2.2 (orientedSlabDepth v z.1 z.2.1 z.2.2.1.val)
        Set.univ cap (fill input.sites input.exterior b.field)))).comp
      (measurable_chosenInsertionAtomSample input hs (zero_lt_one.trans_le hM) b)
  let cost (axis : Bool) (z : ContactDepthMark r v) (b : Atom) :=
    ∫⁻ t in b.clockFiber S, ENNReal.ofReal (point axis z b t) ∂ν
  have hAxis (z : ContactDepthMark r v) (b : Atom) :
      (∫⁻ t in b.clockFiber S, ENNReal.ofReal (∑ axis : Bool, point axis z b t) ∂ν) = ∑ axis : Bool, cost axis z b := by
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun axis _ ↦ hPoint axis z b _)]
    exact lintegral_finsetSum _ (fun axis _ ↦ hMeas axis z b)
  have hRows (axis : Bool) (turn : Fin 4) (unit : Fin 256) (b : Atom) :
      (∑ row : physicalContactRows r v unit, ∑ stub : CutStub (orientedDepthSlab r v turn unit row.val),
        cost axis ⟨turn,unit,row,stub⟩ b) =
      ∫⁻ t in b.clockFiber S, ENNReal.ofReal (∑ row ∈ physicalContactRows r v unit,
        completedDepthScore cut (chosenInsertionAtomSample input s b t).active geo axis (orientedDepthSlab r v turn unit row)
          (orientedSlabDepth v turn unit row) Set.univ cap (fill input.sites input.exterior b.field)) ∂ν := by
    let R := physicalContactRows r v unit
    let rowScore (row : ℤ) (t : I ⊕ I → ℝ) := completedDepthScore cut (chosenInsertionAtomSample input s b t).active geo axis
      (orientedDepthSlab r v turn unit row) (orientedSlabDepth v turn unit row) Set.univ cap (fill input.sites input.exterior b.field)
    have hRowNonneg (row : ℤ) (t : I ⊕ I → ℝ) : 0 ≤ rowScore row t := completedDepthScore_nonneg _ _ _ _ _ _ _ _ _
    have hRead (row : ℤ) : Measurable (fun t ↦ ENNReal.ofReal (rowScore row t)) :=
      (measurable_of_finite (fun a : SquareSample cut ↦ ENNReal.ofReal (completedDepthScore cut a.active geo axis
        (orientedDepthSlab r v turn unit row) (orientedSlabDepth v turn unit row) Set.univ cap
        (fill input.sites input.exterior b.field)))).comp (measurable_chosenInsertionAtomSample input hs (zero_lt_one.trans_le hM) b)
    change _ = ∫⁻ t in b.clockFiber S, ENNReal.ofReal (∑ row ∈ R, rowScore row t) ∂ν
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun row _ ↦ hRowNonneg row _)]
    have hAttach : R.attach = Finset.univ := Finset.ext fun row ↦ by simp
    have heAttach : (∑ row ∈ R, ∫⁻ t in b.clockFiber S, ENNReal.ofReal (rowScore row t) ∂ν) =
        ∑ row : R, ∫⁻ t in b.clockFiber S, ENNReal.ofReal (rowScore row.val t) ∂ν := by
      rw [← Finset.sum_attach,hAttach]
    rw [lintegral_finsetSum _ (fun row _ ↦ hRead row),heAttach]
    apply Finset.sum_congr rfl
    intro row _
    have he (t : I ⊕ I → ℝ) : rowScore row.val t = ∑ stub : CutStub (orientedDepthSlab r v turn unit row.val),
        point axis ⟨turn,unit,row,stub⟩ b t := completedDepthScore_eq_sum_stubs _ _ _ _ _ _ _ _ _
    simp_rw [he,ENNReal.ofReal_sum_of_nonneg (fun stub _ ↦ hPoint axis ⟨turn,unit,row,stub⟩ b _)]
    rw [lintegral_finsetSum _ (fun stub _ ↦ hMeas axis ⟨turn,unit,row,stub⟩ b)]
  have hSwap (axis : Bool) (turn : Fin 4) (unit : Fin 256) :
      (∑ row : physicalContactRows r v unit, ∑ stub : CutStub (orientedDepthSlab r v turn unit row.val),
        ∑ b : Atom, W b * cost axis ⟨turn,unit,row,stub⟩ b) =
      ∑ b : Atom, W b * ∑ row : physicalContactRows r v unit, ∑ stub : CutStub (orientedDepthSlab r v turn unit row.val),
        cost axis ⟨turn,unit,row,stub⟩ b := by
    simp only [Finset.mul_sum]
    calc
      _ = ∑ row : physicalContactRows r v unit, ∑ b : Atom,
          ∑ stub : CutStub (orientedDepthSlab r v turn unit row.val), W b * cost axis ⟨turn,unit,row,stub⟩ b :=
        Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
      _ = _ := Finset.sum_comm
  change (∑ z : ContactDepthMark r v, ∑ b : Atom, W b *
    ∫⁻ t in b.clockFiber S, ENNReal.ofReal (∑ axis : Bool, point axis z b t) ∂ν) ≤ _
  simp_rw [hAxis,Finset.mul_sum]
  have hAxes : (∑ z : ContactDepthMark r v, ∑ b : Atom, ∑ axis : Bool, W b * cost axis z b) =
      ∑ axis : Bool, ∑ z : ContactDepthMark r v, ∑ b : Atom, W b * cost axis z b := by
    calc
      _ = ∑ z : ContactDepthMark r v, ∑ axis : Bool, ∑ b : Atom, W b * cost axis z b :=
        Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [hAxes]
  unfold ContactDepthMark
  simp_rw [Fintype.sum_sigma,hSwap,hRows]
  exact chosenOutputDepthCatalog_atoms_le input hanchor hb hpad htile hM hα hs r v hv

end Lorentz.Transport.ContactSourceLane
