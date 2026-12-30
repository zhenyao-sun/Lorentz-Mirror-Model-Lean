module

public import Lorentz.Transport.ChosenDepthOutput
public import Lorentz.Transport.ResponseCompletedLaw

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry MeasureTheory Network.ExposedWire Network.PhysicalEnergy ScaleParameterBudget
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

/-- The actual response scores summed on the physical and clock atoms
of the chosen energy law. The response cutoff can be any finite value,
and the constant is independent of that value and of the trace cap. -/
theorem chosenResponseEnvelope_atoms_le (input : EnergyInput q hq n j)
    (hanchor : input.anchor = 0) (hb : selectedMeshIndex q hq n j ≤ n j)
    (hpad : square 0 (1024 * 2^(n j)) ⊆ input.sites)
    (htile : ∀ (i : Center q hq n j) x, x ∈ (input.tile i).sites →
      dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint
        x.toPoint ≤ mesh q hq n j)
    (hM : 1 ≤ moderate q hq n j) (hα : alpha q hq n j ≤ 1/4)
    {s : ℝ} (hs : startTime q hq n j ≤ s) (axis : Bool) (cap B : ℕ)
    (hweak : 0 < (energyGeometry q hq n input.anchor j).weak) :
    let inside := square input.anchor (energyRadius n j)
    let geo := energyGeometry q hq n input.anchor j
    (∑ a : InsertionLawAtom input.tile input.sites,
      insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
      ∫⁻ t in a.clockFiber (startTime q hq n j),
        let active := (chosenInsertionAtomSample input s a t).active
        let ω := fill input.sites input.exterior a.field
        ENNReal.ofReal (responseFillingScore inside active geo axis hweak cap B
          (depthReference (inside ∩ active) ω) (fun x ↦ ω x.val)) ∂clockLaw (Center q hq n j)) ≤
      ENNReal.ofReal (73728 * input.expectedEnergy s) := by
  intro inside geo
  exact chosenCompletedScore_atoms_le input hanchor hb hpad htile hM hα hs 73728 (by norm_num)
    (fun active ↦ responseFillingScore inside active geo axis hweak cap B)
    (fun active ↦ responseFillingScore_uniform_le inside active geo axis hweak cap B)
    (fun active ↦ responseFillingScore_nonneg inside active geo axis hweak cap B)

end Lorentz.Transport
