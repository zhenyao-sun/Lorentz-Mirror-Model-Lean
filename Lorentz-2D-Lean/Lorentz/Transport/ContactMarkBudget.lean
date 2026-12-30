module

public import Lorentz.Transport.ContactDepthBudget
public import Lorentz.Transport.ContactHeadBudget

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

/-- Uniform score budget for the complete physical mark catalogue.
Heads have one copy for each unit. The separate near and far scores
use two copies of the same depth catalogue. -/
noncomputable def contactMarkBudget : ℝ := 256 * 147458 + 2 * contactDepthBudget

theorem contactMarkBudget_nonneg : 0 ≤ contactMarkBudget := by
  unfold contactMarkBudget
  have := contactDepthBudget_nonneg
  positivity

set_option maxHeartbeats 1100000 in
/-- All completed marked statistics together are controlled by a
constant times the true finite-exposure physical energy. -/
theorem completedContactMarks_atoms_le
    (hanchor : input.anchor = 0) (hb : selectedMeshIndex q hq n j ≤ n j)
    (hpad : square 0 (1024 * 2^(n j)) ⊆ input.sites)
    (htile : ∀ (i : I) x, x ∈ (input.tile i).sites →
      dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ mesh q hq n j)
    (hM : 1 ≤ moderate q hq n j) (hα : alpha q hq n j ≤ 1/4)
    {s : ℝ} (hs : startTime q hq n j ≤ s) (v : ℕ) (hv : 530 ≤ v) (B : Bool → ℕ) (hweak : 0 < (geo).weak) :
    (∑ mark : ContactMark cut (energyRadius n j) v, ∑ b : Atom,
      insertionAtomWeight input.exterior input.tile q input.mass b.retained b.field b.nomination *
        ∫⁻ t in b.clockFiber (startTime q hq n j), contactMarkScore b s B hweak mark t ∂clockLaw I) ≤
      ENNReal.ofReal (contactMarkBudget * input.expectedEnergy s) := by
  classical
  let W (b : Atom) := insertionAtomWeight input.exterior input.tile q input.mass b.retained b.field b.nomination
  let S := startTime q hq n j
  let ν := clockLaw I
  let E := input.expectedEnergy s
  let head (b : Atom) (y : Vertex) := ∫⁻ t in b.clockFiber S, ENNReal.ofReal (completedHeadCharge b s B hweak y t) ∂ν
  let depth (b : Atom) (z : ContactDepthMark (energyRadius n j) v) := ∫⁻ t in b.clockFiber S,
    ENNReal.ofReal (completedMarkedDepthCharge b s z.1 z.2.1 z.2.2.1.val z.2.2.2 t) ∂ν
  have hHead (unit : Fin 256) : (∑ y : cut, ∑ b : Atom, W b * head b y.val) ≤ ENNReal.ofReal (147458 * E) := by
    rw [Finset.sum_comm]
    have hAttach : (cut).attach = Finset.univ := Finset.ext fun y ↦ by simp
    have he (b : Atom) : (∑ y : cut, W b * head b y.val) = W b * ∑ y ∈ cut, head b y := by
      rw [Finset.mul_sum,← hAttach]
      exact Finset.sum_attach cut (fun y ↦ W b * head b y)
    simp_rw [he]
    exact completedHeadCharges_atoms_le input hanchor hb hpad htile hM hα hs B hweak
  have hDepth : (∑ z : ContactDepthMark (energyRadius n j) v, ∑ b : Atom, W b * depth b z) ≤
      ENNReal.ofReal (contactDepthBudget * E) :=
    completedMarkedDepthCharges_atoms_le input hanchor hb hpad htile hM hα hs (energyRadius n j) v hv
  unfold ContactMark
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  change (∑ _unit : Fin 256, ∑ y : cut, ∑ b : Atom, W b * head b y.val) +
    (∑ _reverse : Bool, ∑ z : ContactDepthMark (energyRadius n j) v, ∑ b : Atom, W b * depth b z) ≤ _
  calc
    _ ≤ (∑ _unit : Fin 256, ENNReal.ofReal (147458 * E)) + ∑ _reverse : Bool, ENNReal.ofReal (contactDepthBudget * E) :=
      add_le_add (Finset.sum_le_sum (fun unit _ ↦ hHead unit)) (Finset.sum_le_sum fun _ _ ↦ hDepth)
    _ = _ := by
      have hE : 0 ≤ E := zero_le_one.trans (input.one_le_expectedEnergy (zero_lt_one.trans_le hM) hs)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 256),
        ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by norm_num) (mul_nonneg contactDepthBudget_nonneg hE))]
      congr 1
      unfold contactMarkBudget
      ring

end Lorentz.Transport.ContactSourceLane
