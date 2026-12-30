module

public import Lorentz.Transport.ContactClockEdits
public import Lorentz.Transport.ChosenRemovalLayout

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry ScaleParameterBudget Network Network.PhysicalEnergy Function
open scoped Classical

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

/-- A good contributing circuit pays its two-axis physical star charge
by the averaged retained contacts on one actual supporting chart. The
chart, return unit, switch sites and output fields are shared by both
axis scores. -/
theorem chosenGoodCircuitCharge_le_retainedOutputs
    (input : EnergyInput q hq n j) (code : Dart ↪ ℕ) (s : ℝ) (v count : ℕ)
    (a : InsertionLawAtom input.tile input.sites) (t : Center q hq n j ⊕ Center q hq n j → ℝ)
    (tag : Dart) (mark : Vertex) (hanchor : input.anchor = 0)
    (hL : mesh q hq n j ≤ blockSide q hq n j s) (hvL : (2 : ℝ)^v ≤ blockSide q hq n j s)
    (hv : 530 ≤ v) (hm : 0 < count)
    (htile : ∀ (i : Center q hq n j) x, x ∈ (input.tile i).sites →
      dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤
        mesh q hq n j)
    (hcap : (depthScoreCap (moderate q hq n j) : ℝ) ≤ (count : ℝ) / 4)
    (htag : tag ∈ transportCircuits code (square input.anchor (energyRadius n j))
      (chosenInsertionAtomSample input s a t).active (fill input.sites input.exterior a.field)
      (depthScoreCap (moderate q hq n j)))
    (hb : circuitInBin (circuitTrace (fill input.sites input.exterior a.field) tag) v)
    (hGood : ¬ circuitHasBadContactBox input code s v count (a.chart t)
      (circuitTrace (fill input.sites input.exterior a.field) tag))
    (hweak : 0 < (energyGeometry q hq n input.anchor j).weak)
    (B : Bool → ℕ) (hB : ∀ axis η, ∀ i l : ExposedVertex (square input.anchor (energyRadius n j))
      (chosenInsertionAtomSample input s a t).active,
      32 * (1 + responseResistance (energyGeometry q hq n input.anchor j) axis η hweak i l) ≤
        responseBinScale (B axis)) :
    let ω := fill input.sites input.exterior a.field
    let inside := square input.anchor (energyRadius n j)
    let active := (chosenInsertionAtomSample input s a t).active
    let geo := energyGeometry q hq n input.anchor j
    let cap := depthScoreCap (moderate q hq n j)
    ∃ (C : RetainedContactChart ω tag mark (energyRadius n j) v) (k : Fin 256),
      let returns := C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (input.tile i))
        (startTime q hq n j) t (active.image (rotateVertex^[C.turn.val]))
      let U (ret : (C.returns k).returns) := Classical.choice (C.exists_slabContact hb hv k ret)
      ((count : ℝ) / 4 ≤ returns.card) ∧
      Set.InjOn (fun ret ↦ (U ret).physicalSite) returns ∧
      (count : ℝ) * (∑ y ∈ contactArcHeads inside active (circuitTrace ω tag), H geo ω y) ≤
        42498432 * ∑ ret ∈ returns, ∑ axis : Bool,
          ((U ret).outputScore inside active geo axis hweak cap (B axis) Set.univ false +
            (U ret).outputScore inside active geo axis hweak cap (B axis) Set.univ true) := by
  classical
  intro ω inside active geo cap
  obtain ⟨C,k,hC⟩ := exists_chosenRetainedContactChart input code s v count cap (a.chart t)
    hanchor hL hvL hm hcap (chosenRemovalLayout input htile).pairwise_disjoint active tag mark htag hb hGood
  let returns := C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (input.tile i))
    (startTime q hq n j) t (active.image (rotateVertex^[C.turn.val]))
  let U (ret : (C.returns k).returns) := Classical.choice (C.exists_slabContact hb hv k ret)
  let P := contactArcHeads inside active (circuitTrace ω tag)
  let score (ret : (C.returns k).returns) (axis : Bool) :=
    (U ret).outputScore inside active geo axis hweak cap (B axis) Set.univ false +
    (U ret).outputScore inside active geo axis hweak cap (B axis) Set.univ true
  obtain ⟨_,_,hin,hunique,hpos,hLen⟩ := Finset.mem_filter.mp htag
  have hin' (e : Dart) (he : e ∈ circuitTrace ω tag) : e.head ∈ inside ∧ e.tail ∈ inside :=
    ((mem_windowDarts _ _).mp (hin e he)).symm
  have hEach (axis : Bool) := C.retainedCircuitCharge_average input.tile (startTime q hq n j) t hb hv
    hin' hunique hpos geo axis hweak cap hLen Set.univ (fun _ _ _ _ ↦ Set.mem_univ _) (B axis) (hB axis) k count hC
  refine ⟨C,k,hC,(hEach false).1,?_⟩
  change (count : ℝ) * (∑ y ∈ P, H geo ω y) ≤ 42498432 * ∑ ret ∈ returns, ∑ axis : Bool, score ret axis
  unfold H
  rw [Finset.sum_comm,Finset.mul_sum,Finset.sum_comm (s := returns),Finset.mul_sum]
  exact Finset.sum_le_sum fun axis _ ↦ (hEach axis).2

end Lorentz.Transport
