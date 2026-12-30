module

public import Lorentz.Transport.ContactFiberWeights
public import Lorentz.Transport.ContactLaneMarks

@[expose] public section

namespace Lorentz.Transport.ContactSourceLane

open Exposure Geometry MeasureTheory ScaleParameterBudget Surgery
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
variable {input : EnergyInput q hq n j} {code : Dart ↪ ℕ} {v : ℕ} {hanchor : input.anchor = 0}

local notation "I" => Center q hq n j
local notation "Lane" => ContactSourceLane input code v hanchor
local notation "cut" => square input.anchor (energyRadius n j)
local notation "Atom" => InsertionLawAtom input.tile input.sites
abbrev OutputContactRecord (input : EnergyInput q hq n j) (b : InsertionLawAtom input.tile input.sites) :=
  RestoredContact (fill input.sites input.exterior b.field) × Dart

local notation "Record" b => OutputContactRecord input b

/-- A fixed marked physical reconstruction together with its unit and
its edit. The clock measure of this key is computed from the actual
source events in the corresponding fiber. -/
def TransportKey.ofRecord (b : Atom) (z : Record b) (unit : Fin 256) (edit : InsertionAtomAction I)
    (oldNom : Option Vertex) : TransportKey input :=
  ⟨b,z.1.old,z.1.site,z.1.pairing,z.2,unit,edit,oldNom⟩

theorem TransportKey.ofRecord_injective (b : Atom) (unit : Fin 256) :
    Function.Injective (fun z : (Record b) × InsertionAtomAction I × Option Vertex ↦
      TransportKey.ofRecord b z.1 unit z.2.1 z.2.2) := by
  intro z w he
  refine Prod.ext (Prod.ext ?_ (congrArg TransportKey.tag he))
    (Prod.ext (congrArg TransportKey.edit he) (congrArg TransportKey.restoredNomination he))
  exact RestoredContact.old_injective (congrArg TransportKey.oldField he)

/-- When comparing a lane with a fixed completed atom, the recorded
physical inverse moves to the same atom by equality of output fields. -/
noncomputable def inverseRecordAt (x : Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (b : Atom) (hb : x.outputAtom hv hin = b) : Record b :=
  (hb ▸ x.inverseRecord hv hin,x.1.tag)

theorem transportKey_eq_ofRecord (x : Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (b : Atom) (hb : x.outputAtom hv hin = b) :
    x.transportKey hv hin = TransportKey.ofRecord b (x.inverseRecordAt hv hin b hb)
      x.2.1 x.2.2.2.1 (x.2.2.2.1.oldNomination x.1.source) := by
  subst b
  rfl

theorem TransportKey.ofRecord_sourceWeight_shift (b : Atom) (z : Record b) (unit : Fin 256) (i : I) :
    (TransportKey.ofRecord b z unit (.shift i) none).sourceWeight =
      insertionAtomWeight input.exterior input.tile q input.mass b.retained
        (fun w : input.sites ↦ z.1.old w.val) b.nomination := rfl

theorem TransportKey.ofRecord_sourceWeight_clear (b : Atom) (z : Record b) (unit : Fin 256) (i : I)
    (oldNom : Option Vertex) :
    (TransportKey.ofRecord b z unit (.clear i) oldNom).sourceWeight =
      insertionAtomWeight input.exterior input.tile q input.mass b.retained
        (fun w : input.sites ↦ z.1.old w.val) (Function.update b.nomination i oldNom) := rfl

theorem TransportKey.ofRecord_sourceWeight_unchanged (b : Atom) (z : Record b) (unit : Fin 256) :
    (TransportKey.ofRecord b z unit .unchanged none).sourceWeight =
      insertionAtomWeight input.exterior input.tile q input.mass b.retained
        (fun w : input.sites ↦ z.1.old w.val) b.nomination := rfl

/-- Reindex a marked lane sum by any finite set of reconstructible
branches covering the lane keys. Every branch retains its actual source
restriction. -/
theorem transportedClockLaw_sum_keys (F : Finset Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (s : ℝ) (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j)
    (count : ℕ) (small : Bool) (K : Finset (TransportKey input))
    (hK : ∀ x ∈ F, x.transportKey hv hin ∈ K) :
    (∑ x ∈ F, x.transportedClockLaw hv s count small) =
      ∑ key ∈ K, ((key.sourceWeight • clockLaw I).restrict (sourceForKey F hv hin s count small key)).map
        key.edit.clocks := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hK (fun x ↦ x.transportedClockLaw hv s count small)]
  exact Finset.sum_congr rfl (fun key _ ↦ transportedClockLaw_sum_forKey F hv hin s hs hM count small key)

end Lorentz.Transport.ContactSourceLane
