module

public import Lorentz.Transport.ContactClockRecord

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
local notation "Record" b => OutputContactRecord input b

/-- If a lane has no source clocks on the reference measure's support,
its weighted transported law is zero. -/
theorem transportedClockLaw_eq_zero_of_noSource (x : Lane) (hv : 530 ≤ v)
    (s : ℝ) (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j) (count : ℕ) (small : Bool)
    (h : ¬ ∃ t : I ⊕ I → ℝ, (∀ i, 0 ≤ t (.inr i)) ∧ t ∈ x.sourceEvent hv s count small) :
    x.transportedClockLaw hv s count small = 0 := by
  let a := x.1.source
  change Measure.map x.2.2.2.1.clocks
    ((insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination • clockLaw I).restrict
      (x.sourceEvent hv s count small)) = 0
  rw [← restrict_inter_nonnegativeMarks _ _ (x.measurableSet_sourceEvent hv s hs hM count small)]
  have he : x.sourceEvent hv s count small ∩ nonnegativeMarks = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun t ht ↦ h ⟨t,ht.2,ht.1⟩)
  simp only [he,Measure.restrict_empty,Measure.map_zero]

set_option maxHeartbeats 500000 in
/-- Without a nomination change, the weighted physical measure pays
one finite-energy factor for each recovered tagged contact. -/
theorem transportedUnchangedLanes_le (F : Finset Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (s : ℝ) (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j) (count : ℕ)
    (b : Atom) (unit : Fin 256) (records : Finset (Record b)) (K : ℕ) (hcard : records.card ≤ K)
    (hRecord : ∀ z ∈ records, admissibleRestoredContact b z.1)
    (hF : ∀ x ∈ F, ∃ z ∈ records,
      x.transportKey hv hin = TransportKey.ofRecord b z unit .unchanged none) :
    (∑ x ∈ F, x.transportedClockLaw hv s count (smallInsertionBin q hq n j s v)) ≤
      ((K : ℝ≥0∞) * finiteEnergy q) •
        (insertionAtomWeight input.exterior input.tile q input.mass b.retained b.field b.nomination • clockLaw I) := by
  classical
  let small := smallInsertionBin q hq n j s v
  let mk (z : Record b) := TransportKey.ofRecord b z unit .unchanged none
  let E (z : records) := sourceForKey F hv hin s count small (mk z.val)
  have hKey (x : Lane) (hx : x ∈ F) : x.transportKey hv hin ∈ records.image mk := by
    obtain ⟨z,hz,he⟩ := hF x hx
    exact Finset.mem_image.mpr ⟨z,hz,he.symm⟩
  have hMk : Function.Injective mk := by
    intro z w he
    have he' : (z,(InsertionAtomAction.unchanged : InsertionAtomAction I),(none : Option Vertex)) =
        (w,InsertionAtomAction.unchanged,none) := TransportKey.ofRecord_injective b unit he
    exact congrArg (fun p : (Record b) × InsertionAtomAction I × Option Vertex ↦ p.1) he'
  have hDom := unchangedContactClockLaw_sum_le input.exterior input.tile q hq input.mass b.retained b.field
    b.nomination records Prod.fst K hcard E (fun z ↦ (hRecord z.val z.property).1)
    (fun z ↦ (hRecord z.val z.property).2)
  rw [transportedClockLaw_sum_keys F hv hin s hs hM count small (records.image mk) hKey,
    Finset.sum_image (fun _ _ _ _ he ↦ hMk he)]
  refine le_trans (Eq.le ?_) hDom
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro z _
  change Measure.map id _ = _
  rw [Measure.map_id]
  rfl

end Lorentz.Transport.ContactSourceLane
