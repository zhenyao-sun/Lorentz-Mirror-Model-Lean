module

public import Lorentz.Transport.ContactClearedSum
public import Lorentz.Transport.ContactUnchangedSum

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

def InsertionAtomAction.isShift (a : InsertionAtomAction I) : Prop := ∃ i, a = .shift i

def InsertionAtomAction.isClear (a : InsertionAtomAction I) : Prop := ∃ i, a = .clear i

/-- Uniform finite-energy factor for the three actual insertion edits,
excluding the finite multiplicity of marked physical predecessors. -/
noncomputable def contactClockComparison (q : ℝ) : ℝ≥0∞ :=
  finiteEnergy q * (32 : ℝ≥0∞)^4000 + 2 * finiteEnergy q + finiteEnergy q

set_option maxHeartbeats 1000000 in
/-- At a single completed physical mark and rounded unit, the sum over
actual lane laws is controlled by the physical predecessor count. The
clock translation and clear recovery pay no count of grid centers. -/
theorem markedTransportedClockLaw_le (F : Finset Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (s : ℝ) (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j) (count : ℕ)
    (b : Atom) (unit : Fin 256) (records : Finset (Record b)) (K : ℕ) (hcard : records.card ≤ K)
    (hRecord : ∀ z ∈ records, admissibleRestoredContact b z.1 ∧ circuitInBin (circuitTrace z.1.old z.2) v)
    (hOutput : ∀ x ∈ F, x.outputAtom hv hin = b ∧ x.2.1 = unit)
    (hMark : ∀ x ∈ F, ∀ hb : x.outputAtom hv hin = b, ∀ t,
      t ∈ x.sourceEvent hv s count (smallInsertionBin q hq n j s v) → x.inverseRecordAt hv hin b hb ∈ records)
    (hTile : ∀ i y, b.nomination i = some y → dist (chosenContactCenter input i) y.toPoint ≤ mesh q hq n j)
    (hCap : ∀ ω i, (∑ y ∈ (input.tile i).sites, (input.tile i).siteMass q input.mass ω y) ≤ 1/2)
    (hCert : ∀ x ∈ F, ∀ t, (∀ i, 0 ≤ t (.inr i)) →
      t ∈ x.sourceEvent hv s count (smallInsertionBin q hq n j s v) → LaneEditCertificate x hv hin s t) :
    (∑ x ∈ F, x.transportedClockLaw hv s count (smallInsertionBin q hq n j s v)) ≤
      ((K : ℝ≥0∞) * contactClockComparison q) •
        (insertionAtomWeight input.exterior input.tile q input.mass b.retained b.field b.nomination • clockLaw I) := by
  classical
  let small := smallInsertionBin q hq n j s v
  let law (x : Lane) := x.transportedClockLaw hv s count small
  let μ := insertionAtomWeight input.exterior input.tile q input.mass b.retained b.field b.nomination • clockLaw I
  let E := F.filter fun x ↦ ∃ t : I ⊕ I → ℝ, (∀ i, 0 ≤ t (.inr i)) ∧ t ∈ x.sourceEvent hv s count small
  let S := E.filter fun x ↦ InsertionAtomAction.isShift x.2.2.2.1
  let R := E.filter fun x ↦ ¬ InsertionAtomAction.isShift x.2.2.2.1
  let C := R.filter fun x ↦ InsertionAtomAction.isClear x.2.2.2.1
  let U := R.filter fun x ↦ ¬ InsertionAtomAction.isClear x.2.2.2.1
  have hFilter (x : Lane) (hx : x ∈ E) :
      x ∈ F ∧ ∃ t : I ⊕ I → ℝ, (∀ i, 0 ≤ t (.inr i)) ∧ t ∈ x.sourceEvent hv s count small :=
    Finset.mem_filter.mp hx
  have hE : (∑ x ∈ F, law x) = ∑ x ∈ E, law x := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hnot
    exact x.transportedClockLaw_eq_zero_of_noSource hv s hs hM count small
      (fun he ↦ hnot (Finset.mem_filter.mpr ⟨hx,he⟩))
  have hSum : (∑ x ∈ E, law x) = (∑ x ∈ S, law x) + (∑ x ∈ C, law x) + ∑ x ∈ U, law x := by
    rw [add_assoc,Finset.sum_filter_add_sum_filter_not,Finset.sum_filter_add_sum_filter_not]
  have hShift : (∑ x ∈ S, law x) ≤ ((K : ℝ≥0∞) * (finiteEnergy q * (32 : ℝ≥0∞)^4000)) • μ := by
    by_cases hN : S.Nonempty
    · obtain ⟨x,hx⟩ := hN
      obtain ⟨i,_⟩ := (Finset.mem_filter.mp hx).2
      apply transportedShiftLanes_le S hv hin s hs hM count b unit records K hcard hRecord _ hTile _ i
      · intro y hy
        obtain ⟨hyE,k,hk⟩ := Finset.mem_filter.mp hy
        obtain ⟨hyF,t,_,ht⟩ := hFilter y hyE
        obtain ⟨hb,hUnit⟩ := hOutput y hyF
        let z := y.inverseRecordAt hv hin b hb
        refine ⟨z,hMark y hyF hb t ht,k,?_⟩
        exact (y.transportKey_eq_ofRecord hv hin b hb).trans
          (congrArg₂ (fun u e ↦ TransportKey.ofRecord b z u e (e.oldNomination y.1.source)) hUnit hk)
      · intro y hy
        exact hCert y (hFilter y (Finset.mem_filter.mp hy).1).1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hN,Finset.sum_empty]
      exact Measure.le_iff.mpr (fun A _ ↦ by simp)
  have hClear : (∑ x ∈ C, law x) ≤ ((K : ℝ≥0∞) * (2 * finiteEnergy q)) • μ := by
    refine transportedClearedLanes_le C hv hin s hs hM count b unit records K hcard
      (fun z hz ↦ (hRecord z hz).1) ?_ hCap ?_
    · intro y hy
      obtain ⟨hyR,k,hk⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyF,t,hN,ht⟩ := hFilter y (Finset.mem_filter.mp hyR).1
      obtain ⟨hb,hUnit⟩ := hOutput y hyF
      let z := y.inverseRecordAt hv hin b hb
      have hCleared := (hCert y hyF t hN ht).clear k hk
      dsimp only at hCleared
      rw [hb] at hCleared
      let i : clearedCenters b := ⟨⟨k,hCleared.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hCleared.2.1⟩⟩
      refine ⟨z,hMark y hyF hb t ht,i,y.1.source.nomination k,nomination_mem_restoredNominees y.1.source k,?_⟩
      exact (y.transportKey_eq_ofRecord hv hin b hb).trans
        (congrArg₂ (fun u e ↦ TransportKey.ofRecord b z u e (e.oldNomination y.1.source)) hUnit hk)
    · intro y hy
      exact hCert y (hFilter y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1
  have hUnchanged : (∑ x ∈ U, law x) ≤ ((K : ℝ≥0∞) * finiteEnergy q) • μ := by
    apply transportedUnchangedLanes_le U hv hin s hs hM count b unit records K hcard
      (fun z hz ↦ (hRecord z hz).1)
    intro y hy
    obtain ⟨hyR,hNotClear⟩ := Finset.mem_filter.mp hy
    obtain ⟨hyE,hNotShift⟩ := Finset.mem_filter.mp hyR
    obtain ⟨hyF,t,_,ht⟩ := hFilter y hyE
    obtain ⟨hb,hUnit⟩ := hOutput y hyF
    let z := y.inverseRecordAt hv hin b hb
    have he : y.2.2.2.1 = .unchanged := by
      cases he : y.2.2.2.1 with
      | unchanged => rfl
      | shift k => exact (hNotShift ⟨k,he⟩).elim
      | clear k => exact (hNotClear ⟨k,he⟩).elim
    refine ⟨z,hMark y hyF hb t ht,?_⟩
    exact (y.transportKey_eq_ofRecord hv hin b hb).trans
      (congrArg₂ (fun u e ↦ TransportKey.ofRecord b z u e (e.oldNomination y.1.source)) hUnit he)
  change (∑ x ∈ F, law x) ≤ _
  rw [hE,hSum]
  refine (add_le_add (add_le_add hShift hClear) hUnchanged).trans_eq ?_
  rw [← add_smul,← add_smul,← mul_add,← mul_add]
  rfl

end Lorentz.Transport.ContactSourceLane
