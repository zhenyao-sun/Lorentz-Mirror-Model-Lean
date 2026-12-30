module

public import Lorentz.Transport.ContactMarkCatalog
public import Lorentz.Transport.ContactMarkedLaw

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
local notation "Mark" => ContactMark cut (energyRadius n j) v
local notation "geo" => energyGeometry q hq n input.anchor j
local notation "Record" b => OutputContactRecord input b

/-- The common rounded unit of either kind of physical mark. -/
def contactMarkUnit (mark : Mark) : Fin 256 :=
  match mark with
  | .inl (unit,_) => unit
  | .inr (_,z) => z.2.1

theorem lane_unit_eq_contactMarkUnit (x : Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (mark : Mark) (hm : x.ReadsContactMark hv hin mark) : x.2.1 = contactMarkUnit mark := by
  rcases mark with ⟨unit,y⟩ | ⟨rev,z⟩
  · exact hm.1
  · exact congrArg (fun z : ContactDepthMark (energyRadius n j) v ↦ z.2.1) hm

/-- Every physical mark has its own actual finite tagged inverse pool,
restricting to the original diameter bin. -/
noncomputable def contactMarkPool (b : Atom) (code : Dart ↪ ℕ) (mark : Mark) : Finset (Record b) :=
  let pool := match mark with
    | .inl (_,y) => restoredHeadPool code cut (energyRadius n j) v y.val (admissibleRestoredContact b)
    | .inr (_,z) => restoredOrientedStubPool code cut (energyRadius n j) v z.1 z.2.1 z.2.2.1.val z.2.2.2
        (admissibleRestoredContact b)
  pool.filter fun p ↦ circuitInBin (circuitTrace p.1.old p.2) v

theorem contactMarkPool_admissible (b : Atom) (code : Dart ↪ ℕ) (mark : Mark) (z : Record b)
    (hz : z ∈ contactMarkPool b code mark) :
    admissibleRestoredContact b z.1 ∧ circuitInBin (circuitTrace z.1.old z.2) v := by
  obtain ⟨hP,hBin⟩ := Finset.mem_filter.mp hz
  refine ⟨?_,hBin⟩
  rcases mark with ⟨unit,y⟩ | ⟨rev,depth⟩
  · exact ((mem_restoredTagPool code cut _ _ z.1 z.2).mp hP).2.1
  · exact ((mem_restoredTagPool code cut _ _ z.1 z.2).mp hP).2.1

theorem contactMarkPool_card_le (b : Atom) (code : Dart ↪ ℕ) (mark : Mark) (hv : 530 ≤ v) :
    (contactMarkPool b code mark).card ≤ orientedHeadMultiplicity + 8 := by
  apply (Finset.card_filter_le _ _).trans
  rcases mark with ⟨unit,y⟩ | ⟨rev,z⟩
  · exact (restoredHeadPool_card_le code cut (energyRadius n j) v hv y.val _).trans (Nat.le_add_right _ _)
  · exact (restoredOrientedStubPool_card_le code cut (energyRadius n j) v z.1 z.2.1 z.2.2.1.val z.2.2.2 _).trans
      (Nat.le_add_left _ _)

set_option maxHeartbeats 750000 in
/-- The actual orientation registrations read exactly the inverse pool
of the mark scored by this lane. -/
theorem inverseRecordAt_mem_contactMarkPool (x : Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (b : Atom) (hb : x.outputAtom hv hin = b) (s : ℝ) (count : ℕ) (small : Bool)
    (mark : Mark) (hm : x.ReadsContactMark hv hin mark)
    (t : I ⊕ I → ℝ) (ht : t ∈ x.sourceEvent hv s count small) :
    x.inverseRecordAt hv hin b hb ∈ contactMarkPool b code mark := by
  subst b
  apply Finset.mem_filter.mpr
  refine ⟨?_,x.1.circuitInBin⟩
  rcases mark with ⟨unit,y⟩ | ⟨rev,z⟩
  · exact x.inverseRecord_mem_headPool_of_mark hv hin s count small t ht y.val hm.2
  · change x.contactDepthMark hv hin rev = z at hm
    subst z
    exact x.inverseRecord_mem_stubPool hv hin s count small t ht rev

/-- All lanes with the specified completed atom and physical score
mark. This is a finite discrete filter, independent of the clocks. -/
noncomputable def contactMarkLanes (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (b : Atom) (mark : Mark) : Finset Lane :=
  Finset.univ.filter fun x ↦ x.outputAtom hv hin = b ∧ x.ReadsContactMark hv hin mark

set_option maxHeartbeats 750000 in
/-- The actual marked score can be summed through the recovered
physical inverse without a factor for the number of clock branches. -/
theorem chosenMarkedScores_le_atoms (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (s : ℝ) (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j) (count : ℕ)
    (b : Atom) (mark : Mark) (B : Bool → ℕ) (hweak : 0 < (geo).weak)
    (hTile : ∀ i y, b.nomination i = some y → dist (chosenContactCenter input i) y.toPoint ≤ mesh q hq n j)
    (hCap : ∀ ω i, (∑ y ∈ (input.tile i).sites, (input.tile i).siteMass q input.mass ω y) ≤ 1/2)
    (hCert : ∀ (x : Lane) (t : I ⊕ I → ℝ), (∀ i, 0 ≤ t (.inr i)) →
      t ∈ x.sourceEvent hv s count (smallInsertionBin q hq n j s v) → LaneEditCertificate x hv hin s t) :
    let small := smallInsertionBin q hq n j s v
    let score := contactMarkScore b s B hweak mark
    (∑ x ∈ contactMarkLanes (code := code) (hanchor := hanchor) hv hin b mark,
      ∫⁻ t in b.clockFiber (startTime q hq n j), score t ∂x.transportedClockLaw hv s count small) ≤
      ((orientedHeadMultiplicity + 8 : ℕ) : ℝ≥0∞) * contactClockComparison q *
      insertionAtomWeight input.exterior input.tile q input.mass b.retained b.field b.nomination *
        ∫⁻ t in b.clockFiber (startTime q hq n j), score t ∂clockLaw I := by
  classical
  intro small score
  let F := contactMarkLanes (code := code) (hanchor := hanchor) hv hin b mark
  let R := contactMarkPool b code mark
  let E := b.clockFiber (startTime q hq n j)
  let law (x : Lane) := x.transportedClockLaw hv s count small
  have hL (x : Lane) (hx : x ∈ F) : x.outputAtom hv hin = b ∧ x.ReadsContactMark hv hin mark :=
    (Finset.mem_filter.mp hx).2
  have hDom := markedTransportedClockLaw_le F hv hin s hs hM count b (contactMarkUnit mark) R
    (orientedHeadMultiplicity + 8) (contactMarkPool_card_le b code mark hv)
    (contactMarkPool_admissible b code mark)
    (fun x hx ↦ ⟨(hL x hx).1,lane_unit_eq_contactMarkUnit x hv hin mark (hL x hx).2⟩)
    (fun x hx hb t ht ↦ inverseRecordAt_mem_contactMarkPool x hv hin b hb s count small mark (hL x hx).2 t ht)
    hTile hCap (fun x _ ↦ hCert x)
  have hE : MeasurableSet E := b.measurableSet_clockFiber _
  have hRestrict : (∑ x ∈ F, law x).restrict E = ∑ x ∈ F, (law x).restrict E := by
    apply Measure.ext
    intro A hA
    rw [Measure.restrict_apply hA,Measure.finsetSum_apply,Measure.finsetSum_apply]
    exact Finset.sum_congr rfl (fun _ _ ↦ (Measure.restrict_apply hA).symm)
  change (∑ x ∈ F, ∫⁻ t in E, score t ∂law x) ≤ _
  rw [← lintegral_finsetSum_measure,← hRestrict]
  exact restricted_lintegral_le_weighted_clock (clockLaw I) E score _ _ hDom

end Lorentz.Transport.ContactSourceLane
