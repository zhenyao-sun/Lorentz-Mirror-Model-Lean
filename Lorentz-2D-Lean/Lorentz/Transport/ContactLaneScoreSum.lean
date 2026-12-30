module

public import Lorentz.Transport.ContactMarkMeasure

@[expose] public section

namespace Lorentz.Transport.ContactSourceLane

open Exposure Geometry MeasureTheory ScaleParameterBudget Network.PhysicalEnergy Filter
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
variable {input : EnergyInput q hq n j} {code : Dart ↪ ℕ} {v : ℕ} {hanchor : input.anchor = 0}

local notation "I" => Center q hq n j
local notation "Lane" => ContactSourceLane input code v hanchor
local notation "cut" => square input.anchor (energyRadius n j)
local notation "Atom" => InsertionLawAtom input.tile input.sites
local notation "Mark" => ContactMark cut (energyRadius n j) v
local notation "geo" => energyGeometry q hq n input.anchor j

set_option maxHeartbeats 850000 in
/-- Sum the actual two-output charges over their matched physical
marks, then apply the marked inverse bounds on each completed atom. -/
theorem chosenLaneScoreSum_le_contactMarks (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (s : ℝ) (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j) (count : ℕ)
    (B : Bool → ℕ) (hweak : 0 < (geo).weak)
    (hTile : ∀ (i : I) y, y ∈ (input.tile i).sites →
      dist (chosenContactCenter input i) y.toPoint ≤ mesh q hq n j)
    (hCap : ∀ ω i, (∑ y ∈ (input.tile i).sites, (input.tile i).siteMass q input.mass ω y) ≤ 1/2)
    (hCert : ∀ (x : Lane) (t : I ⊕ I → ℝ), (∀ i, 0 ≤ t (.inr i)) →
      t ∈ x.sourceEvent hv s count (smallInsertionBin q hq n j s v) → LaneEditCertificate x hv hin s t) :
    let small := smallInsertionBin q hq n j s v
    let S := startTime q hq n j
    let W (b : Atom) := insertionAtomWeight input.exterior input.tile q input.mass b.retained b.field b.nomination
    (∑ x : Lane, ∫⁻ t in (x.outputAtom hv hin).clockFiber S, x.completedLaneCharge hv hin s B hweak t
      ∂x.transportedClockLaw hv s count small) ≤
      ((orientedHeadMultiplicity + 8 : ℕ) : ℝ≥0∞) * contactClockComparison q *
        ∑ mark : Mark, ∑ b : Atom, W b *
          ∫⁻ t in b.clockFiber S, contactMarkScore b s B hweak mark t ∂clockLaw I := by
  classical
  intro small S W
  let law (x : Lane) := x.transportedClockLaw hv s count small
  let out (x : Lane) := x.outputAtom hv hin
  let read (b : Atom) (mark : Mark) := contactMarkScore b s B hweak mark
  let P (x : Lane) (mark : Mark) := x.ReadsContactMark hv hin mark
  let score (x : Lane) (mark : Mark) (t : I ⊕ I → ℝ) := if P x mark then read (out x) mark t else 0
  let cost (b : Atom) (mark : Mark) (x : Lane) := ∫⁻ t in b.clockFiber S, read b mark t ∂law x
  let κ₀ := ((orientedHeadMultiplicity + 8 : ℕ) : ℝ≥0∞) * contactClockComparison q
  have hLane (x : Lane) :
      (∫⁻ t in (out x).clockFiber S, x.completedLaneCharge hv hin s B hweak t ∂law x) =
        ∑ mark : Mark, if P x mark then cost (out x) mark x else 0 := by
    have he : ∀ᵐ t ∂law x, x.completedLaneCharge hv hin s B hweak t = ∑ mark : Mark, score x mark t :=
      (x.switchedSite_inactive_ae hv hin s hs hM count small (hCert x)).mono
        (fun t ht ↦ x.completedLaneCharge_eq_sum_contactMarks hv hin s B hweak t ht)
    rw [lintegral_congr_ae (ae_restrict_of_ae he)]
    have hMeas (mark : Mark) : Measurable (score x mark) := by
      by_cases hp : P x mark
      · simpa only [score,hp,ite_true] using measurable_contactMarkScore (out x) s hs hM B hweak mark
      · simp only [score,hp,ite_false]
        exact measurable_const
    rw [lintegral_finsetSum _ (fun mark _ ↦ hMeas mark)]
    apply Finset.sum_congr rfl
    intro mark _
    by_cases hp : P x mark <;> simp [score,hp,cost,read]
  have hGroup (mark : Mark) :
      (∑ x : Lane, if P x mark then cost (out x) mark x else 0) =
        ∑ b : Atom, ∑ x ∈ contactMarkLanes hv hin b mark, cost b mark x := by
    rw [← Finset.sum_filter]
    let F := (Finset.univ : Finset Lane).filter fun x ↦ P x mark
    change (∑ x ∈ F, cost (out x) mark x) = _
    rw [← Finset.sum_fiberwise_of_maps_to (fun x (_ : x ∈ F) ↦ Finset.mem_univ (out x))]
    apply Finset.sum_congr rfl
    intro b _
    have hF : F.filter (fun x ↦ out x = b) = contactMarkLanes hv hin b mark := by
      unfold F contactMarkLanes
      rw [Finset.filter_filter]
      exact Finset.filter_congr (fun _ _ ↦ and_comm)
    rw [← hF]
    apply Finset.sum_congr rfl
    intro x hx
    exact congrArg (fun a ↦ cost a mark x) (Finset.mem_filter.mp hx).2
  change (∑ x : Lane, ∫⁻ t in (out x).clockFiber S, x.completedLaneCharge hv hin s B hweak t ∂law x) ≤ _
  simp_rw [hLane]
  rw [Finset.sum_comm]
  simp_rw [hGroup]
  calc
    _ ≤ ∑ mark : Mark, ∑ b : Atom, κ₀ * W b * ∫⁻ t in b.clockFiber S, read b mark t ∂clockLaw I := by
      apply Finset.sum_le_sum fun mark _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
      apply chosenMarkedScores_le_atoms (code := code) (hanchor := hanchor) hv hin s hs hM count b mark B hweak _ hCap hCert
      intro i y hy
      obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp hy
      exact hTile i z.val z.property
    _ = _ := by
      simp only [mul_assoc,← Finset.mul_sum]
      unfold κ₀ read
      rw [mul_assoc]

end Lorentz.Transport.ContactSourceLane
