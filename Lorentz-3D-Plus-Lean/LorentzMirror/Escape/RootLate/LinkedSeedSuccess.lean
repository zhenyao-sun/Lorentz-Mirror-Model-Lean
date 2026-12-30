import LorentzMirror.Escape.RootLate.ActualSeedTape
import LorentzMirror.Escape.RootLate.EligibleSeed
import LorentzMirror.Escape.RootLate.LinkedIneligibleBudget

open MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d : ℕ} {region : Finset (Site d)}

/-- At an actually queried site, the full linked replay constrains the
latent state to its observed answer. Outside the old marked set that
answer is blank in a valid marked environment. -/
theorem linkedConstraints_blank_of_known (L : ExteriorLinks ↥region d) (start : GridState region)
    (η : MarkedEnvironment d) (hη : ValidMarks η) (N : ℕ) {z : Site d}
    (hz : z ∈ linkedSites L start (linkedAnswer L start η) N)
    (hm : z ∉ linkedKnownMarks L start η N) :
    linkedConstraints L start (linkedAnswer L start η) N z ⊆ blank d := by
  obtain ⟨n,hn,hquery⟩ := Finset.mem_biUnion.mp hz
  have hlt := Finset.mem_range.mp hn
  let ans := linkedAnswer L start η
  cases ha : linkedReplay L start ans n with
  | none =>
    change z ∈ ((linkedReplay L start ans n).map fun a => a.1.val).toFinset at hquery
    simp [ha] at hquery
  | some a =>
    change z ∈ ((linkedReplay L start ans n).map fun a => a.1.val).toFinset at hquery
    have hz' : a.1.val = z := by simpa [ha,eq_comm] using hquery
    have hb : linkedState L start η n = some a :=
      (linkedRecord_state_eq L start (linkedAnswer_record L start η N) n hlt.le).trans ha
    have hflag : (η a.1.val).1 = false := by
      apply Bool.eq_false_of_not_eq_true
      exact fun ht => hm ((mem_linkedKnownMarks_iff L start η N z).mpr ⟨n,hlt,a,hb,hz',hz' ▸ ht⟩)
    intro m hm'
    have he : m = ans n := hm' n hlt a ha hz'
    have hmatching := hη _ hflag
    rw [he]
    simpa [ans,linkedAnswer,hb,blank] using hflag

/-- Exact vector probabilities in an actual eligible linked-search
record and its selected flag. The atom bound averages over all allowed
lengths, under their successful mass. -/
theorem actualLinkedSeed_success {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1/3))
    (hd : 2 ≤ d) (L : ExteriorLinks ↥region d) (start a : GridState region)
    (η : MarkedEnvironment d) (hη : ValidMarks η) (N : ℕ)
    (ha : linkedState L start η N = some a) (hel : η ∈ linkedSeedEligible L start N)
    (axis : Fin d ≃ Fin d) (forward : Fin d → Bool)
    (hincoming : a.2.1 = axis ⟨d-1,by omega⟩) :
    let first : Fin d := ⟨0,by omega⟩
    let Z := insert 0 (linkedKnownMarks L start η N)
    let lines := linkedOldLinePairs L start η N
    let C := linkedDepartureCylinder L start (linkedAnswer L start η) N
    let allowed := actualSeedLengths axis a.1.val forward lines Z p
    (hbudget : 2*(lines.card+Z.card+1) ≤ seedScale p) →
    0 < (C.mass p) →
    let hlen (v : ∀ j, ↥(allowed j)) (j : Fin d) :=
      ((actualSeed_choice_bounds axis a.1.val forward lines Z hp hbudget j).2 _ (v j).property).1
    let W := fun v : ∀ j, ↥(allowed j) =>
      (successfulSeedRecord axis a.1.val forward a.2.opposite first (fun j => (v j).val) (hlen v) C).mass p /
        (Coefficient.markedEnvironmentLaw d p (C.event ∩ {η | (η a.1.val).1 = true})).toReal
    (2*(d:ℝ)-1)⁻¹ ^ (d+1) * (1/3)^d * Real.exp (-(8*d:ℝ)) ≤ ∑ v, W v ∧
    ∀ y, (∑ v, if seedEndpoint a.1.val axis forward (fun j => (v j).val) +
        (trialPort axis forward first).displacement = y then W v else 0) /
      (∑ v,W v) ≤ seedAtomConstant d * p^d := by
  intro first Z lines C allowed hbudget hpos hlen W
  have haxis : axis first ≠ a.2.1 := by
    rw [hincoming]
    intro he
    have hf := congrArg Fin.val (axis.injective he)
    dsimp [first] at hf
    omega
  obtain ⟨hx,hpar,hm⟩ := linkedSeedEligible_supplies_clearance L start a η N ha hel (axis first) haxis
  have hw := actualSeed_success axis a.1.val forward lines Z hp hd a.2.opposite hincoming
    C.sites C.report (fun _ => MeasurableSet.of_discrete) hpos hx
    (linkedOldLinePairs_cover L start η N) hpar hm
    (fun z hz hZ => linkedConstraints_blank_of_known L start η hη N hz
      (fun hh => hZ (Finset.mem_insert_of_mem hh))) hbudget
  have he (v : ∀ j, ↥(allowed j)) : W v =
      (Coefficient.markedEnvironmentLaw d p (C.event ∩
        trialEvent axis a.1.val forward a.2.opposite first (fun j => (v j).val) (hlen v))).toReal /
        (Coefficient.markedEnvironmentLaw d p (C.event ∩ {η | (η a.1.val).1 = true})).toReal := by
    dsimp [W,DepartureCylinder.mass]
    rw [successfulSeedRecord_event]
  simpa only [he,DepartureCylinder.event] using hw

/-- Both actual seed searches use this same opening budget. The
row bound uses the physical synchronized horizon, and the ineligible
count includes the virtual origin. -/
theorem linkedOpeningCaps (η : MarkedEnvironment d) (hη : ValidMarks η)
    (exterior : Environment d) (keep : Set (Site d))
    (start a : GridState region) (s : State d) (low high : ℤ) (B N markCap : ℕ)
    (hB : (B : ℤ) = high-low+1)
    (hregion : ∀ z, z ∈ region ↔ inCoordinateBox low high z)
    (hexterior : ∀ z ∉ region, exterior z = matchingField η z)
    (hstart : outState region start = nextIncoming (matchingField η) s 0)
    (ha : linkedState (physicalExteriorLinksWithin region exterior keep) start η N = some a)
    (hstop : ∀ k, 0 < k → k ≤ linkedPhysicalClock region η exterior keep start N →
      stateAt (matchingField η) s k ≠ s)
    (hmark : (linkedKnownMarks (physicalExteriorLinksWithin region exterior keep) start η N).card ≤ markCap)
    (Q : Finset ℕ) (hQ : Q ⊆ Finset.range N) :
    let L := physicalExteriorLinksWithin region exterior keep
    let U := N/B+5*d*markCap+3
    2*((linkedOldLinePairs L start η N).card+(insert 0 (linkedKnownMarks L start η N)).card+1) ≤
      2*(U+markCap+2) ∧
    (Q.filter fun j => η ∉ linkedSeedEligible L start j).card ≤
      (markCap+1+U*(U+(markCap+1)*d))*Fintype.card (Port d) := by
  intro L U
  have hu := linkedUsedRows_physical_budget region η hη exterior keep start a s low high B N hB
    hregion hexterior hstart ha hstop
  have hv : (insert 0 (linkedKnownMarks L start η N)).card ≤ markCap+1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hmark 1)
  have hu' : (linkedUsedRows L start η N).card ≤ U := by
    dsimp [U]
    exact hu.trans (by gcongr)
  constructor
  · have hl : (linkedOldLinePairs L start η N).card ≤ U := Finset.card_image_le.trans hu'
    exact Nat.mul_le_mul_left _ (by omega)
  · have hc := linkedIneligible_physical_count η hη exterior keep start a s N hexterior hstart ha hstop Q hQ
    exact hc.trans (by gcongr)

end LorentzMirror.Escape.RootLate
