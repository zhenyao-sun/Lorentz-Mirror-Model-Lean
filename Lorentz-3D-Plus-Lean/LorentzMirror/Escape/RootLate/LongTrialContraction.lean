import LorentzMirror.Escape.RootLate.SelectedLongSeed
import LorentzMirror.Escape.RootLate.LongSeedScale

open MeasureTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Condition on the selected flag exactly once. Losing at most half of
the successful mass still yields a strict contraction on the entire
flagged cylinder. -/
theorem trial_and_continuation_contraction (μ : Measure Ω) [IsFiniteMeasure μ]
    (flagged success survivors : Set Ω) (hflag : MeasurableSet flagged)
    (hS : MeasurableSet success) {c : ℝ} (hc : c ∈ Set.Icc 0 1)
    (hTrial : μ (flagged \ success) ≤ μ flagged * ENNReal.ofReal (1-c))
    (hSurvive : (μ survivors).toReal ≤ (μ (flagged ∩ success)).toReal/2) :
    μ ((flagged \ success) ∪ survivors) ≤ μ flagged * ENNReal.ofReal (1-c/2) := by
  have he : (flagged \ success) ∪ (flagged ∩ success) = flagged := by ext x; simp
  have hd : Disjoint (flagged \ success) (flagged ∩ success) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
  have hsum : μ (flagged \ success) + μ (flagged ∩ success) = μ flagged := by
    rw [← measure_union hd (hflag.inter hS),he]
  have hsum' := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hsum'
  have hT := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.mul_ne_top
    (measure_ne_top _ _) ENNReal.ofReal_ne_top)).mpr hTrial
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hc.2)] at hT
  refine (measure_union_le _ _).trans ?_
  apply (ENNReal.toReal_le_toReal
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩)
    (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)).mp
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith [hc.2] : 0 ≤ 1-c/2)]
  nlinarith only [hsum',hT,hSurvive]

variable {d B : ℕ} {region : Finset (Site d)}

theorem linkedTrialFamily_measurable (hd : 2 ≤ d) (L : ExteriorLinks ↥region d)
    (start a : GridState region) (η : MarkedEnvironment d) (N : ℕ) (lo hi : ℤ) (p : ℝ) :
    MeasurableSet (linkedTrialFamily hd L start a η N lo hi p) := by
  classical
  let axis := Equiv.swap (⟨d-1,by omega⟩ : Fin d) a.2.1
  let forward := fartherAxisSigns axis lo hi a.1.val
  let allowed := actualSeedLengths axis a.1.val forward (linkedOldLinePairs L start η N)
    (insert 0 (linkedKnownMarks L start η N)) p
  let I := {l : Fin d → ℕ // (∀ j, l j ∈ allowed j) ∧ ∀ j, 0 < l j}
  let first : Fin d := ⟨0,by omega⟩
  have h : linkedTrialFamily hd L start a η N lo hi p = ⋃ i : I,
      trialEvent axis a.1.val forward a.2.opposite first i.val i.property.2 := by
    ext ξ
    constructor
    · rintro ⟨len,hl,hpos,hξ⟩
      exact Set.mem_iUnion.mpr ⟨⟨len,hl,hpos⟩,hξ⟩
    · intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact ⟨i.val,i.property.1,i.property.2,hi⟩
  rw [h]
  exact MeasurableSet.iUnion fun i => measurableSet_trialEvent axis a.1.val forward a.2.opposite
    first i.val i.property.2

theorem linkedLongTrial_failure_le
    (hd : 2 ≤ d) (hB : 0 < B)
    (low : Site d) (sign : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low sign B, z ∈ keep)
    (j : Fin d) (arms : Finset (Row hB j))
    (hkill : ∀ r ∈ arms, (gridExteriorLinks low sign ω keep).move
      (rowPoint hB j ((routedPhysicalGrid hB low sign ω keep hkeep).order j) r ⟨B-1,by omega⟩,
        ((routedPhysicalGrid hB low sign ω keep hkeep).port j).opposite) = none)
    {p α κ H : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1/3)) (hα : 0 < α) (hκ : 0 < κ)
    (hH : 1024*rootResolventConstant d κ+2 ≤ H)
    (hm : 1 ≤ p*B) (hm' : p*B ≤ 2*H^4) (hcoverage : κ/(p*B) ≤ α)
    (hground : α * Fintype.card (Grid d B) ≤ (RoutedRows.groundSites hB j arms).card)
    (start a : GridState (gridRegion low sign B)) (η : MarkedEnvironment d)
    (hη : ValidMarks η) (N : ℕ) (lo hi : ℤ)
    (hregion : ∀ z, z ∈ gridRegion low sign B ↔ inCoordinateBox lo hi z)
    (hwidth : 6*((2*seedScale p+1:ℕ):ℤ) ≤ hi-lo)
    (cap turnCap repeatCap rowsCap : ℕ) (hcap : cap+1 < B) (hroomCap : 3*(cap:ℤ) ≤ hi-lo) :
    let L := physicalExteriorLinksWithin (gridRegion low sign B) ω keep
    let U := rowsCap+(2+d)*turnCap+2
    let n := ⌈H^14/p⌉₊
    let S := seedAtomConstant d
    let Pre := linkedDepartureCylinder L start (linkedAnswer L start η) N
    let flagged := Pre.event ∩ {ξ | (ξ a.1.val).1 = true}
    let μ := Coefficient.markedEnvironmentLaw d p
    linkedState L start η N = some a → η ∈ linkedSeedEligible L start N →
    2*((linkedOldLinePairs L start η N).card+(insert 0 (linkedKnownMarks L start η N)).card+1)
      ≤ seedScale p →
    (linkedUsedRows L start η N).card+((linkedKnownMarks L start η N).card+d+1)*d ≤ rowsCap →
    U*U*Fintype.card (Port d)+1 ≤ repeatCap →
    ((1/2:ℝ)^⌊H⌋₊ * (Real.sqrt (S*(2*d)) * 2^d * H^(4*d)) +
        ((n:ℝ)+1)*(1-p/2)^(cap+1)+(1+p)^n/(2:ℝ)^(turnCap+1) +
        6*((turnCap:ℝ)+1)*(U:ℝ)*p+2*p*repeatCap+
        n*((2*d)*B^(d-1)*Fintype.card (Port d) : ℕ)*S*p^(d+1)) ≤ 1/2 →
    μ ((flagged \ linkedTrialFamily hd L start a η N lo hi p) ∪
        linkedSuccessfulSurvivor hd L start a η N lo hi p n) ≤
      μ flagged * ENNReal.ofReal (1-seedSuccessFloor d/2) := by
  intro L U n S Pre flagged μ ha hel hb hrows hrepeat hhalf
  have hflag : MeasurableSet flagged := by
    apply Pre.measurableSet_event.inter
    change MeasurableSet ((fun ξ : MarkedEnvironment d => ξ a.1.val) ⁻¹'
      {u : MarkedSite d | u.1 = true})
    exact measurable_pi_apply _ MeasurableSet.of_discrete
  have hS' := linkedTrialFamily_measurable hd L start a η N lo hi p
  apply trial_and_continuation_contraction μ flagged _ _ hflag hS'
    ⟨(seedSuccessFloor_bounds hd).1.le,(seedSuccessFloor_bounds hd).2⟩
  · exact linkedTrialFamily_failure_le hp hd L start a η hη N lo hi ha hel hb
  · have h := linkedSuccessfulSurvivor_le hd hB low sign ω keep hkeep j arms hkill hp hα hκ
      hH hm hm' hcoverage hground start a η hη N lo hi hregion hwidth cap turnCap repeatCap rowsCap
      hcap hroomCap ha hel hb hrows hrepeat
    exact h.trans ((mul_le_mul_of_nonneg_left hhalf ENNReal.toReal_nonneg).trans_eq (by ring))

end LorentzMirror.Escape.RootLate
