import LorentzMirror.Escape.RootLate.SelectedSeedLift
import LorentzMirror.Escape.RootLate.FarFaceSeed

open MeasureTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d : ℕ} {region : Finset (Site d)}

noncomputable def seedSuccessFloor (d : ℕ) : ℝ :=
  (2*(d:ℝ)-1)⁻¹ ^ (d+1) * (1/3)^d * Real.exp (-(8*d:ℝ))

theorem seedSuccessFloor_bounds (hd : 2 ≤ d) : seedSuccessFloor d ∈ Set.Ioc (0 : ℝ) 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold seedSuccessFloor
  have hi : 0 < (2*(d:ℝ)-1)⁻¹ := inv_pos.mpr (by linarith)
  have hil : (2*(d:ℝ)-1)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr (by linarith)
  have he : Real.exp (-(8*d:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨by positivity,?_⟩
  have hu : (2*(d:ℝ)-1)⁻¹ ^ (d+1) ≤ 1 := pow_le_one₀ hi.le hil
  have hv : (1/3:ℝ)^d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact mul_le_one₀ (mul_le_one₀ hu (by positivity) hv) (Real.exp_nonneg _) he

/-- The literal trial family fixed by the linked arrival and its opening
row and mark record. The last axis is the incoming axis. The directions
point to the farther faces of the surrounding cube. -/
noncomputable def linkedTrialFamily (hd : 2 ≤ d) (L : ExteriorLinks ↥region d)
    (start a : GridState region) (η : MarkedEnvironment d) (N : ℕ)
    (low high : ℤ) (p : ℝ) : Set (MarkedEnvironment d) :=
  let axis := Equiv.swap (⟨d-1,by omega⟩ : Fin d) a.2.1
  let forward := fartherAxisSigns axis low high a.1.val
  let allowed := actualSeedLengths axis a.1.val forward (linkedOldLinePairs L start η N)
    (insert 0 (linkedKnownMarks L start η N)) p
  {ξ | ∃ len : Fin d → ℕ, (∀ j, len j ∈ allowed j) ∧
    ∃ hlen : ∀ j, 0 < len j, ξ ∈ trialEvent axis a.1.val forward a.2.opposite ⟨0,by omega⟩ len hlen}

/-- A single realized eligible cylinder loses at most a fixed
fraction of its already selected flag mass to trial failure. -/
theorem linkedTrialFamily_failure_le {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1/3))
    (hd : 2 ≤ d) (L : ExteriorLinks ↥region d) (start a : GridState region)
    (η : MarkedEnvironment d) (hη : ValidMarks η) (N : ℕ) (low high : ℤ)
    (ha : linkedState L start η N = some a) (hel : η ∈ linkedSeedEligible L start N)
    (hbudget : 2*((linkedOldLinePairs L start η N).card+
      (insert 0 (linkedKnownMarks L start η N)).card+1) ≤ seedScale p) :
    let C := linkedDepartureCylinder L start (linkedAnswer L start η) N
    let flagged := C.event ∩ {ξ | (ξ a.1.val).1 = true}
    let μ := Coefficient.markedEnvironmentLaw d p
    μ (flagged \ linkedTrialFamily hd L start a η N low high p) ≤
      μ flagged * ENNReal.ofReal (1-seedSuccessFloor d) := by
  intro C flagged μ
  let axis := Equiv.swap (⟨d-1,by omega⟩ : Fin d) a.2.1
  let forward := fartherAxisSigns axis low high a.1.val
  let allowed := actualSeedLengths axis a.1.val forward (linkedOldLinePairs L start η N)
    (insert 0 (linkedKnownMarks L start η N)) p
  let first : Fin d := ⟨0,by omega⟩
  let hlen (j : Fin d) (k : ℕ) (hk : k ∈ allowed j) : 0 < k :=
    ((actualSeed_choice_bounds axis a.1.val forward _ _ hp hbudget j).2 k hk).1
  let E := fun v : ∀ j, ↥(allowed j) =>
    trialEvent axis a.1.val forward a.2.opposite first (fun j => (v j).val) (fun j => hlen j _ (v j).property)
  have hE : linkedTrialFamily hd L start a η N low high p = ⋃ v, E v := by
    ext ξ
    constructor
    · rintro ⟨len,hm,hl,hξ⟩
      exact Set.mem_iUnion.mpr ⟨fun j => ⟨len j,hm j⟩,hξ⟩
    · intro hξ
      obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hξ
      exact ⟨fun j => (v j).val,fun j => (v j).property,fun j => hlen j _ (v j).property,hv⟩
  have hflag : MeasurableSet flagged := by
    apply C.measurableSet_event.inter
    change MeasurableSet ((fun ξ : MarkedEnvironment d => ξ a.1.val) ⁻¹'
      {u : MarkedSite d | u.1 = true})
    exact measurable_pi_apply _ MeasurableSet.of_discrete
  have hEt (v : ∀ j, ↥(allowed j)) : E v ⊆ {ξ | (ξ a.1.val).1 = true} :=
    fun _ hξ => hξ.1.1
  have hEm (v : ∀ j, ↥(allowed j)) : MeasurableSet (E v) :=
    measurableSet_trialEvent axis a.1.val forward a.2.opposite first _ _
  by_cases hz : μ flagged = 0
  · simpa [hz] using measure_mono (μ := μ)
      (Set.diff_subset : flagged \ linkedTrialFamily hd L start a η N low high p ⊆ flagged)
  · have hpos : 0 < C.mass p := by
      unfold DepartureCylinder.mass
      exact ENNReal.toReal_pos (fun he => hz (le_antisymm
        ((measure_mono (μ := μ) (Set.inter_subset_left : flagged ⊆ C.event)).trans_eq he)
        zero_le)) (measure_ne_top _ _)
    have hB := (actualLinkedSeed_success hp hd L start a η hη N ha hel axis forward
      (by simp [axis]) hbudget hpos).1
    have htot : seedSuccessFloor d * (μ flagged).toReal ≤
        (μ (flagged ∩ linkedTrialFamily hd L start a η N low high p)).toReal := by
      have hreal : 0 < (μ flagged).toReal := ENNReal.toReal_pos hz (measure_ne_top _ _)
      rw [hE,Set.inter_iUnion]
      rw [seed_event_probability_sum axis a.1.val forward a.2.opposite first p allowed hlen flagged hflag]
      have hcover (v : ∀ j, ↥(allowed j)) : flagged ∩ E v = C.event ∩ E v := by
        ext ξ
        exact ⟨fun hξ => ⟨hξ.1.1,hξ.2⟩,fun hξ => ⟨⟨hξ.1,hEt v hξ.2⟩,hξ.2⟩⟩
      have hb' : seedSuccessFloor d ≤ ∑ v, (μ (flagged ∩ E v)).toReal / (μ flagged).toReal := by
        simp only [hcover]
        simp only [DepartureCylinder.mass,successfulSeedRecord_event] at hB
        exact hB
      rw [← Finset.sum_div] at hb'
      exact (le_div_iff₀ hreal).mp hb'
    have hsuccess : MeasurableSet (linkedTrialFamily hd L start a η N low high p) := by
      rw [hE]
      exact MeasurableSet.iUnion hEm
    have hsplit : μ flagged =
        μ (flagged ∩ linkedTrialFamily hd L start a η N low high p) +
        μ (flagged \ linkedTrialFamily hd L start a η N low high p) := by
      rw [← measure_union (Set.disjoint_left.mpr (fun _ h1 h2 => h2.2 h1.2))
        (hflag.diff hsuccess)]
      congr 1
      ext ξ
      simp
    have hsum := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hsum
    have hr : (μ (flagged \ linkedTrialFamily hd L start a η N low high p)).toReal ≤
        (μ flagged).toReal * (1-seedSuccessFloor d) := by nlinarith only [hsum,htot]
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.mul_ne_top
      (measure_ne_top _ _) ENNReal.ofReal_ne_top)).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr (seedSuccessFloor_bounds hd).2)]
    exact hr

/-- Trial success is defined using the actual opening tape of each
environment at the selected time. No data after the trial is used in
the choice of axes, directions, or admissible lengths. -/
noncomputable def linkedTrialSuccessAt (hd : 2 ≤ d) (L : ExteriorLinks ↥region d)
    (start : GridState region) (N : ℕ) (low high : ℤ) (p : ℝ) : Set (MarkedEnvironment d) :=
  {η | ∃ a, linkedState L start η N = some a ∧ η ∈ linkedTrialFamily hd L start a η N low high p}

theorem linkedTrialFamily_history_eq (hd : 2 ≤ d) (L : ExteriorLinks ↥region d)
    (start a : GridState region) (N : ℕ) (low high : ℤ) (p : ℝ) {η ξ : MarkedEnvironment d}
    (hh : linkedHistory L start η ξ N) :
    linkedTrialFamily hd L start a η N low high p = linkedTrialFamily hd L start a ξ N low high p := by
  unfold linkedTrialFamily linkedOldLinePairs
  rw [linkedUsedRows_history_eq L start hh,linkedKnownMarks_history_eq L start hh]

/-- A predictable set of selected eligible histories with the opening
row budget retains a uniform chance of trial success after its flag.
The exceptional invalid environments have measure zero. -/
theorem linkedSelectedTrial_failure_le {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1/3))
    (hd : 2 ≤ d) (L : ExteriorLinks ↥region d) (start : GridState region) (N : ℕ)
    (low high : ℤ) (candidate : Set (MarkedEnvironment d))
    (hc : linkedHistoryEvent L start N candidate)
    (hel : candidate ⊆ linkedSeedEligible L start N)
    (hbudget : ∀ η ∈ candidate, 2*((linkedOldLinePairs L start η N).card+
      (insert 0 (linkedKnownMarks L start η N)).card+1) ≤ seedScale p) :
    let μ := Coefficient.markedEnvironmentLaw d p
    let flagged := candidate ∩ linkedMarkAtNext L start N
    μ (flagged \ linkedTrialSuccessAt hd L start N low high p) ≤
      μ flagged * ENNReal.ofReal (1-seedSuccessFloor d) := by
  intro μ flagged
  apply linkedFlaggedRecord_lift L start N candidate _ hc p _
  intro η hη
  let K := linkedRecord L start (linkedAnswer L start η) N
  let A := K ∩ linkedMarkAtNext L start N
  change μ (A ∩ (linkedTrialSuccessAt hd L start N low high p)ᶜ) ≤
    μ A * ENNReal.ofReal (1-seedSuccessFloor d)
  by_cases hz : μ A = 0
  · rw [hz,zero_mul]
    exact (measure_mono Set.inter_subset_left).trans_eq hz
  · have hvalid : ∃ ξ ∈ A, ValidMarks ξ := by
      by_contra! h
      have hnull : μ {ξ | ¬ValidMarks ξ} = 0 := ae_iff.mp (validMarks_ae d p)
      exact hz (le_antisymm ((measure_mono (μ := μ) (show A ⊆ {ξ | ¬ValidMarks ξ} from h)).trans_eq
        hnull) zero_le)
    obtain ⟨ξ,hξ,hv⟩ := hvalid
    have hh := (linkedActualRecord_iff_history L start η ξ N).mp hξ.1
    have hcξ := (hc hh).mpr hη
    obtain ⟨a,ha,_,_,_,_⟩ := hel hcξ
    let C := linkedDepartureCylinder L start (linkedAnswer L start ξ) N
    have hK : K = C.event := by
      rw [linkedDepartureCylinder_event]
      ext ζ
      rw [linkedActualRecord_iff_history,linkedActualRecord_iff_history]
      exact ⟨fun h k hk => (h k hk).trans (hh k hk).symm,
        fun h k hk => (h k hk).trans (hh k hk)⟩
    have hstate (ζ : MarkedEnvironment d) (hζ : ζ ∈ K) : linkedState L start ζ N = some a := by
      have hζh := (linkedActualRecord_iff_history L start η ζ N).mp hζ
      exact (linkedState_history_eq L start
        (fun k hk => (hζh k hk).trans (hh k hk).symm) le_rfl).trans ha
    have hA : A = C.event ∩ {ζ | (ζ a.1.val).1 = true} := by
      ext ζ
      change (ζ ∈ K ∧ ζ ∈ linkedMarkAtNext L start N) ↔ _
      constructor
      · rintro ⟨hζ,b,hb,hflag⟩
        have he := Option.some.inj ((hstate ζ hζ).symm.trans hb)
        exact ⟨hK ▸ hζ,he.symm ▸ hflag⟩
      · intro hζ
        have hzK : ζ ∈ K := hK.symm ▸ hζ.1
        exact ⟨hzK,a,hstate ζ hzK,hζ.2⟩
    have hsub : A ∩ (linkedTrialSuccessAt hd L start N low high p)ᶜ ⊆
        A \ linkedTrialFamily hd L start a ξ N low high p := by
      intro ζ hζ
      refine ⟨hζ.1,?_⟩
      intro he
      apply hζ.2
      have hζh := (linkedActualRecord_iff_history L start η ζ N).mp hζ.1.1
      have hfamily := linkedTrialFamily_history_eq hd L start a N low high p
        (fun k hk => (hh k hk).trans (hζh k hk).symm)
      exact ⟨a,hstate ζ hζ.1.1,hfamily ▸ he⟩
    exact (measure_mono hsub).trans (by
      rw [hA]
      exact linkedTrialFamily_failure_le hp hd L start a ξ hv N low high ha (hel hcξ) (hbudget ξ hcξ))

end LorentzMirror.Escape.RootLate
