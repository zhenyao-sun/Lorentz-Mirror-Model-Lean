import LorentzMirror.Escape.RootLate.RetainedFairAveraging
import LorentzMirror.Escape.RootLate.ObservedPathLocality

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention LorentzMirror.Escape.Coefficient
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

variable {d : ℕ}

theorem fairProfileLaw_isProb (outer : Finset (Site d)) (p : ℝ) :
    IsProbabilityMeasure (fairProfileLaw outer (∅ : Set (PhysicalBond d)) p) := by
  constructor
  have h := Measure.map_apply (μ := fairProfileLaw outer ∅ p)
    (show Measurable (Sigma.fst : FairProfile outer ∅ → MarkedProfile outer d) from Measurable.of_discrete)
    MeasurableSet.univ
  rw [fairProfileLaw_map_fst, Set.preimage_univ, measure_univ] at h
  exact h.symm

/-- A bad finite observation costs the sum of the failure to retain
and the uniform error on retained positive fair slices. This release
uses the actual finite matching marginal and all original report fibres. -/
theorem observedPathFailure_le_of_actualFairSlices (outer : Finset (Site d)) (p : ℝ)
    (observed : Finset (State d)) (k : ℕ)
    (retained : Finset (RootInactiveReport outer)) (δ ε : ℝ≥0∞)
    (hret : Coefficient.markedEnvironmentLaw d p
      (rootInactiveReport outer ⁻¹' (retained : Set _))ᶜ ≤ δ)
    (hslice : ∀ (u : FairProfile outer ∅)
      (hW : Nonempty ((actualFairOrientation u).ActiveCompletions
        (readFairReveal outer (fun _ => ∅) u).1.1
        (knownFromFairReveal outer (readFairReveal outer (fun _ => ∅) u))))
      (J : (actualFairOrientation u).InactiveCompletions
        (readFairReveal outer (fun _ => ∅) u).1.1
        (knownFromFairReveal outer (readFairReveal outer (fun _ => ∅) u))),
      (readFairReveal outer (fun _ => ∅) u).1 ∈ retained →
      let Z : Set (FairProfile outer ∅) := (actualFairOrientation u).inactiveSlice
        (readFairReveal outer (fun _ => ∅) u).1.1
        (knownFromFairReveal outer (readFairReveal outer (fun _ => ∅) u)) hW J
      fairProfileLaw outer ∅ p Z ≠ 0 →
      (fairProfileLaw outer ∅ p)[{v | ¬ ObservesPaths (profileEnvironment outer v.1)
        (keptBonds outer ∅) observed k} | Z] ≤ ε) :
    environmentLaw d p {ω | ¬ ObservesPaths ω (keptBonds outer ∅) observed k} ≤ δ + ε := by
  let μ := fairProfileLaw outer (∅ : Set (PhysicalBond d)) p
  let ν := Coefficient.markedEnvironmentLaw d p
  let Y₀ : Set (MarkedProfile outer d) := {v | ¬ ObservesPaths (profileEnvironment outer v)
    (keptBonds outer ∅) observed k}
  let R₀ : Set (MarkedProfile outer d) :=
    (fun w => rootInactiveReport outer (extendMarkedProfile outer w)) ⁻¹' (retained : Set _)
  let F := readFairReveal outer (fun _ => ∅)
  let signs := (Sigma.fst : FairProfile outer ∅ → MarkedProfile outer d)
  let read := fun η : MarkedEnvironment d => outer.restrict η
  let Y := signs ⁻¹' Y₀
  let R := signs ⁻¹' R₀
  letI : MeasurableSpace (FairRevealTable outer) := ⊤
  haveI : DiscreteMeasurableSpace (FairRevealTable outer) := ⟨fun _ => trivial⟩
  have hmF : Measurable F := Measurable.of_discrete
  have hsign : Measurable signs := Measurable.of_discrete
  have hread : Measurable read := Finset.measurable_restrict _
  haveI : IsProbabilityMeasure μ := fairProfileLaw_isProb outer p
  have hmap : ν.map read = μ.map signs := by
    rw [fairProfileLaw_map_fst]
    exact markedEnvironmentLaw_map_profile p outer
  have htransport (D : Set (MarkedProfile outer d)) : μ (signs ⁻¹' D) = ν (read ⁻¹' D) := by
    have hD : MeasurableSet D := MeasurableSet.of_discrete
    rw [← Measure.map_apply hsign hD, ← Measure.map_apply hread hD, hmap]
  have hR : μ Rᶜ ≤ δ := by
    change μ (signs ⁻¹' R₀ᶜ) ≤ δ
    rw [htransport]
    convert hret using 2
    ext η
    change ¬(rootInactiveReport outer (extendMarkedProfile outer (read η)) ∈ retained) ↔
      ¬(rootInactiveReport outer η ∈ retained)
    rw [rootInactiveReport_congr_box (fun z hz =>
      show extendMarkedProfile outer (read η) z = η z from dite_eq_left hz)]
  have hY : environmentLaw d p {ω | ¬ ObservesPaths ω (keptBonds outer ∅) observed k} = μ Y := by
    rw [← markedEnvironmentLaw_matching d p, htransport]
    let U : Set (Environment d) := {ω | ¬ ObservesPaths ω (keptBonds outer ∅) observed k}
    have hU : MeasurableSet U := by
      have he : U = (fun ω : Environment d => fun i : ↥outer => (false, ω i.val)) ⁻¹' Y₀ := by
        ext ω
        change ¬ ObservesPaths ω _ _ _ ↔ ¬ ObservesPaths _ _ _ _
        exact not_congr (observesPaths_same_box_matchings (fun z hz => by
          simp [profileEnvironment,hz]) observed k)
      rw [he]
      exact (Measurable.of_eval fun i => measurable_const.prodMk (measurable_pi_apply i.val))
        MeasurableSet.of_discrete
    have hm : Measurable (matchingField : MarkedEnvironment d → Environment d) :=
      Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
    change (ν.map matchingField) U = ν (read ⁻¹' Y₀)
    rw [Measure.map_apply hm hU]
    congr 1
    ext η
    exact not_congr (observesPaths_profile outer η observed k).symm
  have bound (a : FairRevealTable outer) : μ[Y ∩ R | F ⁻¹' {a}] ≤ ε := by
    let T := F ⁻¹' {a}
    change μ[Y ∩ R | T] ≤ ε
    have hmT : MeasurableSet T := hmF (measurableSet_singleton a)
    have readR (v : FairProfile outer ∅) (hv : v ∈ T) : v ∈ R ↔ a.1 ∈ retained := by
      change (F v).1 ∈ retained ↔ a.1 ∈ retained
      rw [show F v = a from hv]
    by_cases ht : μ T = 0
    · have hn : μ (T ∩ (Y ∩ R)) = 0 := measure_mono_null Set.inter_subset_left ht
      simp [cond_apply hmT, hn]
    by_cases hr : a.1 ∈ retained
    · have he : T ∩ (Y ∩ R) = T ∩ Y := by
        ext v
        constructor
        · exact fun h => ⟨h.1,h.2.1⟩
        · exact fun h => ⟨h.1,h.2,(readR v h.1).mpr hr⟩
      rw [cond_apply hmT, he, ← cond_apply hmT]
      obtain ⟨u,hW,J,hu,hZ⟩ := exists_inactiveSlice_of_positive_fairReveal outer p (fun _ => ∅) a ht
      unfold ProbabilityTheory.cond
      rw [measure_congr hZ, Measure.restrict_congr_set hZ]
      have hfu : F u = a := hu
      exact hslice u hW J (show (F u).1 ∈ retained by rw [hfu]; exact hr)
        ((measure_congr hZ) ▸ ht)
    · have he : T ∩ (Y ∩ R) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun v hv => hr ((readR v hv.1).mp hv.2.2))
      simp [cond_apply hmT,he]
  have hgood : μ (Y ∩ R) ≤ ε := by
    rw [← sum_meas_smul_cond_fiber hmF μ]
    simp only [Measure.coe_finsetSum,Measure.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    calc
      _ ≤ ∑ a, μ (F ⁻¹' {a}) * ε := Finset.sum_le_sum fun a _ =>
        mul_le_mul' le_rfl (bound a)
      _ = ε := by
        rw [← Finset.sum_mul, sum_measure_preimage_singleton (μ := μ) (f := F) Finset.univ
          (fun a _ => hmF (measurableSet_singleton a)), Finset.coe_univ, Set.preimage_univ,
          measure_univ, one_mul]
  rw [hY]
  calc
    μ Y ≤ μ (Rᶜ ∪ (Y ∩ R)) := measure_mono (by
      intro v hv
      by_cases hr : v ∈ R
      · exact Or.inr ⟨hv,hr⟩
      · exact Or.inl hr)
    _ ≤ μ Rᶜ + μ (Y ∩ R) := measure_union_le _ _
    _ ≤ δ + ε := add_le_add hR hgood

end LorentzMirror.Escape.RootLate
