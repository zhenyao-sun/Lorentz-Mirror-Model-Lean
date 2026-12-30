import LorentzMirror.Escape.RootLate.RetainedFairAveraging
import LorentzMirror.Escape.RootLate.InactiveReportRelease
import LorentzMirror.Escape.RootLate.ObservedPathRelease

namespace LorentzMirror.Retention

open LorentzMirror.Escape.RootLate LorentzMirror.Escape.Coefficient
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators ProbabilityTheory

variable {d : ℕ}

/-- If every positive fair completion slice for the designated
original reports spends at least half its mass on a specified
finite-profile event, the total original report mass is at most
twice the original event mass. -/
theorem originalWitnessMass_le_twice_of_fairSlices
    (outer : Finset (Site d)) (p : ℝ)
    (reports : Set (RootInactiveReport outer)) (event : Set (MarkedProfile outer d))
    (select : RootInactiveReport outer → Finset (↥outer × Port d)) :
    let μ := fairProfileLaw outer (∅ : Set (PhysicalBond d)) p
    (∀ (u : FairProfile outer ∅)
      (hW : Nonempty ((actualFairOrientation u).ActiveCompletions
        (readFairReveal outer select u).1.1 (knownFromFairReveal outer (readFairReveal outer select u))))
      (J : (actualFairOrientation u).InactiveCompletions
        (readFairReveal outer select u).1.1 (knownFromFairReveal outer (readFairReveal outer select u))),
      (readFairReveal outer select u).1 ∈ reports →
      let Z : Set (FairProfile outer ∅) := (actualFairOrientation u).inactiveSlice
        (readFairReveal outer select u).1.1 (knownFromFairReveal outer (readFairReveal outer select u)) hW J
      μ Z ≠ 0 → 1/2 ≤ μ[Sigma.fst ⁻¹' event | Z]) →
    LorentzMirror.Escape.Coefficient.markedEnvironmentLaw d p (rootInactiveReport outer ⁻¹' reports) ≤
      2*LorentzMirror.Escape.Coefficient.markedEnvironmentLaw d p (outer.restrict ⁻¹' event) := by
  intro μ hslice
  let ν := LorentzMirror.Escape.Coefficient.markedEnvironmentLaw d p
  let X := readFairReveal outer select
  let signs := (Sigma.fst : FairProfile outer ∅ → MarkedProfile outer d)
  let read : MarkedEnvironment d → MarkedProfile outer d := outer.restrict
  let Y := signs ⁻¹' event
  let S := (fun u : FairProfile outer ∅ => (X u).1) ⁻¹' reports
  let R := (fun z : MarkedProfile outer d => rootInactiveReport outer (extendMarkedProfile outer z)) ⁻¹' reports
  letI : MeasurableSpace (FairRevealTable outer) := ⊤
  haveI : DiscreteMeasurableSpace (FairRevealTable outer) := ⟨fun _ => trivial⟩
  haveI : IsProbabilityMeasure μ := fairProfileLaw_isProb outer p
  have hX : Measurable X := Measurable.of_discrete
  have hmap : ν.map read = μ.map signs := by
    rw [fairProfileLaw_map_fst]
    exact markedEnvironmentLaw_map_profile p outer
  have transport (E : Set (MarkedProfile outer d)) : μ (signs ⁻¹' E) = ν (read ⁻¹' E) := by
    rw [← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      ← Measure.map_apply outer.measurable_restrict MeasurableSet.of_discrete,hmap]
  have hS : S = signs ⁻¹' R := rfl
  have hR : read ⁻¹' R = rootInactiveReport outer ⁻¹' reports := by
    ext η
    change rootInactiveReport outer (extendMarkedProfile outer (read η)) ∈ reports ↔
      rootInactiveReport outer η ∈ reports
    rw [rootInactiveReport_congr_box (fun x hx =>
      show extendMarkedProfile outer (read η) x = η x from dite_eq_left hx)]
  rw [← show μ S = ν (rootInactiveReport outer ⁻¹' reports) by rw [hS,transport,hR],
    ← show μ Y = ν (read ⁻¹' event) from transport event]
  have hf (a : FairRevealTable outer) :
      μ (X ⁻¹' {a} ∩ S) ≤ 2*μ (X ⁻¹' {a} ∩ Y) := by
    let T := X ⁻¹' {a}
    have hmT : MeasurableSet T := hX (measurableSet_singleton _)
    by_cases ha : a.1 ∈ reports
    · have hsub : T ⊆ S := by
        intro u hu
        change (X u).1 ∈ reports
        rw [show X u = a from hu]
        exact ha
      change μ (T ∩ S) ≤ 2*μ (T ∩ Y)
      rw [Set.inter_eq_left.mpr hsub]
      by_cases ht : μ T = 0
      · rw [ht]
        exact bot_le
      · obtain ⟨u,hW,J,hu,hZ⟩ := exists_inactiveSlice_of_positive_fairReveal outer p select a ht
        have hreport : (X u).1 ∈ reports := (congrArg Prod.fst hu).symm ▸ ha
        have hmass := hslice u hW J hreport ((measure_congr hZ) ▸ ht)
        unfold ProbabilityTheory.cond at hmass
        rw [← measure_congr hZ,← Measure.restrict_congr_set hZ] at hmass
        change (1/2:ℝ≥0∞) ≤ μ[Y | T] at hmass
        have h' : (1/2:ℝ≥0∞)*μ T ≤ μ (T ∩ Y) := by
          rw [← cond_mul_eq_inter hmT]
          gcongr
        calc
          μ T = 2*((1/2:ℝ≥0∞)*μ T) := by
            rw [one_div,← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by simp),one_mul]
          _ ≤ 2*μ (T ∩ Y) := by gcongr
    · have hzero : T ∩ S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu => ha
        ((congrArg Prod.fst (show X u = a from hu.1)) ▸ hu.2)
      change μ (T ∩ S) ≤ 2*μ (T ∩ Y)
      simp [hzero]
  have hsum (D : Set (FairProfile outer ∅)) : μ D = ∑ a, μ (X ⁻¹' {a} ∩ D) := by
    conv_lhs => rw [← sum_meas_smul_cond_fiber hX μ]
    simp only [Measure.coe_finsetSum,Measure.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simp_rw [mul_comm (μ _),cond_mul_eq_inter (hX (measurableSet_singleton _))]
  rw [hsum S,hsum Y,Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => hf a

end LorentzMirror.Retention
