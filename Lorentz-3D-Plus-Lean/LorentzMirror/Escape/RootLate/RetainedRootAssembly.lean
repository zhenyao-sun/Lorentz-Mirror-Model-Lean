import LorentzMirror.Escape.RootLate.FairInactiveReportTransfer
import LorentzMirror.Escape.RootLate.RetainedExteriorLateRoot

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

/-- The actual finite-box late return, with the private retained
forest providing the two outstanding probabilistic bounds on the
literal inactive and exterior reports. -/
theorem keptLateRoot_retainedReports_eventually (d : ℕ) (hd : 3 ≤ d) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ B : ℕ,
      (-Real.log p)^4 ≤ p*B → p*B ≤ 2*(-Real.log p)^4 →
      ∀ (Q : LongRootBox d B) (outer : Finset (Site d)),
      Q.root = root (by omega : 0 < d) → Q.lo = -Q.hi → Q.keep = (↑outer : Set (Site d)) →
      ∀ (retainedReports : Finset (RootInactiveReport outer)) (δ : ℝ≥0∞),
      let μ := Coefficient.markedEnvironmentLaw d p
      let retained := rootInactiveReport outer ⁻¹' (retainedReports : Set _)
      let outside := outer \ gridRegion Q.low Q.sign B
      let good := goodRootExteriorReports Q outer p κ
      let F := (fun η => outside.restrict (matchingField η)) ⁻¹' (good : Set _)
      μ retainedᶜ ≤ δ →
      (∀ r ∈ retainedReports, μ (rootInactiveReport outer ⁻¹' {r}) ≠ 0 →
        (1/2 : ℝ≥0∞) ≤ μ[F | rootInactiveReport outer ⁻¹' {r}]) →
      μ (keptLateRoot Q.root (↑outer) p) ≤ δ+2*ENNReal.ofReal (C*(-Real.log p)^64*p^2) := by
  obtain ⟨C,hC,hex⟩ := fixedRetainedExteriorLateRoot_eventually d hd κ hκ
  refine ⟨C,hC,?_⟩
  have hlog : Tendsto (fun p : ℝ => -Real.log p) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    hlog.eventually (eventually_ge_atTop (4:ℝ)),hex] with p hp hp1 hH hbound
  intro B hB hB' Q outer hroot hcenter hkeep retainedReports δ μ retained outside good F hnon hhalf
  have hp' : p ∈ Set.Ioc (0:ℝ) 1 := ⟨hp,hp1.2.le⟩
  have hm : MeasurableSet F :=
    (outside.measurable_restrict.comp
      (Measurable.of_eval fun x => measurable_snd.comp (measurable_pi_apply x)))
      good.finite_toSet.measurableSet
  have hcomparison := keptLateRoot_release_inactiveReports outer Q.root p retainedReports F hm hhalf
  apply keptLateRoot_measure_le_of_good_reports Q.root (↑outer) p outside good retained δ
    (ENNReal.ofReal (C*(-Real.log p)^64*p^2)) hnon hcomparison
  intro report hr
  obtain ⟨v,arms,hkill,hground⟩ := (Finset.mem_filter.mp hr).2
  let sign := Function.update Q.sign v.1 v.2
  let Q' := (Q.withExterior (exteriorReportField outside report)).reorient sign
  have hreg : gridRegion Q'.low Q'.sign B = gridRegion Q.low Q.sign B :=
    gridRegion_orientation_eq Q.low sign Q.sign B
  have hc : Q'.lo = -Q'.hi := hcenter
  have hrad := rootCutoff_fits_centeredCell Q' hp' hH hB hc
  have hkill' : ∀ u ∈ arms, (gridExteriorLinks Q'.low Q'.sign Q'.exterior Q'.keep).move
      (rowPoint Q'.positive v.1
        ((routedPhysicalGrid Q'.positive Q'.low Q'.sign Q'.exterior Q'.keep Q'.keepsInterior).order v.1)
        u ⟨B-1,by have := Q'.positive; omega⟩,
        ((routedPhysicalGrid Q'.positive Q'.low Q'.sign Q'.exterior Q'.keep Q'.keepsInterior).port v.1).opposite)
          = none := hkill
  refine ⟨Q',rfl,hkeep,?_,?_,?_,hbound B hB hB' Q' hroot hrad v.1 arms hkill' hground⟩
  · rw [hreg]
    exact Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hy).2 hx
  · intro z hz
    rw [hreg]
    by_cases hi : z ∈ gridRegion Q.low Q.sign B
    · exact Or.inl hi
    · refine Or.inr (Finset.mem_sdiff.mpr ⟨?_,hi⟩)
      change z ∈ Q.keep at hz
      rw [hkeep] at hz
      exact hz
  · intro z
    change exteriorReportField outside report z.val = report z
    exact dif_pos z.property

end LorentzMirror.Escape.RootLate
