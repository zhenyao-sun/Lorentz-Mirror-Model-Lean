import LorentzMirror.Escape.RootLate.InactiveReportRelease
import LorentzMirror.Escape.RootLate.GoodExteriorReports
import LorentzMirror.Escape.Retention.FairPhysicalExposure

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d B : ℕ}

theorem active_same_box_matchings {region : Finset (Site d)} {ω ξ : Environment d}
    (he : ∀ z ∈ region, ω z = ξ z) (s : State d) :
    Active ω (keptBonds region ∅) s ↔ Active ξ (keptBonds region ∅) s := by
  have hf := keptBonds_finite region (∅ : Set (PhysicalBond d))
  have transfer {u v : Environment d} (huv : ∀ z ∈ region, u z = v z)
      (hu : ¬ Active u (keptBonds region ∅) s) : ¬ Active v (keptBonds region ∅) s := by
    obtain ⟨n,hpos,hreturn,hkeep⟩ := (inactive_iff_internal_circuit u hf s).mp hu
    have hp (k : ℕ) (hk : k ≤ n) : stateAt u s k = stateAt v s k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have ha := (physicalBond_mem_keptBonds.mp (hkeep k (by omega))).2.2
        rw [stateAt_succ,stateAt_succ,← ih (by omega)]
        exact Prod.ext rfl (congrArg (fun m : Matching d => m (stateAt u s k).2.opposite) (huv _ ha))
    exact (inactive_iff_internal_circuit v hf s).mpr
      ⟨n,hpos,(hp n le_rfl).symm.trans hreturn,fun k hk => hp k hk.le ▸ hkeep k hk⟩
  exact ⟨fun h => by_contra (fun hn => transfer (fun z hz => (he z hz).symm) hn h),
    fun h => by_contra (fun hn => transfer he hn h)⟩

theorem rootInactiveReport_congr_box {region : Finset (Site d)} {η ξ : MarkedEnvironment d}
    (h : ∀ z ∈ region, η z = ξ z) :
    rootInactiveReport region η = rootInactiveReport region ξ := by
  apply Prod.ext
  · funext z
    exact congrArg Prod.fst (h z.val z.property)
  · funext a
    have ha := active_same_box_matchings (fun z hz => congrArg Prod.snd (h z hz))
      (a.1.val,a.2)
    exact if_congr ha rfl (congrArg (fun answer : MarkedSite d => some (answer.2 a.2))
      (h a.1.val a.1.property))

noncomputable def extendMarkedProfile (outer : Finset (Site d)) (w : MarkedProfile outer d) :
    MarkedEnvironment d := fun z => if hz : z ∈ outer then w ⟨z,hz⟩ else (false,Matching.straight d)

theorem extendMarkedProfile_matching (outer : Finset (Site d)) (w : MarkedProfile outer d) :
    matchingField (extendMarkedProfile outer w) = profileEnvironment outer w := by
  funext z
  by_cases h : z ∈ outer <;> simp [matchingField,extendMarkedProfile,profileEnvironment,h]

/-- The conditional good-exterior probability on an original inactive
report equals the probability on its fair-sign preimage. Thus lifting
to fair path orientations costs no mass even after fixing inactive
pairings. -/
theorem goodExterior_cond_fairInactiveReport
    (Q : LongRootBox d B) (outer : Finset (Site d)) (p κ : ℝ)
    (r : RootInactiveReport outer) :
    let outside := outer \ gridRegion Q.low Q.sign B
    let good := goodRootExteriorReports Q outer p κ
    let original := Coefficient.markedEnvironmentLaw d p
    let fair := fairProfileLaw outer (∅ : Set (PhysicalBond d)) p
    original[(fun η => outside.restrict (matchingField η)) ⁻¹' (good : Set _) |
        rootInactiveReport outer ⁻¹' {r}] =
      fair[(fun u : FairProfile outer ∅ => outside.restrict (profileEnvironment outer u.1)) ⁻¹' (good : Set _) |
        (fun u : FairProfile outer ∅ => rootInactiveReport outer (extendMarkedProfile outer u.1)) ⁻¹' {r}] := by
  intro outside good original fair
  let extend := extendMarkedProfile outer
  let X : Set (MarkedProfile outer d) :=
    (fun w => rootInactiveReport outer (extend w)) ⁻¹' {r}
  let Y : Set (MarkedProfile outer d) :=
    (fun w => outside.restrict (profileEnvironment outer w)) ⁻¹' (good : Set _)
  let read := fun η : MarkedEnvironment d => outer.restrict η
  let signs := (Sigma.fst : FairProfile outer ∅ → MarkedProfile outer d)
  have hX : MeasurableSet X := MeasurableSet.of_discrete
  have hY : MeasurableSet Y := MeasurableSet.of_discrete
  have he (η : MarkedEnvironment d) (z : Site d) (hz : z ∈ outer) : extend (read η) z = η z :=
    dif_pos hz
  have hr : rootInactiveReport outer ⁻¹' {r} = read ⁻¹' X := by
    ext η
    change (rootInactiveReport outer η = r ↔ rootInactiveReport outer (extend (read η)) = r)
    rw [rootInactiveReport_congr_box (he η)]
  have hg : (fun η => outside.restrict (matchingField η)) ⁻¹' (good : Set _) = read ⁻¹' Y := by
    ext η
    have h : outside.restrict (profileEnvironment outer (read η)) = outside.restrict (matchingField η) := by
      funext z
      rw [← extendMarkedProfile_matching outer]
      exact congrArg Prod.snd (he η z.val (Finset.mem_sdiff.mp z.property).1)
    change outside.restrict (matchingField η) ∈ (good : Set _) ↔
      outside.restrict (profileEnvironment outer (read η)) ∈ (good : Set _)
    rw [h]
  have hread : Measurable read := Finset.measurable_restrict _
  have hsign : Measurable signs := Measurable.of_discrete
  have hmap : original.map read = fair.map signs := by
    rw [fairProfileLaw_map_fst]
    exact markedEnvironmentLaw_map_profile p outer
  change original[_ | _] = fair[signs ⁻¹' Y | signs ⁻¹' X]
  rw [hr,hg,cond_apply (hread hX), cond_apply (hsign hX),← Set.preimage_inter,← Set.preimage_inter,
    ← Measure.map_apply hread hX,← Measure.map_apply hsign hX,
    ← Measure.map_apply hread (hX.inter hY),← Measure.map_apply hsign (hX.inter hY),hmap]

end LorentzMirror.Escape.RootLate
