import LorentzMirror.Escape.RootLate.FrozenInactiveLate

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ}

local instance : MeasurableSpace (Option (Port d)) := ⊤

/-- Finite observed marks, activity and inactive pairings. A missing
partner denotes an active port. -/
abbrev RootInactiveReport (region : Finset (Site d)) :=
  (region → Bool) × (region × Port d → Option (Port d))

noncomputable def rootInactiveReport (region : Finset (Site d))
    (η : MarkedEnvironment d) : RootInactiveReport region :=
  (fun x => (η x.val).1,
    fun a => if Active (matchingField η) (keptBonds region ∅) (a.1.val,a.2)
      then none else some ((η a.1.val).2 a.2))

theorem sameInactiveReport_of_rootReport_eq {region : Finset (Site d)}
    {η ξ : MarkedEnvironment d} (h : rootInactiveReport region η = rootInactiveReport region ξ) :
    SameInactiveReport region (matchingField η) (matchingField ξ) := by
  have he (a : State d) (ha : a.1 ∈ region) :=
    congrFun (congrArg Prod.snd h) (⟨a.1,ha⟩,a.2)
  refine ⟨?_,?_⟩
  · intro a ha
    have hh := he a ha
    change (if Active (matchingField η) (keptBonds region ∅) a then none else some ((η a.1).2 a.2)) =
      (if Active (matchingField ξ) (keptBonds region ∅) a then none else some ((ξ a.1).2 a.2)) at hh
    split at hh <;> split at hh <;> simp_all
  · intro a ha hn
    have hh := he a ha
    change (if Active (matchingField η) (keptBonds region ∅) a then none else some ((η a.1).2 a.2)) =
      (if Active (matchingField ξ) (keptBonds region ∅) a then none else some ((ξ a.1).2 a.2)) at hh
    rw [if_neg hn] at hh
    split at hh
    · cases hh
    · exact Option.some.inj hh

private theorem measurable_active_on_marked {region : Finset (Site d)} (s : State d) :
    MeasurableSet {η : MarkedEnvironment d | Active (matchingField η) (keptBonds region ∅) s} := by
  have hm : Measurable (matchingField : MarkedEnvironment d → Environment d) :=
    Measurable.of_eval fun x => measurable_snd.comp (measurable_pi_apply x)
  have h (a : State d) (k : ℕ) :
      MeasurableSet {η : MarkedEnvironment d |
        physicalBond (stateAt (matchingField η) a k) ∉ keptBonds region ∅} := by
    let S := {q : State d | physicalBond q ∉ keptBonds region ∅}
    exact ((measurable_stateAt a k).comp hm) (Set.to_countable S).measurableSet
  have he : {η : MarkedEnvironment d | Active (matchingField η) (keptBonds region ∅) s} =
      (⋃ k, {η | physicalBond (stateAt (matchingField η) s k) ∉ keptBonds region ∅}) ∪
      (⋃ k, {η | physicalBond (stateAt (matchingField η) (reverseState s) k) ∉ keptBonds region ∅}) := by
    ext η
    simp [Active]
  rw [he]
  exact (MeasurableSet.iUnion (h s)).union (MeasurableSet.iUnion (h (reverseState s)))

theorem measurable_rootInactiveReport (region : Finset (Site d)) :
    Measurable (rootInactiveReport region) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun x => measurable_fst.comp (measurable_pi_apply x.val)
  · apply Measurable.of_eval
    intro a
    have hactive := measurable_active_on_marked (region := region) (a.1.val,a.2)
    have hm : Measurable (fun m : Matching d => some (m a.2)) := Measurable.of_discrete
    exact Measurable.ite hactive measurable_const
      (hm.comp (measurable_snd.comp (measurable_pi_apply a.1.val)))

/-- Release the actual marks/activity/inactive-partner conditioning.
Each retained report with positive mass must provide the half-mass
estimate for the good exterior event. The late circuit itself is
constant on these report atoms. -/
theorem keptLateRoot_release_inactiveReports
    (region : Finset (Site d)) (s : State d) (p : ℝ)
    (retainedReports : Finset (RootInactiveReport region)) (good : Set (MarkedEnvironment d))
    (hg : MeasurableSet good)
    (hhalf : ∀ r ∈ retainedReports, Coefficient.markedEnvironmentLaw d p
      (rootInactiveReport region ⁻¹' {r}) ≠ 0 →
      (1/2 : ℝ≥0∞) ≤ (Coefficient.markedEnvironmentLaw d p)[good | rootInactiveReport region ⁻¹' {r}]) :
    let μ := Coefficient.markedEnvironmentLaw d p
    let late := keptLateRoot s (↑region) p
    μ (late ∩ rootInactiveReport region ⁻¹' (retainedReports : Set _)) ≤ 2*μ (late ∩ good) := by
  intro μ late
  let R := rootInactiveReport region
  let hm := measurable_rootInactiveReport region
  let A (r : RootInactiveReport region) := R ⁻¹' ({r} : Set (RootInactiveReport region))
  have hconst (r : RootInactiveReport region) :
      late ∩ A r = ∅ ∨ late ∩ A r = A r := by
    by_cases h : (late ∩ A r).Nonempty
    · obtain ⟨η,hη,hηr⟩ := h
      refine Or.inr (Set.Subset.antisymm Set.inter_subset_right ?_)
      intro ξ hξ
      have hr : R η = R ξ := hηr.trans hξ.symm
      exact ⟨(keptLateRoot_inactiveReport (sameInactiveReport_of_rootReport_eq hr) s p).mp hη,hξ⟩
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp h)
  have hle (r : RootInactiveReport region) (hr : r ∈ retainedReports) :
      μ (late ∩ A r) ≤ 2*μ ((late ∩ good) ∩ A r) := by
    rcases hconst r with he | he
    · rw [he,measure_empty]
      exact zero_le
    by_cases hz : μ (A r) = 0
    · rw [he,hz]
      exact zero_le
    have ha : MeasurableSet (A r) := hm (measurableSet_singleton r)
    have hv := mul_le_mul' (hhalf r hr hz) (le_refl (μ (A r)))
    rw [cond_mul_eq_inter ha good μ] at hv
    have hgood : good ∩ A r = (late ∩ good) ∩ A r := by
      ext η
      constructor
      · rintro ⟨hg,hA⟩
        have hL : η ∈ late ∩ A r := he.symm ▸ hA
        exact ⟨⟨hL.1,hg⟩,hA⟩
      · rintro ⟨⟨_,hg⟩,hA⟩
        exact ⟨hg,hA⟩
    rw [he,← hgood]
    calc
      μ (A r) = 2*((1/2:ℝ≥0∞)*μ (A r)) := by
        rw [← mul_assoc,one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
      _ ≤ _ := by
        simpa only [Set.inter_comm good (A r)] using (mul_le_mul' (le_refl (2:ℝ≥0∞)) hv)
  have he (S : Set (MarkedEnvironment d)) :
      S ∩ R ⁻¹' (retainedReports : Set _) = ⋃ r ∈ retainedReports, S ∩ A r := by
    ext η
    simp only [Set.mem_inter_iff,Set.mem_preimage,Finset.mem_coe,Set.mem_iUnion,A,Set.mem_singleton_iff]
    exact ⟨fun ⟨h,hr⟩ => ⟨R η,hr,h,rfl⟩,fun ⟨r,hr,h,he⟩ => ⟨h,he.symm ▸ hr⟩⟩
  have hd (S : Set (MarkedEnvironment d)) : Pairwise (fun r t => Disjoint (S ∩ A r) (S ∩ A t)) := by
    intro r t hrt
    exact Set.disjoint_left.mpr fun η hη hη' => hrt (hη.2.symm.trans hη'.2)
  have hs (r : RootInactiveReport region) : MeasurableSet (A r) :=
    hm (measurableSet_singleton _)
  calc
    μ (late ∩ R ⁻¹' (retainedReports : Set _)) ≤ ∑ r ∈ retainedReports, μ (late ∩ A r) := by
      rw [he]
      exact measure_biUnion_finset_le _ _
    _ ≤ ∑ r ∈ retainedReports, 2*μ ((late ∩ good) ∩ A r) := Finset.sum_le_sum fun r hr => hle r hr
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      rw [← measure_biUnion_finset (fun _ _ _ _ h => hd _ h)
        (fun r _ => ((measurableSet_keptLateRoot s (↑region) p).inter hg).inter (hs r))]
      exact mul_le_mul' le_rfl (measure_mono (by
        intro η hη
        obtain ⟨r,hr⟩ := Set.mem_iUnion.mp hη
        exact (Set.mem_iUnion.mp hr).2.1))

end LorentzMirror.Escape.RootLate
