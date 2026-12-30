import LorentzMirror.Escape.RootLate.ExteriorLateTransfer
import LorentzMirror.Escape.RootLate.AllTimeDecomposition
import LorentzMirror.Escape.Retention.ExteriorReduction

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology ENNReal

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d B : ℕ}

theorem measurableSet_keptLateRoot (s : State d) (keep : Set (Site d)) (p : ℝ) :
    MeasurableSet (keptLateRoot s keep p) := by
  have hstate (n : ℕ) : Measurable (fun η : MarkedEnvironment d => stateAt (matchingField η) s n) :=
    (measurable_stateAt _ _).comp (Measurable.of_eval fun x => measurable_snd.comp (measurable_pi_apply x))
  have he : keptLateRoot s keep p =
      ⋃ n : {n : ℕ // cutoff p < n}, ((fun η => stateAt (matchingField η) s n.val) ⁻¹' {s}) ∩
        (⋂ j : {j : ℕ // 0 < j ∧ j < n.val}, ((fun η => stateAt (matchingField η) s j.val) ⁻¹' {s})ᶜ) ∩
        (⋂ j : Fin (n.val+1), (fun η => (stateAt (matchingField η) s j.val).1) ⁻¹' keep) := by
    ext η
    simp only [keptLateRoot,Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage,
      Set.mem_singleton_iff,Set.mem_iInter,Set.mem_compl_iff,Subtype.exists,Subtype.forall,
      Fin.forall_iff,Nat.lt_succ_iff]
    constructor
    · rintro ⟨n,hn,hr,hf,hk⟩
      exact ⟨n,hn,⟨hr,fun j hj => hf j hj.1 hj.2⟩,hk⟩
    · rintro ⟨n,hn,⟨hr,hf⟩,hk⟩
      exact ⟨n,hn,hr,fun j hj hjn => hf j ⟨hj,hjn⟩,hk⟩
  have hkeep : MeasurableSet {q : State d | q.1 ∈ keep} :=
    (Set.to_countable _).measurableSet
  have hloc (j : ℕ) : MeasurableSet ((fun η : MarkedEnvironment d =>
      (stateAt (matchingField η) s j).1) ⁻¹' keep) := (hstate j) hkeep
  have hhit (j : ℕ) : MeasurableSet ((fun η : MarkedEnvironment d =>
        stateAt (matchingField η) s j) ⁻¹' {s}) := (hstate j) (measurableSet_singleton s)
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  exact ((hhit n.val).inter (MeasurableSet.iInter fun j : {j : ℕ // 0 < j ∧ j < n.val} =>
    (hhit j.val).compl)).inter (MeasurableSet.iInter fun j : Fin (n.val+1) => hloc j.val)

/-- The nonretention cost and the conditional retained-arm comparison
are the only probabilistic inputs to this finite exterior reduction.
The fixed-exterior conditional probability is transferred using the
literal observed matching report. -/
theorem keptLateRoot_measure_le_of_good_reports (s : State d) (keep : Set (Site d))
    (p : ℝ) (outside : Finset (Site d)) (good : Finset (outside → Matching d))
    (retained : Set (MarkedEnvironment d)) (δ c : ℝ≥0∞)
    (hunretained : Coefficient.markedEnvironmentLaw d p retainedᶜ ≤ δ)
    (hcomparison : let μ := Coefficient.markedEnvironmentLaw d p
      μ (keptLateRoot s keep p ∩ retained) ≤
        2*μ (keptLateRoot s keep p ∩ (fun η => outside.restrict (matchingField η)) ⁻¹' (good : Set _)))
    (hboxes : ∀ report ∈ good, ∃ (Q : LongRootBox d B), Q.root = s ∧ Q.keep = keep ∧
      Disjoint (gridRegion Q.low Q.sign B) outside ∧
      (∀ z ∈ Q.keep, z ∈ gridRegion Q.low Q.sign B ∨ z ∈ outside) ∧
      (∀ z : outside, Q.exterior z.val = report z) ∧
      Coefficient.markedEnvironmentLaw d p (fixedExteriorLateRoot Q p) ≤ c) :
    Coefficient.markedEnvironmentLaw d p (keptLateRoot s keep p) ≤ δ+2*c := by
  let μ := Coefficient.markedEnvironmentLaw d p
  let observe := fun η : MarkedEnvironment d => outside.restrict (matchingField η)
  have hm : Measurable observe := outside.measurable_restrict.comp
    (Measurable.of_eval fun x => measurable_snd.comp (measurable_pi_apply x))
  apply late_return_le_of_retained_arms μ observe hm good (keptLateRoot s keep p) retained
    (measurableSet_keptLateRoot s keep p) c δ hunretained hcomparison
  intro report hr
  by_cases hpos : μ (observe ⁻¹' {report}) = 0
  · rw [cond_apply (hm (measurableSet_singleton _)),
      show μ (observe ⁻¹' {report} ∩ keptLateRoot s keep p) = 0 from
        le_antisymm ((measure_mono Set.inter_subset_left).trans_eq hpos) zero_le,mul_zero]
    exact zero_le
  obtain ⟨Q,hs,hk,hdis,hcover,hagree,hQ⟩ := hboxes report hr
  rw [← hs,← hk,keptLateRoot_cond_exterior Q p outside hdis hcover report hagree hpos]
  exact hQ

/-- Uniform finite-domain estimates pass to the actual all-time
return event under the frozen unmarked law. -/
theorem lateRootReturn_le_of_keptBounds (hd : 0 < d) (p : ℝ)
    (keep : ℕ → Set (Site d)) (hmono : Monotone keep)
    (hcover : ∀ z : Site d, ∃ n, z ∈ keep n) (c : ℝ≥0∞)
    (hbound : ∀ n, Coefficient.markedEnvironmentLaw d p (keptLateRoot (root hd) (keep n) p) ≤ c) :
    environmentLaw d p (lateRootReturn hd (cutoff p)) ≤ c := by
  let μ := Coefficient.markedEnvironmentLaw d p
  have hm : Measurable (matchingField : MarkedEnvironment d → Environment d) :=
    Measurable.of_eval fun x => measurable_snd.comp (measurable_pi_apply x)
  have hset : matchingField ⁻¹' lateRootReturn hd (cutoff p) =
      ⋃ n, keptLateRoot (root hd) (keep n) p := by
    rw [lateReturnEvent_exhaustion hd p keep hmono hcover,Set.preimage_iUnion]
    congr 1
    funext n
    ext η
    exact ⟨fun ⟨N,hN,⟨hr,hf⟩,hk⟩ => ⟨N,hN,hr,hf,hk⟩,
      fun ⟨N,hN,hr,hf,hk⟩ => ⟨N,hN,⟨hr,hf⟩,hk⟩⟩
  have hA : MeasurableSet (lateRootReturn hd (cutoff p)) :=
    (measurableSet_nonreturning _).compl.diff (measurableSet_shortRootReturn _ _)
  rw [← markedEnvironmentLaw_matching,Measure.map_apply hm hA,hset]
  have hkept : Monotone fun n => keptLateRoot (root hd) (keep n) p := by
    intro i j hij η hη
    obtain ⟨N,hN,hr,hf,hk⟩ := hη
    exact ⟨N,hN,hr,hf,fun t ht => hmono hij (hk t ht)⟩
  exact (hkept.measure_iUnion (μ := μ)).trans_le (iSup_le hbound)

/-- A uniform nonretention charge that is little-o of p is sufficient
for the all-time coefficient once the fixed arm reports are available. -/
theorem closureProbability_limit_of_uniform_keptBounds (hd : 3 ≤ d) (h₀ : 0 < d)
    (δ : ℝ → ℝ) (hδ : ∀ᶠ p in 𝓝[>] 0, 0 ≤ δ p)
    (hδsmall : Tendsto (fun p => δ p/p) (𝓝[>] 0) (𝓝 0))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᶠ p : ℝ in 𝓝[>] 0, ∃ keep : ℕ → Set (Site d),
      Monotone keep ∧ (∀ z : Site d, ∃ n, z ∈ keep n) ∧
      ∀ n, Coefficient.markedEnvironmentLaw d p (keptLateRoot (root h₀) (keep n) p) ≤
        ENNReal.ofReal (δ p+2*C*(-Real.log p)^64*p^2)) :
    Tendsto (fun p : ℝ => closureProbability h₀ p/p) (𝓝[>] 0) (𝓝 (closureConstant d)) := by
  apply closureProbability_limit_of_late hd h₀
  have ht := hδsmall.add (rootLate_majorant_div_tendsto (2*C))
  simp only [add_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact div_nonneg ENNReal.toReal_nonneg (show 0 < p from hp).le
  · filter_upwards [self_mem_nhdsWithin,hδ,hbound] with p hp hδp ⟨keep,hm,hcover,hbp⟩
    change 0 < p at hp
    have he := lateRootReturn_le_of_keptBounds h₀ p keep hm hcover _ hbp
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [ENNReal.toReal_ofReal (add_nonneg hδp (by positivity))] at hh
    rw [← add_div]
    exact div_le_div_of_nonneg_right hh hp.le

end LorentzMirror.Escape.RootLate
