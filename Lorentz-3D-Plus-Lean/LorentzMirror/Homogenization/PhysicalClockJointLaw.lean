import LorentzMirror.Homogenization.EscapeClockProcess
import LorentzMirror.Homogenization.ClockExponentialCoupling

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

/-- The exact physical first-cut distance is measurable on the
original matching and cut fields. -/
theorem measurable_physicalClockDistance (a : State d) (past : Bool) :
    Measurable (fun z : CutSampleSpace d => physicalClockDistance z.1 a z.2 past) := by
  apply measurable_to_countable'
  intro m
  let Q (k : ℕ) (z : CutSampleSpace d) :=
    z.2 (physicalBond (stateAtInt z.1 a (if past then -((k:ℤ)+1) else (k:ℤ)+1)))
  have hm (k : ℕ) : Measurable (Q k) := measurable_cutAt a _
  cases m with
  | zero =>
    have he : {z : CutSampleSpace d | physicalClockDistance z.1 a z.2 past = 0} =
        ⋂ k : ℕ, {z | Q k z = false} := by
      ext z
      change physicalClockDistance z.1 a z.2 past = 0 ↔ _
      rw [Set.mem_iInter]
      unfold physicalClockDistance
      change (if h : ∃ k, Q k z = true then Nat.find h + 1 else 0) = 0 ↔ _
      split
      · rename_i hp
        obtain ⟨k,hk⟩ := hp
        exact ⟨fun h => by omega,fun h => by
          have h' : Q k z = false := h k
          rw [hk] at h'
          cases h'⟩
      · rename_i hn
        constructor
        · intro _ k
          change Q k z = false
          cases hk : Q k z
          · rfl
          · exact (hn ⟨k,hk⟩).elim
        · intro _
          rfl
    have hpre : (fun z : CutSampleSpace d => physicalClockDistance z.1 a z.2 past) ⁻¹' {0} =
        {z | physicalClockDistance z.1 a z.2 past = 0} := rfl
    rw [hpre,he]
    exact MeasurableSet.iInter fun k => hm k (measurableSet_singleton false)
  | succ m =>
    have he : {z : CutSampleSpace d | physicalClockDistance z.1 a z.2 past = m+1} =
        {z | Q m z = true} ∩ ⋂ k : ℕ, ⋂ _ : k < m, {z | Q k z = false} := by
      ext z
      simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
      exact ⟨physicalClockDistance_first_of_eq z.1 a z.2 past m,
        fun h => physicalClockDistance_eq_of_first z.1 a z.2 past m h.1 h.2⟩
    have hpre : (fun z : CutSampleSpace d => physicalClockDistance z.1 a z.2 past) ⁻¹' {m+1} =
        {z | physicalClockDistance z.1 a z.2 past = m+1} := rfl
    rw [hpre,he]
    exact (hm m (measurableSet_singleton true)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hm k (measurableSet_singleton false))

/-- Attach the two actual first-cut distances to the original frozen
configuration, under the prescribed single initial direction. -/
noncomputable def physicalClockReadoutAt (a : State d) (z : CutSampleSpace d) :
    Environment d × (ℕ × ℕ) :=
  (z.1, physicalClockDistance z.1 a z.2 true,
    physicalClockDistance z.1 a z.2 false)

theorem measurable_physicalClockReadoutAt (a : State d) :
    Measurable (physicalClockReadoutAt a) :=
  measurable_fst.prodMk ((measurable_physicalClockDistance a true).prodMk
    (measurable_physicalClockDistance a false))

private theorem ae_escapedStateCut_bothClock_pos (a : State d) (p : ℝ) (rate : I)
    (hr : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂ProbabilityTheory.cond (cutSampleLaw d p rate) (escapingCutRoot a),
      ∀ past, 0 < physicalClockDistance z.1 a z.2 past := by
  let A : Set (CutSampleSpace d) := {z | z.1 ∈ {ω | Nonreturning ω a} →
    ∀ past, 0 < physicalClockDistance z.1 a z.2 past}
  have hA : MeasurableSet A := by
    have he : A = (Prod.fst ⁻¹' {ω | Nonreturning ω a})ᶜ ∪ ⋂ past : Bool,
        (fun z : CutSampleSpace d => physicalClockDistance z.1 a z.2 past) ⁻¹' Ioi 0 := by
      ext z
      simp [A, imp_iff_not_or]
    rw [he]
    exact (measurable_fst (measurableSet_nonreturning a)).compl.union
      (MeasurableSet.iInter fun past => measurable_physicalClockDistance a past
        measurableSet_Ioi)
  have h : ∀ᵐ z ∂cutSampleLaw d p rate, z ∈ A := by
    apply (Measure.ae_prod_iff_ae_ae hA).mpr
    apply ae_of_all
    intro ω
    by_cases hω : ω ∈ {ω | Nonreturning ω a}
    · filter_upwards [ae_physicalClockDistance_pos ω a hω rate hr] with c hc
      exact fun _ => hc
    · exact ae_of_all _ fun _ h => (hω h).elim
  unfold ProbabilityTheory.cond
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem
    (μ := cutSampleLaw d p rate) (measurableSet_escapingCutRoot a)] with z hz hroot
  exact hz hroot.1

/-- Exact joint distribution under fixed-direction escape and a root
cut. The original frozen field has exactly the target escape law.
The two cut distances can be realized on one independent pair of
exponentials before taking the physical scaling limit. -/
theorem physicalClockReadoutAt_map (a : State d) (p : ℝ) (rate : I)
    (hr : 0 < (rate : ℝ)) (hr' : (rate : ℝ) < 1)
    (he : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (s : ℝ) (hs : 0 < s) :
    (ProbabilityTheory.cond (cutSampleLaw d p rate) (escapingCutRoot a)).map
        (physicalClockReadoutAt a) =
      ((ProbabilityTheory.cond (environmentLaw d p) {ω | Nonreturning ω a})).prod (((expMeasure s).map (exponentialCutSteps s rate)).prod
        ((expMeasure s).map (exponentialCutSteps s rate))) := by
  let μ := ProbabilityTheory.cond (cutSampleLaw d p rate) (escapingCutRoot a)
  let ν := (expMeasure s).map (exponentialCutSteps s rate)
  let read := physicalClockReadoutAt a
  letI : IsProbabilityMeasure (expMeasure s) := isProbabilityMeasure_expMeasure hs
  letI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_exponentialCutSteps s rate).aemeasurable).mpr inferInstance
  have hzero : cutSampleLaw d p rate (escapingCutRoot a) ≠ 0 := by
    rw [escapingCutRoot_weight]
    exact mul_ne_zero he (ENNReal.ofReal_pos.mpr hr).ne'
  letI : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure hzero
  letI : IsProbabilityMeasure (μ.map read) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_physicalClockReadoutAt a).aemeasurable).mpr inferInstance
  have hpos := ae_escapedStateCut_bothClock_pos a p rate hr
  apply Measure.ext_prod
  intro S T hS hT
  let P : CutSampleSpace d → ℕ × ℕ := Prod.snd ∘ read
  have hP : Measurable P := measurable_snd.comp (measurable_physicalClockReadoutAt a)
  have hS' : MeasurableSet (Prod.fst ⁻¹' S : Set (CutSampleSpace d)) := measurable_fst hS
  have hslice : (μ.restrict (Prod.fst ⁻¹' S)).map P =
      ((ProbabilityTheory.cond (environmentLaw d p) {ω | Nonreturning ω a}) S) • (ν.prod ν) := by
    apply Measure.ext_of_singleton
    rintro ⟨m,n⟩
    rw [Measure.map_apply hP (measurableSet_singleton _),Measure.restrict_apply (hP (measurableSet_singleton _)),
      Measure.smul_apply,smul_eq_mul]
    have ht := Measure.prod_prod (μ := ν) (ν := ν) ({m} : Set ℕ) ({n} : Set ℕ)
    rw [Set.singleton_prod_singleton] at ht
    rw [ht]
    cases m with
    | zero =>
      have hz : μ (P ⁻¹' {(0,n)} ∩ Prod.fst ⁻¹' S) = 0 := by
        apply measure_mono_null Set.inter_subset_left
        rw [← show {z | ¬ z ∉ P ⁻¹' {(0,n)}} = P ⁻¹' {(0,n)} from by ext; simp]
        apply ae_iff.mp
        filter_upwards [hpos] with z hz
        intro he
        exact (Nat.ne_of_gt (hz true)) (congrArg Prod.fst (Set.mem_singleton_iff.mp he))
      rw [hz,exponentialCutSteps_zero s rate hs hr hr',zero_mul,mul_zero]
    | succ m =>
      cases n with
      | zero =>
        have hz : μ (P ⁻¹' {(m+1,0)} ∩ Prod.fst ⁻¹' S) = 0 := by
          apply measure_mono_null Set.inter_subset_left
          rw [← show {z | ¬ z ∉ P ⁻¹' {(m+1,0)}} = P ⁻¹' {(m+1,0)} from by ext; simp]
          apply ae_iff.mp
          filter_upwards [hpos] with z hz
          intro he
          exact (Nat.ne_of_gt (hz false)) (congrArg Prod.snd (Set.mem_singleton_iff.mp he))
        rw [hz,exponentialCutSteps_zero s rate hs hr hr',mul_zero,mul_zero]
      | succ n =>
        rw [exponentialCutSteps_atom s rate hs hr hr',exponentialCutSteps_atom s rate hs hr hr']
        have hset : P ⁻¹' {(m+1,n+1)} ∩ Prod.fst ⁻¹' S =
            {z : CutSampleSpace d | z.1 ∈ S ∧
              physicalClockDistance z.1 a z.2 true = m+1 ∧
              physicalClockDistance z.1 a z.2 false = n+1} := by
          ext z
          simp [P,read,physicalClockReadoutAt, and_comm]
        rw [hset,escapedStateCut_distances_frozen_atom a p rate hr he S hS,
          mul_assoc]
  have hread : read ⁻¹' (S ×ˢ T) = P ⁻¹' T ∩ Prod.fst ⁻¹' S := by
    ext z
    simp [read,P,physicalClockReadoutAt,and_comm]
  rw [Measure.map_apply (measurable_physicalClockReadoutAt a) (hS.prod hT),hread,
    ← Measure.restrict_apply (hP hT),← Measure.map_apply hP hT,hslice,Measure.smul_apply,
    smul_eq_mul,Measure.prod_prod]

/-- The clock readout at the prescribed initial direction. -/
noncomputable def physicalClockReadout (hd : 0 < d) (z : CutSampleSpace d) :
    Environment d × (ℕ × ℕ) :=
  (z.1, physicalClockDistance z.1 (root hd) z.2 true,
    physicalClockDistance z.1 (root hd) z.2 false)

theorem measurable_physicalClockReadout (hd : 0 < d) : Measurable (physicalClockReadout hd) :=
  measurable_physicalClockReadoutAt (root hd)

theorem physicalClockReadout_map (hd : 0 < d) (p : ℝ) (rate : I)
    (hr : 0 < (rate : ℝ)) (hr' : (rate : ℝ) < 1)
    (he : environmentLaw d p (escapeEvent hd) ≠ 0)
    (s : ℝ) (hs : 0 < s) :
    (ProbabilityTheory.cond (cutSampleLaw d p rate) (escapingCutRoot (root hd))).map
        (physicalClockReadout hd) =
      (escapeLaw p hd).prod (((expMeasure s).map (exponentialCutSteps s rate)).prod
        ((expMeasure s).map (exponentialCutSteps s rate))) :=
  physicalClockReadoutAt_map (root hd) p rate hr hr' he s hs

end LorentzMirror.Homogenization
