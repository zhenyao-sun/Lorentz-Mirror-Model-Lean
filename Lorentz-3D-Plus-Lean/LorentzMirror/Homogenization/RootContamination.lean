import LorentzMirror.Homogenization.RootSeparation
import LorentzMirror.Homogenization.PalmError

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

local instance rootContaminationReadoutSpace : MeasurableSpace (Option (ℕ × State d)) := ⊤
local instance rootContaminationReadoutSingleton : MeasurableSingletonClass (Option (ℕ × State d)) :=
  ⟨fun _ => trivial⟩

/-- The length of the actual frozen circuit, with zero on escaping roots. -/
noncomputable def circuitLength (a : State d) (ω : Environment d) : ℕ := by
  classical
  exact if h : ∃ n, n ∈ returnTimes ω a then Nat.find h else 0

theorem circuitLength_of_returning (a : State d) (ω : Environment d)
    (h : ¬ Nonreturning ω a) :
    0 < circuitLength a ω ∧ stateAt ω a (circuitLength a ω) = a ∧
      ∀ k, 0 < k → k < circuitLength a ω → stateAt ω a k ≠ a := by
  classical
  have he : ∃ n, n ∈ returnTimes ω a := by
    simpa [Nonreturning, returnTimes] using h
  simp only [circuitLength, dif_pos he]
  exact ⟨(Nat.find_spec he).1, (Nat.find_spec he).2, fun k hk hlt hret =>
    Nat.find_min he hlt ⟨hk, hret⟩⟩

theorem circuitLength_eq_iff (a : State d) (ω : Environment d) {n : ℕ} (hn : 0 < n) :
    circuitLength a ω = n ↔
      stateAt ω a n = a ∧ ∀ k, 0 < k → k < n → stateAt ω a k ≠ a := by
  classical
  unfold circuitLength
  split
  · rename_i he
    rw [Nat.find_eq_iff he]
    simp only [returnTimes, mem_ofPred_eq, hn, true_and, not_and]
    exact ⟨fun h => ⟨h.1, fun k hk hlt => h.2 k hlt hk⟩,
      fun h => ⟨h.1, fun k hlt hk => h.2 k hk hlt⟩⟩
  · rename_i he
    exact ⟨fun h => (hn.ne' h.symm).elim, fun h => (he ⟨n, hn, h.1⟩).elim⟩

theorem measurable_circuitLength (a : State d) : Measurable (circuitLength a) := by
  classical
  apply measurable_to_countable'
  intro n
  by_cases hn : n = 0
  · subst n
    convert measurableSet_nonreturning a using 1
    ext ω
    change circuitLength a ω = 0 ↔ Nonreturning ω a
    constructor
    · exact fun h => by_contra fun hf => (circuitLength_of_returning a ω hf).1.ne' h
    · intro h
      unfold circuitLength
      rw [dif_neg (fun ⟨j, hj⟩ => h j hj.1 hj.2)]
  · have he : (circuitLength a) ⁻¹' {n} =
        {ω | stateAt ω a n = a} ∩ ⋂ k : ℕ, ⋂ _ : 0 < k, ⋂ _ : k < n,
        {ω | stateAt ω a k ≠ a} := by
      ext ω
      simp [circuitLength_eq_iff a ω (Nat.pos_of_ne_zero hn)]
    rw [he]
    exact ((measurable_stateAt a n) (measurableSet_singleton a)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => (measurable_stateAt a k) (measurableSet_singleton a).compl)

/-- Finite circuits contribute only through the probability of an extra cut,
integrated over the actual frozen law. This contribution tends to zero
without a finite mean circuit length assumption. -/
theorem physical_circuit_contamination_tendsto_zero (p : ℝ) (a : State d) :
    Tendsto (fun rate : ℝ => ∫ ω, 1 - (1 - rate) ^ (circuitLength a ω - 1)
      ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})) (𝓝[>] 0) (𝓝 0) :=
  additional_cut_tendsto_zero _ (measurable_circuitLength a)

theorem separatedCutRoot_returning_kernel (ω : Environment d) (a : State d)
    (h : ¬ Nonreturning ω a) (rate : I) :
    (latticeCutLaw d rate (separatedCutRoot ω a)).toReal =
      (rate : ℝ) * (1 - (1 - (rate : ℝ)) ^ (circuitLength a ω - 1)) := by
  obtain ⟨hq, hr, hfirst⟩ := circuitLength_of_returning a ω h
  rw [rootCircuit_separated_weight ω a _ hq hr hfirst rate, ENNReal.toReal_sub_of_le]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal rate.property.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr rate.property.2)]
    ring
  · calc
      _ ≤ ENNReal.ofReal (rate : ℝ) * 1 := by
        apply mul_le_mul_right
        have hu : ENNReal.ofReal (1 - (rate : ℝ)) ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (sub_le_self 1 rate.property.1)
        exact (pow_le_pow_left' hu _).trans_eq (one_pow _)
      _ = _ := mul_one _
  · exact ENNReal.ofReal_ne_top

/-- The genuine separated-root event for the frozen and cut product law. -/
def separatedRootEvent (a : State d) : Set (CutSampleSpace d) :=
  {z | z.2 ∈ separatedCutRoot z.1 a}

theorem measurableSet_separatedRootEvent (a : State d) : MeasurableSet (separatedRootEvent a) := by
  have hcut : Measurable (fun z : CutSampleSpace d => z.2 (physicalBond a)) :=
    (measurable_pi_apply (physicalBond a)).comp measurable_snd
  have hread : MeasurableSet (⋃ n : ℕ, {z : CutSampleSpace d |
      terminalReadout z.1 (infiniteKept z.2) a = some (n, a)}) :=
    MeasurableSet.iUnion fun n => (measurable_infiniteTerminalReadout a)
      (measurableSet_singleton (some (n, a)))
  have he : separatedRootEvent a =
      {z | z.2 (physicalBond a) = true} ∩ (⋃ n : ℕ, {z : CutSampleSpace d |
        terminalReadout z.1 (infiniteKept z.2) a = some (n, a)})ᶜ := by
    ext z
    simp [separatedRootEvent, separatedCutRoot]
  rw [he]
  exact (hcut (measurableSet_singleton true)).inter hread.compl

/-- Exact physical finite-circuit contribution to the separated-root mass.
It is the cut rate times the annealed probability of another cut. -/
theorem returning_separatedRoot_real (p : ℝ) (a : State d) (rate : I) :
    (cutSampleLaw d p rate).real (separatedRootEvent a ∩ {z | ¬ Nonreturning z.1 a}) =
      (rate : ℝ) * ∫ ω, 1 - (1 - (rate : ℝ)) ^ (circuitLength a ω - 1)
        ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a}) := by
  classical
  let A : Set (Environment d) := {ω | ¬ Nonreturning ω a}
  let E := separatedRootEvent a ∩ Prod.fst ⁻¹' A
  have hA : MeasurableSet A := (measurableSet_nonreturning a).compl
  have hE : MeasurableSet E := (measurableSet_separatedRootEvent a).inter (measurable_fst hA)
  let K (ω : Environment d) := latticeCutLaw d rate (Prod.mk ω ⁻¹' E)
  have hK : Measurable K := measurable_measure_prodMk_left hE
  change ((cutSampleLaw d p rate) E).toReal = _
  rw [cutSampleLaw, Measure.prod_apply hE, ← integral_toReal hK.aemeasurable
    (ae_of_all _ fun ω => measure_lt_top (latticeCutLaw d rate) (Prod.mk ω ⁻¹' E)),
    ← integral_const_mul, ← integral_indicator hA]
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  by_cases h : ω ∈ A
  · rw [indicator_of_mem h]
    have he : Prod.mk ω ⁻¹' E = separatedCutRoot ω a := by
      ext cut
      change (cut ∈ separatedCutRoot ω a ∧ ω ∈ A) ↔ _
      simp [h]
    simpa only [K, he] using separatedCutRoot_returning_kernel ω a h rate
  · rw [indicator_of_notMem h]
    have he : Prod.mk ω ⁻¹' E = ∅ := by
      ext cut
      change (cut ∈ separatedCutRoot ω a ∧ ω ∈ A) ↔ False
      simp [h]
    simp [K, he]

theorem escaping_separatedRoot_eq (a : State d) :
    separatedRootEvent a ∩ {z | Nonreturning z.1 a} = escapingCutRoot a := by
  ext z
  change (z.2 (physicalBond a) = true ∧
      ¬ (∃ n, terminalReadout z.1 (infiniteKept z.2) a = some (n, a))) ∧
      Nonreturning z.1 a ↔ Nonreturning z.1 a ∧ z.2 (physicalBond a) = true
  constructor
  · exact fun h => ⟨h.2, h.1.1⟩
  · rintro ⟨hn, hc⟩
    refine ⟨⟨hc, ?_⟩, hn⟩
    rintro ⟨n, he⟩
    obtain ⟨ht, hr⟩ := terminalReadout_eq_some_iff.mp he
    exact hn n ht.positive hr

/-- Mass of the physical separated-root event before imposing the two
orientation signs. The two terms are the escape density and the actual
finite-circuit contamination. -/
theorem separatedRoot_real (p : ℝ) (a : State d) (rate : I) :
    (cutSampleLaw d p rate).real (separatedRootEvent a) =
      (rate : ℝ) * ((environmentLaw d p).real {ω | Nonreturning ω a} +
        ∫ ω, 1 - (1 - (rate : ℝ)) ^ (circuitLength a ω - 1)
          ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})) := by
  let S := separatedRootEvent a
  let A : Set (CutSampleSpace d) := {z | Nonreturning z.1 a}
  let μ := cutSampleLaw d p rate
  have hS : MeasurableSet S := measurableSet_separatedRootEvent a
  have hA : MeasurableSet A := measurable_fst (measurableSet_nonreturning a)
  have hSA : S ∩ A = escapingCutRoot a := escaping_separatedRoot_eq a
  have hd : Disjoint (S ∩ A) (S ∩ Aᶜ) :=
    disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
  have he : S = (S ∩ A) ∪ (S ∩ Aᶜ) := by
    ext z
    simp
  calc
    μ.real S = μ.real (S ∩ A) + μ.real (S ∩ Aᶜ) := by
      unfold Measure.real
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← measure_union hd (hS.inter hA.compl), ← he]
    _ = _ := by
      rw [hSA]
      change (cutSampleLaw d p rate).real (escapingCutRoot a) +
        (cutSampleLaw d p rate).real (separatedRootEvent a ∩ {z | ¬ Nonreturning z.1 a}) = _
      rw [returning_separatedRoot_real]
      simp only [Measure.real, escapingCutRoot_weight, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal rate.property.1]
      ring

/-- On the separated-root law, finite circuits have exactly the annealed
contamination fraction `ρ / (θ + ρ)`, before imposing orientations. -/
theorem separatedRoot_cond_returning (p : ℝ) (a : State d) (rate : I)
    (hpos : 0 < (rate : ℝ)) :
    (cond (cutSampleLaw d p rate) (separatedRootEvent a)
        {z | ¬ Nonreturning z.1 a}).toReal =
      let rho := ∫ ω, 1 - (1 - (rate : ℝ)) ^ (circuitLength a ω - 1)
        ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})
      rho / ((environmentLaw d p).real {ω | Nonreturning ω a} + rho) := by
  rw [cond_apply (measurableSet_separatedRootEvent a), ENNReal.toReal_mul, ENNReal.toReal_inv]
  change ((cutSampleLaw d p rate).real (separatedRootEvent a))⁻¹ *
    (cutSampleLaw d p rate).real (separatedRootEvent a ∩ {z | ¬ Nonreturning z.1 a}) = _
  rw [separatedRoot_real, returning_separatedRoot_real]
  let rho := ∫ ω, 1 - (1 - (rate : ℝ)) ^ (circuitLength a ω - 1)
    ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})
  let theta := (environmentLaw d p).real {ω | Nonreturning ω a}
  change ((rate : ℝ) * (theta + rho))⁻¹ * ((rate : ℝ) * rho) = rho / (theta + rho)
  rw [mul_inv_rev, div_eq_mul_inv]
  calc
    _ = ((rate : ℝ)⁻¹ * (rate : ℝ)) * (rho * (theta + rho)⁻¹) := by ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ hpos.ne', one_mul]

theorem physical_separated_fraction_tendsto_zero (p : ℝ) (a : State d)
    (hθ : 0 < (environmentLaw d p).real {ω | Nonreturning ω a}) :
    Tendsto (fun rate : ℝ =>
      let rho := ∫ ω, 1 - (1 - rate) ^ (circuitLength a ω - 1)
        ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω a})
      rho / ((environmentLaw d p).real {ω | Nonreturning ω a} + rho)) (𝓝[>] 0) (𝓝 0) :=
  finite_circuit_palm_fraction_tendsto_zero _ (measurable_circuitLength a) hθ

end LorentzMirror.Homogenization
