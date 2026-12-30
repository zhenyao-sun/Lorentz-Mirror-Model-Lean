import LorentzMirror.Homogenization.SpatialPalmLimit
import LorentzMirror.Homogenization.RootContamination

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

theorem terminalTraversal_frozen_weight (ω : Environment d) (a : State d)
    (ha : Nonreturning ω a) (rate : I) (n : ℕ) :
    latticeCutLaw d rate {cut | TerminalTraversal ω (infiniteKept cut) a (n + 1)} =
      (ENNReal.ofReal (1 - (rate : ℝ))) ^ n * (ENNReal.ofReal (rate : ℝ)) ^ 2 := by
  classical
  let stepIndex (k : ℕ) : ℤ := (k : ℤ) + 1
  let U := (Finset.range n).image stepIndex
  let C : Finset ℤ := {0, stepIndex n}
  have hdisj : Disjoint U C := by
    rw [Finset.disjoint_left]
    intro j hjU hjC
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hjU
    have hk' := Finset.mem_range.mp hk
    simp only [C, Finset.mem_insert, Finset.mem_singleton, stepIndex] at hjC
    omega
  have hU : U.card = n := by
    rw [Finset.card_image_of_injective _ (show Function.Injective stepIndex from by
      intro a b h
      dsimp [stepIndex] at h
      omega), Finset.card_range]
  have hC : C.card = 2 := by
    have hn : (0 : ℤ) ≠ stepIndex n := by dsimp [stepIndex]; omega
    simp [C, Finset.card_insert_of_notMem, hn]
  have he : {cut | TerminalTraversal ω (infiniteKept cut) a (n + 1)} = {
      cut | (∀ j ∈ U, cut (physicalBond (stateAtInt ω a j)) = false) ∧
        ∀ j ∈ C, cut (physicalBond (stateAtInt ω a j)) = true} := by
    ext cut
    simp only [mem_ofPred_eq, U, C, Finset.forall_mem_image, Finset.mem_range,
      Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, stateAtInt_zero]
    have hstep (k : ℕ) : stateAtInt ω a (stepIndex k) = stateAt ω a (k + 1) := by
      have h : stepIndex k = ((k + 1 : ℕ) : ℤ) := by simp [stepIndex]
      rw [h]
      rfl
    simp only [hstep]
    constructor
    · intro h
      refine ⟨fun k hk => (physicalBond_mem_infiniteKept _ _).mp
        (h.interior (k + 1) (by omega) (by omega)), ?_, ?_⟩
      · simpa using h.entry
      · simpa using h.exit
    · rintro ⟨hui, hcut, hex⟩
      refine ⟨by simp [hcut], by omega, by simp [hex], ?_⟩
      intro k hk hkn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact (physicalBond_mem_infiniteKept _ _).mpr (hui (by omega))
  rw [he, cut_pattern_weight_orbit ω a ha rate U C hdisj, hU, hC]

local instance palmTraceReadoutSpace : MeasurableSpace (Option (ℕ × State d)) := ⊤
local instance palmTraceReadoutSingleton : MeasurableSingletonClass (Option (ℕ × State d)) :=
  ⟨fun _ => trivial⟩

theorem measurableSet_terminalTraversal (a : State d) (n : ℕ) :
    MeasurableSet {z : CutSampleSpace d | TerminalTraversal z.1 (infiniteKept z.2) a n} := by
  have he : {z : CutSampleSpace d | TerminalTraversal z.1 (infiniteKept z.2) a n} =
      {z : CutSampleSpace d | terminalReadout z.1 (infiniteKept z.2) a =
        some (n, stateAt z.1 a n)} := by
    ext z
    simp [terminalReadout_eq_some_iff]
  rw [he]
  exact measurableSet_eq_fun (measurable_infiniteTerminalReadout a)
    ((measurable_of_countable (fun b : State d => some (n, b))).comp
      ((measurable_stateAt a n).comp measurable_fst))

/-- The exact frozen-field law weighted by a cut at the root and its next
cut at positive time n+1, on any escaping frozen event. -/
theorem terminalTraversal_frozen_marginal (p : ℝ) (rate : I) (a : State d) (n : ℕ)
    {S : Set (Environment d)} (hS : MeasurableSet S)
    (hEscape : ∀ ω ∈ S, Nonreturning ω a) :
    ((cutSampleLaw d p rate).restrict {z | z.1 ∈ S ∧
      TerminalTraversal z.1 (infiniteKept z.2) a (n + 1)}).map Prod.fst =
      (((ENNReal.ofReal (1 - (rate : ℝ))) ^ n * (ENNReal.ofReal (rate : ℝ)) ^ 2) •
        (environmentLaw d p).restrict S) := by
  let w := (ENNReal.ofReal (1 - (rate : ℝ))) ^ n * (ENNReal.ofReal (rate : ℝ)) ^ 2
  let E : Set (CutSampleSpace d) := {z | z.1 ∈ S ∧
    TerminalTraversal z.1 (infiniteKept z.2) a (n + 1)}
  have hE : MeasurableSet E := (measurable_fst hS).inter (measurableSet_terminalTraversal a _)
  ext A hA
  rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA),
    Measure.smul_apply, Measure.restrict_apply hA]
  have hAS := hA.inter hS
  have hm : MeasurableSet (Prod.fst ⁻¹' A ∩ E) := (measurable_fst hA).inter hE
  rw [cutSampleLaw, Measure.prod_apply hm]
  have he (ω : Environment d) :
      (latticeCutLaw d rate) (Prod.mk ω ⁻¹' (Prod.fst ⁻¹' A ∩ E)) =
        (A ∩ S).indicator (fun _ => w) ω := by
    by_cases h : ω ∈ A ∩ S
    · have eq : Prod.mk ω ⁻¹' (Prod.fst ⁻¹' A ∩ E) =
          {cut | TerminalTraversal ω (infiniteKept cut) a (n + 1)} := by
        ext cut
        simp [E, h.1, h.2]
      rw [eq, indicator_of_mem h, terminalTraversal_frozen_weight ω a (hEscape ω h.2)]
    · have eq : Prod.mk ω ⁻¹' (Prod.fst ⁻¹' A ∩ E) = ∅ := by
        ext cut
        simp only [E, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false]
        exact ⟨fun h' => h ⟨h'.1, h'.2.1⟩, False.elim⟩
      rw [eq, measure_empty, indicator_of_notMem h]
  simp_rw [he]
  rw [lintegral_indicator hAS, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    univ_inter]
  rfl

/-- Location in the true frozen walk at an integer physical time, measured
between physical bond midpoints. -/
noncomputable def midpointCoordinateSq (i : Fin d) (a : State d) (n : ℕ)
    (ω : Environment d) : ℝ :=
  ((bondMidpoint (stateAt ω a n) - bondMidpoint a) i) ^ 2

theorem measurable_midpointCoordinateSq (i : Fin d) (a : State d) (n : ℕ) :
    Measurable (midpointCoordinateSq i a n) :=
  (measurable_of_countable (fun b : State d => ((bondMidpoint b - bondMidpoint a) i) ^ 2)).comp
    (measurable_stateAt a n)

/-- The escaping contribution to the fixed-rate spatial Palm limit has
exactly the geometric trace weights from (17). -/
theorem escaping_root_coordinate_trace (p : ℝ) (rate : I) (hr : 0 < (rate : ℝ))
    (i : Fin d) (a : State d) :
    (∫ z in escapingCutRoot a, readoutCoordinateEnergy i a
        (terminalReadout z.1 (infiniteKept z.2) a) ∂cutSampleLaw d p rate) =
      ∑' n : ℕ, ((1 - (rate : ℝ)) ^ n * (rate : ℝ) ^ 2) *
        ∫ ω in {ω | Nonreturning ω a}, midpointCoordinateSq i a (n + 1) ω
          ∂environmentLaw d p := by
  let μ := cutSampleLaw d p rate
  let S : Set (Environment d) := {ω | Nonreturning ω a}
  let E (n : ℕ) : Set (CutSampleSpace d) := {z | z.1 ∈ S ∧
    TerminalTraversal z.1 (infiniteKept z.2) a (n + 1)}
  let F (z : CutSampleSpace d) := readoutCoordinateEnergy i a
    (terminalReadout z.1 (infiniteKept z.2) a)
  have hS : MeasurableSet S := measurableSet_nonreturning a
  have hE (n : ℕ) : MeasurableSet (E n) :=
    (measurable_fst hS).inter (measurableSet_terminalTraversal a _)
  have hd : Pairwise (fun n m => Disjoint (E n) (E m)) := by
    intro n m hnm
    refine disjoint_left.mpr fun z hn hm => hnm ?_
    exact Nat.succ.inj (hn.2.length_unique hm.2)
  have hF : Integrable F μ :=
    (infiniteTerminalTime_integrable_pow p rate hr a 2).mono'
      (((measurable_of_countable (readoutCoordinateEnergy i a)).comp
        (measurable_infiniteTerminalReadout a)).aestronglyMeasurable)
      (ae_of_all _ fun z => norm_readoutCoordinateEnergy_le i z.1 (infiniteKept z.2) a)
  have hUnion : escapingCutRoot a =ᵐ[μ] ⋃ n, E n := by
    filter_upwards [infiniteTerminalTraversal_prod_ae p rate hr a] with z hz
    apply propext
    change z ∈ escapingCutRoot a ↔ z ∈ ⋃ n, E n
    simp only [mem_iUnion]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := hz h.2
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.positive.ne'
      exact ⟨k, h.1, hn⟩
    · rintro ⟨n, hn, ht⟩
      exact ⟨hn, by simpa using ht.entry⟩
  change (∫ z in escapingCutRoot a, F z ∂μ) = _
  rw [Measure.restrict_congr_set hUnion, integral_iUnion hE hd hF.integrableOn]
  apply tsum_congr
  intro n
  have hR := terminalTraversal_frozen_marginal p rate a n hS (fun _ h => h)
  have he : ∫ z in E n, F z ∂μ =
      ∫ z in E n, midpointCoordinateSq i a (n + 1) z.1 ∂μ := by
    apply setIntegral_congr_fun (hE n)
    intro z hz
    have hr := terminalReadout_eq_some_iff.mpr ⟨hz.2, rfl⟩
    simp [F, hr, midpointCoordinateSq, readoutCoordinateEnergy]
  rw [he, ← integral_map measurable_fst.aemeasurable
      (measurable_midpointCoordinateSq i a _).aestronglyMeasurable]
  change (∫ ω, midpointCoordinateSq i a (n + 1) ω ∂(μ.restrict (E n)).map Prod.fst) = _
  rw [show (μ.restrict (E n)).map Prod.fst = _ from hR, integral_smul_measure,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sub_nonneg.mpr rate.property.2),
    ENNReal.toReal_ofReal rate.property.1]
  rfl

/-- Finite circuits in the physical spatial Palm energy. The integrand is
zero for uncut roots and for a circuit with only its root cut. -/
noncomputable def spatialPalmCircuitEnergy (p : ℝ) (rate : I) (i : Fin d) : ℝ :=
  (p / 2) * ∑ v : Port d, ∫ z in {z | ¬ Nonreturning z.1 (reverseState (0, v))},
    infiniteCoordinateAt i 0 v z ∂cutSampleLaw d p rate

/-- The fixed-rate energy splits exactly into the escaping geometric trace
and a nonnegative finite-circuit term. The directed ports are the actual
incoming half-bonds associated with the terminal labels. -/
theorem spatialPalmCoordinateEnergy_eq_trace_add_circuit {p : ℝ} (rate : I)
    (hr : 0 < (rate : ℝ)) (i : Fin d) :
    spatialPalmCoordinateEnergy p rate i =
      (p / 2) * (∑ v : Port d, ∑' n : ℕ, ((1 - (rate : ℝ)) ^ n * (rate : ℝ) ^ 2) *
        ∫ ω in {ω | Nonreturning ω (reverseState (0, v))},
          midpointCoordinateSq i (reverseState (0, v)) (n + 1) ω ∂environmentLaw d p) +
      spatialPalmCircuitEnergy p rate i := by
  classical
  unfold spatialPalmCoordinateEnergy spatialPalmCircuitEnergy
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  let a : State d := reverseState (0, v)
  let μ := cutSampleLaw d p rate
  let F := infiniteCoordinateAt i 0 v
  let S : Set (CutSampleSpace d) := {z | Nonreturning z.1 a}
  have hS : MeasurableSet S := measurable_fst (measurableSet_nonreturning a)
  have hF : Integrable F μ :=
    (infiniteTerminalTime_integrable_pow p rate hr a 2).mono'
      (measurable_infiniteCoordinateAt i 0 v).aestronglyMeasurable
      (ae_of_all _ fun z => norm_readoutCoordinateEnergy_le i z.1 (infiniteKept z.2) a)
  have hsplit : rootedCoordinateMean p rate i v =
      (∫ z in S, F z ∂μ) + ∫ z in Sᶜ, F z ∂μ :=
    (integral_add_compl hS hF).symm
  have hcut : S ∩ {z | z.2 (physicalBond (0, v)) = true} = escapingCutRoot a := by
    ext z
    change (Nonreturning z.1 a ∧ z.2 (physicalBond (0, v)) = true) ↔
      (Nonreturning z.1 a ∧ z.2 (physicalBond a) = true)
    simp [a]
  have he : (∫ z in S, F z ∂μ) = ∫ z in escapingCutRoot a, F z ∂μ := by
    rw [← hcut, inter_comm, ← Measure.restrict_restrict (measurableSet_rootCut 0 v),
      ← integral_indicator (measurableSet_rootCut 0 v)]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    simpa only [Set.indicator_apply, mem_ofPred_eq] using
      (infiniteCoordinateAt_eq_on_cut i 0 v z).symm
  rw [hsplit, he]
  exact congrArg (fun x => x + ∫ z in Sᶜ, F z ∂μ)
    (escaping_root_coordinate_trace p rate hr i a)

theorem infiniteCoordinateAt_zero_of_not_separated (i : Fin d) (x : Site d)
    (v : Port d) (z : CutSampleSpace d) (hz : z ∉ separatedRootEvent (reverseState (x, v))) :
    infiniteCoordinateAt i x v z = 0 := by
  let a : State d := reverseState (x, v)
  by_cases hc : z.2 (physicalBond (x, v)) = true
  · have hcut : z.2 (physicalBond a) = true := by simpa [a] using hc
    have he : ∃ n, terminalReadout z.1 (infiniteKept z.2) a = some (n, a) := by
      by_contra hh
      exact hz ⟨hcut, hh⟩
    obtain ⟨n, hn⟩ := he
    change readoutCoordinateEnergy i a (terminalReadout z.1 (infiniteKept z.2) a) = 0
    simp [hn, readoutCoordinateEnergy]
  · have he := infiniteCoordinateAt_eq_on_cut i x v z
    rw [if_neg hc] at he
    exact he.symm

/-- Exactly the finite-circuit event whose small probability enters the
uniform-integrability bound in (17). -/
theorem spatialPalmCircuitEnergy_on_separated (p : ℝ) (rate : I) (i : Fin d) :
    spatialPalmCircuitEnergy p rate i =
      (p / 2) * ∑ v : Port d, ∫ z in
        separatedRootEvent (reverseState (0, v)) ∩ {z | ¬ Nonreturning z.1 (reverseState (0, v))},
        infiniteCoordinateAt i 0 v z ∂cutSampleLaw d p rate := by
  unfold spatialPalmCircuitEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [← Measure.restrict_restrict (measurableSet_separatedRootEvent (reverseState (0, v))),
    ← integral_indicator (measurableSet_separatedRootEvent (reverseState (0, v)))]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  by_cases h : z ∈ separatedRootEvent (reverseState (0, v))
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, infiniteCoordinateAt_zero_of_not_separated i 0 v z h]

end LorentzMirror.Homogenization
