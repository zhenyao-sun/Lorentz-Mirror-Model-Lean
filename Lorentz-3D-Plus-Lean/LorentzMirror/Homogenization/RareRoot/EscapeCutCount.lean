import LorentzMirror.Homogenization.RareRoot.DoubleSourceCount
import LorentzMirror.Homogenization.RareRoot.EscapeSpatialCount

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical unitInterval Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

/-- The weighted iid cut count centered after keeping only the
physical nonreturning bonds of the original matching. -/
noncomputable def escapeCutCountError (rate : I) (W : Finset (PhysicalBond d))
    (a : PhysicalBond d → State d) (weight : PhysicalBond d → ℝ) (z : CutSampleSpace d) : ℝ :=
  let w (r : PhysicalBond d) := if Nonreturning z.1 (a r) then weight r else 0
  weightedCutCount W w z.2 - (rate : ℝ) * ∑ r ∈ W, w r

theorem escapeCutCountError_memLp (p : ℝ) (rate : I) (W : Finset (PhysicalBond d))
    (a : PhysicalBond d → State d) (weight : PhysicalBond d → ℝ)
    (hw : ∀ r ∈ W, |weight r| ≤ 1) :
    MemLp (escapeCutCountError rate W a weight) 2 (cutSampleLaw d p rate) := by
  let _ : IsProbabilityMeasure (cutSampleLaw d p rate) := by unfold cutSampleLaw; infer_instance
  let w (r : PhysicalBond d) (ω : Environment d) := if Nonreturning ω (a r) then weight r else 0
  have hM (r : PhysicalBond d) : Measurable (w r) :=
    measurable_const.ite (measurableSet_nonreturning _) measurable_const
  have hCut (r : PhysicalBond d) : Measurable (fun z : CutSampleSpace d => (cutBit r z.2 : ℝ)) :=
    (measurable_cutBit r).comp measurable_snd
  have hF : Measurable (escapeCutCountError rate W a weight) := by
    unfold escapeCutCountError weightedCutCount
    exact (Finset.measurable_sum _ fun r _ => ((hM r).comp measurable_fst).mul (hCut r)).sub
      (measurable_const.mul (Finset.measurable_sum _ fun r _ => (hM r).comp measurable_fst))
  have hN (r : PhysicalBond d) (hr : r ∈ W) (ω : Environment d) : ‖w r ω‖ ≤ 1 := by
    by_cases h : Nonreturning ω (a r) <;> simp [w,h,Real.norm_eq_abs,hw r hr]
  refine (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 ?_
  have hI : Integrable (fun z => (escapeCutCountError rate W a weight z)^2) (cutSampleLaw d p rate) := by
    refine Integrable.of_bound (hF.pow_const 2).aestronglyMeasurable ((2 * W.card : ℝ)^2)
      (ae_of_all _ fun z => ?_)
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold escapeCutCountError weightedCutCount
    calc
      _ ≤ (∑ r ∈ W, ‖w r z.1 * cutBit r z.2‖) +
          ‖(rate : ℝ)‖ * ∑ r ∈ W, ‖w r z.1‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)))
      _ ≤ (∑ _r ∈ W, (1 : ℝ)) + 1 * ∑ _r ∈ W, (1 : ℝ) := by
        apply add_le_add
        · apply Finset.sum_le_sum
          intro r hr
          rw [norm_mul]
          have hc : ‖cutBit r z.2‖ ≤ (1 : ℝ) := by unfold cutBit; split <;> norm_num
          simpa only [mul_one] using
            mul_le_mul (hN r hr z.1) hc (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        · refine mul_le_mul ?_ (Finset.sum_le_sum fun r hr => hN r hr z.1)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)
          rw [Real.norm_of_nonneg rate.property.1]
          exact rate.property.2
      _ = _ := by simp [nsmul_eq_mul]; ring
  exact hI

/-- Averaging the actual nonreturning-bond cut count over the original
matching preserves the Bernoulli variance scale. -/
theorem escapeCutCountError_sq_le (p : ℝ) (rate : I) (W : Finset (PhysicalBond d))
    (a : PhysicalBond d → State d) (weight : PhysicalBond d → ℝ)
    (hw : ∀ r ∈ W, |weight r| ≤ 1) :
    (∫ z, (escapeCutCountError rate W a weight z)^2 ∂cutSampleLaw d p rate) ≤
      (W.card : ℝ) * (rate : ℝ) := by
  let μ := environmentLaw d p
  let ν := latticeCutLaw d rate
  let _ : IsProbabilityMeasure μ := by unfold μ environmentLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν latticeCutLaw; infer_instance
  let w (r : PhysicalBond d) (ω : Environment d) := if Nonreturning ω (a r) then weight r else 0
  have hp := escapeCutCountError_memLp p rate W a weight hw
  have hI : Integrable (fun z => (escapeCutCountError rate W a weight z)^2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mp hp
  have hB (ω : Environment d) :
      (∫ cut, (escapeCutCountError rate W a weight (ω,cut))^2 ∂ν) ≤ (W.card : ℝ) * rate := by
    rw [show (∫ cut, (escapeCutCountError rate W a weight (ω,cut))^2 ∂ν) =
        ((rate : ℝ) * (1 - (rate : ℝ))) * ∑ r ∈ W, (w r ω)^2 from
      weightedCutCount_centered_sq W (fun r => w r ω) rate]
    have hsum : (∑ r ∈ W, (w r ω)^2) ≤ (W.card : ℝ) := by
      rw [← show (∑ _r ∈ W, (1 : ℝ)) = (W.card : ℝ) by simp [nsmul_eq_mul]]
      exact Finset.sum_le_sum fun r hr => by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (by by_cases h : Nonreturning ω (a r) <;> simp [w,h,hw r hr])
    calc
      _ ≤ (rate : ℝ) * (W.card : ℝ) := mul_le_mul
        (mul_le_of_le_one_right rate.property.1 (by linarith [rate.property.1]))
        hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) rate.property.1
      _ = _ := mul_comm _ _
  change (∫ z, (escapeCutCountError rate W a weight z)^2 ∂μ.prod ν) ≤ _
  rw [integral_prod _ hI]
  exact (integral_mono hI.integral_prod_left (integrable_const _) hB).trans_eq (by simp)

/-- Lattice cut counting at the actual separating physical bonds. -/
noncomputable def weightedSeparatingCutCount (W : Finset (PhysicalBond d))
    (a : PhysicalBond d → State d) (weight : PhysicalBond d → ℝ) (z : CutSampleSpace d) : ℝ :=
  ∑ r ∈ W, weight r * (separatedRootEvent (a r)).indicator (fun _ => 1) z

/-- Lattice cut counting restricted to the original nonreturning
geometry. -/
noncomputable def weightedEscapingCutCount (W : Finset (PhysicalBond d))
    (a : PhysicalBond d → State d) (weight : PhysicalBond d → ℝ) (z : CutSampleSpace d) : ℝ :=
  ∑ r ∈ W, weight r * (escapingCutRoot (a r)).indicator (fun _ => 1) z

/-- Finite-circuit contamination in the separating bond count is
bounded by the sum of the exact original returning-root masses. -/
theorem weightedSeparatingCutCount_error_abs_le (p : ℝ) (rate : I)
    (W : Finset (PhysicalBond d)) (a : PhysicalBond d → State d)
    (weight : PhysicalBond d → ℝ) (hw : ∀ r ∈ W, |weight r| ≤ 1) :
    (∫ z, |weightedSeparatingCutCount W a weight z - weightedEscapingCutCount W a weight z|
      ∂cutSampleLaw d p rate) ≤
      (rate : ℝ) * ∑ r ∈ W, ∫ ω, 1 - (1 - (rate : ℝ)) ^ (circuitLength (a r) ω - 1)
        ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω (a r)}) := by
  let μ := cutSampleLaw d p rate
  let _ : IsProbabilityMeasure μ := by unfold μ cutSampleLaw; infer_instance
  let ret (r : PhysicalBond d) :=
    separatedRootEvent (a r) ∩ {z : CutSampleSpace d | ¬ Nonreturning z.1 (a r)}
  have hret (r : PhysicalBond d) : MeasurableSet (ret r) :=
    (measurableSet_separatedRootEvent _).inter (measurable_fst (measurableSet_nonreturning _).compl)
  let ind (r : PhysicalBond d) := (ret r).indicator (fun _ => (1 : ℝ))
  have he (z : CutSampleSpace d) :
      weightedSeparatingCutCount W a weight z - weightedEscapingCutCount W a weight z =
        ∑ r ∈ W, weight r * ind r z := by
    unfold weightedSeparatingCutCount weightedEscapingCutCount
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← mul_sub,← escaping_separatedRoot_eq]
    by_cases h : z ∈ separatedRootEvent (a r) <;> by_cases hn : Nonreturning z.1 (a r) <;>
      simp [ind,ret,h,hn]
  have hM (r : PhysicalBond d) : Integrable (ind r) μ := (integrable_const _).indicator (hret r)
  have hI : Integrable (fun z => weightedSeparatingCutCount W a weight z -
      weightedEscapingCutCount W a weight z) μ := by
    simp_rw [he]
    exact integrable_finsetSum _ fun r _ => (hM r).const_mul (weight r)
  calc
    _ ≤ ∫ z, ∑ r ∈ W, ind r z ∂μ := by
      apply integral_mono hI.abs (integrable_finsetSum _ fun r _ => hM r)
      intro z
      change |weightedSeparatingCutCount W a weight z - weightedEscapingCutCount W a weight z| ≤ ∑ r ∈ W, ind r z
      rw [he]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro r hr
      have hn : 0 ≤ ind r z := by by_cases h : z ∈ ret r <;> simp [ind,h]
      rw [abs_mul,abs_of_nonneg hn]
      exact mul_le_of_le_one_left hn (hw r hr)
    _ = _ := by
      rw [integral_finsetSum _ (fun r _ => hM r),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [show ind r = (ret r).indicator (fun _ => (1 : ℝ)) from rfl,
        integral_indicator (hret r),setIntegral_const,smul_eq_mul,mul_one]
      exact returning_separatedRoot_real p (a r) rate

private theorem integral_abs_le_sqrt_of_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ)
    {C : ℝ} (hC : 0 ≤ C) (hb : (∫ z, (f z)^2 ∂μ) ≤ C) :
    (∫ z, |f z| ∂μ) ≤ Real.sqrt C := by
  have hv := variance_nonneg (fun z => ‖f z‖) μ
  rw [variance_eq_sub hf.norm] at hv
  have hv' : 0 ≤ (∫ z, f z ^ 2 ∂μ) - (∫ z, |f z| ∂μ)^2 := by
    simpa [Pi.pow_apply,Real.norm_eq_abs,sq_abs] using hv
  exact (Real.le_sqrt (integral_nonneg fun _ => abs_nonneg _) hC).mpr
    ((sub_nonneg.mp hv').trans hb)

/-- The signed double-source empirical count can be replaced in
original-law mean absolute value by the cut-rate multiple of the
uncut weighted nonreturning count. The contamination term is
the exact finite-circuit expression at the listed physical bonds. -/
theorem doubleSource_count_to_originalEscape_abs_le (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ)
    (W : Finset (PhysicalBond d)) (a : PhysicalBond d → State d)
    (weight : PhysicalBond d → ℝ) (ha : ∀ r ∈ W, physicalBond (a r) = r)
    (hw : ∀ r ∈ W, |weight r| ≤ 1) :
    (∫ z, |(∑ r ∈ W, weight r * (doubleSourceEvent (a r) rank).indicator (fun _ => 4) z) -
        (rate : ℝ) * ∑ r ∈ W, (if Nonreturning z.1.1 (a r) then weight r else 0)|
      ∂doubleSourceSampleLaw d p rate) ≤
      Real.sqrt (36 * ((W.card : ℝ) * (rate : ℝ))) +
      (rate : ℝ) * (∑ r ∈ W, ∫ ω, 1 - (1 - (rate : ℝ)) ^ (circuitLength (a r) ω - 1)
        ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω (a r)})) +
      Real.sqrt ((W.card : ℝ) * (rate : ℝ)) := by
  let μ := cutSampleLaw d p rate
  let ν := doubleSourceSampleLaw d p rate
  let _ : IsProbabilityMeasure ν := by unfold ν doubleSourceSampleLaw cutSampleLaw commonSignLaw; infer_instance
  have hπ : MeasurePreserving (Prod.fst : DoubleSourceSample d → _) ν μ := by
    let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
    exact measurePreserving_fst
  let X := doubleSourceCountError rank W a weight
  let Y (z : CutSampleSpace d) :=
    weightedSeparatingCutCount W a weight z - weightedEscapingCutCount W a weight z
  let Z := escapeCutCountError rate W a weight
  have hX := doubleSourceCountError_memLp p rate rank W a weight hw
  have hZ := escapeCutCountError_memLp p rate W a weight hw
  have hYi : Integrable Y μ := by
    apply Integrable.sub
    · exact integrable_finsetSum _ fun r _ =>
        ((integrable_const _).indicator (measurableSet_separatedRootEvent _)).const_mul _
    · exact integrable_finsetSum _ fun r _ =>
        ((integrable_const _).indicator (measurableSet_escapingCutRoot _)).const_mul _
  have hZi : Integrable (fun z : DoubleSourceSample d => Z z.1) ν :=
    hπ.integrable_comp_of_integrable (hZ.integrable (by norm_num))
  have hYi' : Integrable (fun z : DoubleSourceSample d => Y z.1) ν := hπ.integrable_comp_of_integrable hYi
  have he (z : DoubleSourceSample d) :
      (∑ r ∈ W, weight r * (doubleSourceEvent (a r) rank).indicator (fun _ => 4) z) -
        (rate : ℝ) * ∑ r ∈ W, (if Nonreturning z.1.1 (a r) then weight r else 0) =
          (X z + Y z.1) + Z z.1 := by
    have hEsc : weightedEscapingCutCount W a weight z.1 =
        weightedCutCount W (fun r => if Nonreturning z.1.1 (a r) then weight r else 0) z.1.2 := by
      unfold weightedEscapingCutCount weightedCutCount
      apply Finset.sum_congr rfl
      intro r hr
      have hcut : z.1 ∈ escapingCutRoot (a r) ↔ Nonreturning z.1.1 (a r) ∧ z.1.2 r = true := by
        change (Nonreturning z.1.1 (a r) ∧ z.1.2 (physicalBond (a r)) = true) ↔ _
        rw [ha r hr]
      by_cases h : Nonreturning z.1.1 (a r) <;> by_cases hc : z.1.2 r = true <;>
        simp [hcut,h,hc,cutBit]
    unfold X Y Z doubleSourceCountError escapeCutCountError
    simp only [mul_sub,Finset.sum_sub_distrib,← hEsc]
    unfold weightedSeparatingCutCount
    ring
  simp_rw [he]
  calc
    _ ≤ ∫ z, |X z| + |Y z.1| + |Z z.1| ∂ν := by
      apply integral_mono (((hX.integrable (by norm_num)).add hYi').add hZi).abs
        (((hX.integrable (by norm_num)).abs.add hYi'.abs).add hZi.abs)
      intro z
      change |(X z + Y z.1) + Z z.1| ≤ |X z| + |Y z.1| + |Z z.1|
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = (∫ z, |X z| ∂ν) + (∫ z, |Y z| ∂μ) + (∫ z, |Z z| ∂μ) := by
      have hXi : Integrable (fun z => |X z|) ν := (hX.integrable (by norm_num)).abs
      have hsum₂ := integral_add (hXi.add hYi'.abs) hZi.abs
      have hsum₁ := integral_add hXi hYi'.abs
      simp only [Pi.add_apply] at hsum₁ hsum₂
      rw [hsum₂,hsum₁]
      have hmap (g : CutSampleSpace d → ℝ) (hg : AEStronglyMeasurable g μ) :
          (∫ z, g z.1 ∂ν) = ∫ z, g z ∂μ := by
        have hh : AEStronglyMeasurable g (ν.map Prod.fst) := by rw [hπ.map_eq]; exact hg
        have ht := integral_map hπ.measurable.aemeasurable hh
        rw [hπ.map_eq] at ht
        exact ht.symm
      rw [hmap (fun z => |Y z|) hYi.abs.aestronglyMeasurable,
        hmap (fun z => |Z z|) (hZ.integrable (by norm_num)).abs.aestronglyMeasurable]
    _ ≤ _ := add_le_add (add_le_add
        (integral_abs_le_sqrt_of_sq ν hX (by positivity) (doubleSourceCountError_sq_le p rate hpos rank W a weight ha hw))
        (weightedSeparatingCutCount_error_abs_le p rate W a weight hw))
      (integral_abs_le_sqrt_of_sq μ hZ (by positivity) (escapeCutCountError_sq_le p rate W a weight hw))

/-- Translating a physical root preserves its actual first frozen
return time, including the zero value on escaping configurations. -/
theorem circuitLength_shiftState (ω : Environment d) (x : Site d) (a : State d) :
    circuitLength a (translate x ω) = circuitLength (shiftState x a) ω := by
  have he : returnTimes (translate x ω) a = returnTimes ω (shiftState x a) := by
    ext n
    change (0 < n ∧ stateAt (translate x ω) a n = a) ↔
      (0 < n ∧ stateAt ω (shiftState x a) n = shiftState x a)
    rw [← stateAt_shiftState]
    exact and_congr_right fun _ => (shiftState_injective x).eq_iff.symm
  unfold circuitLength
  rw [he]

/-- The exact contamination kernel has the same integrated value
at all physical starts in a fixed direction. -/
theorem physical_circuit_contamination_start_independent (p : ℝ) (x : Site d)
    (v : Port d) (rate : ℝ) :
    (∫ ω, 1 - (1 - rate) ^ (circuitLength (x,v) ω - 1)
      ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω (x,v)})) =
    ∫ ω, 1 - (1 - rate) ^ (circuitLength (0,v) ω - 1)
      ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω (0,v)}) := by
  let A : Set (Environment d) := {ω | ¬ Nonreturning ω (0,v)}
  have hs : shiftState x ((0,v) : State d) = (x,v) := by simp [shiftState]
  have hA : translate x ⁻¹' A = {ω | ¬ Nonreturning ω (x,v)} := by
    ext ω
    exact not_congr (by rw [← hs]; exact nonreturning_translate_iff ω x (0,v))
  have hmeas : MeasurableSet A := (measurableSet_nonreturning _).compl
  have hm := (translate_preserves p x).restrict_preimage hmeas
  rw [← hA]
  change (∫ ω, 1-(1-rate)^(circuitLength (x,v) ω-1)
      ∂((environmentLaw d p).restrict (translate x ⁻¹' A))) =
      (∫ ω, 1-(1-rate)^(circuitLength (0,v) ω-1) ∂((environmentLaw d p).restrict A))
  let g (n : ℕ) := 1-(1-rate)^(n-1)
  have hg : Measurable (g ∘ circuitLength (0,v)) :=
    (measurable_of_countable g).comp (measurable_circuitLength _)
  have he := integral_map (μ := (environmentLaw d p).restrict (translate x ⁻¹' A))
    hm.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hm.map_eq] at he
  simpa only [Function.comp_apply,g,circuitLength_shiftState,hs] using he.symm

/-- Fixed-direction form of the empirical sign-and-cut comparison,
with the phase-independent contamination coefficient made explicit. -/
theorem doubleSource_count_to_originalEscape_abs_le_fixedPort (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (v : Port d)
    (W : Finset (PhysicalBond d)) (a : PhysicalBond d → State d)
    (weight : PhysicalBond d → ℝ) (ha : ∀ r ∈ W, physicalBond (a r) = r)
    (hv : ∀ r ∈ W, (a r).2 = v) (hw : ∀ r ∈ W, |weight r| ≤ 1) :
    let ρ := ∫ ω, 1 - (1 - (rate : ℝ)) ^ (circuitLength (0,v) ω - 1)
      ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω (0,v)})
    (∫ z, |(∑ r ∈ W, weight r * (doubleSourceEvent (a r) rank).indicator (fun _ => 4) z) -
        (rate : ℝ) * ∑ r ∈ W, (if Nonreturning z.1.1 (a r) then weight r else 0)|
      ∂doubleSourceSampleLaw d p rate) ≤
      7 * Real.sqrt ((W.card : ℝ) * (rate : ℝ)) + (W.card : ℝ) * (rate : ℝ) * ρ := by
  intro ρ
  refine (doubleSource_count_to_originalEscape_abs_le p rate hpos rank W a weight ha hw).trans_eq ?_
  have hr (r : PhysicalBond d) (hr : r ∈ W) : a r = ((a r).1,v) := Prod.ext rfl (hv r hr)
  have hρ : (∑ r ∈ W, ∫ ω, 1-(1-(rate : ℝ))^(circuitLength (a r) ω-1)
        ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω (a r)})) =
        ∑ _r ∈ W, ρ := by
    apply Finset.sum_congr rfl
    intro r h
    conv_lhs => rw [hr r h]
    exact physical_circuit_contamination_start_independent p (a r).1 v rate
  rw [hρ,Finset.sum_const,nsmul_eq_mul,Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 36)]
  rw [show Real.sqrt (36 : ℝ) = 6 by rw [show (36 : ℝ) = 6^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]]
  ring

end LorentzMirror.Homogenization
