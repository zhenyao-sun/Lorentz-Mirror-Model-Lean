import LorentzMirror.Homogenization.RareRoot.EscapeCutCount

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical unitInterval Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

/-- The discrete mass limit for the actual double-source measure in
one physical direction. Rates and lattice weights may vary together.
The normalization is the expected number of physical cuts in the
window, and the limiting deterministic weight is the original escape
probability. -/
theorem doubleSourceCount_average_tendsto (p : ℝ) (v : Port d)
    (rate : ℕ → I) (hpos : ∀ k, 0 < (rate k : ℝ))
    (hRate : Tendsto (fun k => (rate k : ℝ)) atTop (𝓝[>] 0))
    (rank : State d → ℕ) (W : ℕ → Finset (PhysicalBond d))
    (a : ℕ → PhysicalBond d → State d) (weight : ℕ → PhysicalBond d → ℝ)
    (ha : ∀ k r, r ∈ W k → physicalBond (a k r) = r)
    (hv : ∀ k r, r ∈ W k → (a k r).2 = v)
    (hw : ∀ k r, r ∈ W k → |weight k r| ≤ 1)
    (hW : Tendsto (fun k => (W k).card) atTop atTop)
    (hCount : Tendsto (fun k => ((W k).card : ℝ) * (rate k : ℝ)) atTop atTop) :
    let θ := (environmentLaw d p).real {ω | Nonreturning ω (0,v)}
    Tendsto (fun k =>
      (∫ z, |(∑ r ∈ W k, weight k r * (doubleSourceEvent (a k r) rank).indicator (fun _ => 4) z) -
          (rate k : ℝ) * θ * (∑ r ∈ W k, weight k r)| ∂doubleSourceSampleLaw d p (rate k)) /
        (((W k).card : ℝ) * (rate k : ℝ))) atTop (𝓝 0) := by
  intro θ
  let N (k : ℕ) := ((W k).card : ℝ) * (rate k : ℝ)
  let site (k : ℕ) (r : PhysicalBond d) := (a k r).1
  have hinj (k : ℕ) : Set.InjOn (site k) (W k : Set (PhysicalBond d)) := by
    intro x hx y hy h
    have hab : a k x = a k y := Prod.ext h ((hv k x hx).trans (hv k y hy).symm)
    rw [← ha k x hx,← ha k y hy,hab]
  let V (k : ℕ) := (W k).image (site k)
  have hcard (k : ℕ) : (V k).card = (W k).card := Finset.card_image_of_injOn (hinj k)
  let u (k : ℕ) (x : Site d) := weight k (Function.invFunOn (site k) (W k : Set _) x)
  have hu (k : ℕ) (r : PhysicalBond d) (hr : r ∈ W k) : u k (site k r) = weight k r := by
    unfold u
    rw [(hinj k).leftInvOn_invFunOn hr]
  have huN (k : ℕ) (x : Site d) (hx : x ∈ V k) : |u k x| ≤ 1 := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    rw [hu k r hr]
    exact hw k r hr
  have hV : Tendsto (fun k => (V k).card) atTop atTop := by simp_rw [hcard]; exact hW
  let E (k : ℕ) (ω : Environment d) := originalEscapeCountError p v (V k) (u k) ω
  have hE : Tendsto (fun k => (∫ ω, |E k ω| ∂environmentLaw d p) / ((W k).card : ℝ))
      atTop (𝓝 0) := by
    simpa only [E,hcard] using originalEscapeCountError_average_tendsto p v V u hV huN
  have hEq (k : ℕ) (ω : Environment d) :
      E k ω = (∑ r ∈ W k, if Nonreturning ω (a k r) then weight k r else 0) -
        θ * ∑ r ∈ W k, weight k r := by
    unfold E originalEscapeCountError V
    rw [Finset.sum_image (hinj k)]
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hu k r hr]
    have hs : (site k r,v) = a k r := Prod.ext rfl (hv k r hr).symm
    rw [hs]
    by_cases h : Nonreturning ω (a k r) <;> simp [h,θ] <;> ring
  let ρ (k : ℕ) := ∫ ω, 1 - (1 - (rate k : ℝ)) ^ (circuitLength (0,v) ω - 1)
    ∂((environmentLaw d p).restrict {ω | ¬ Nonreturning ω (0,v)})
  have hρ : Tendsto ρ atTop (𝓝 0) :=
    (physical_circuit_contamination_tendsto_zero p (0,v)).comp hRate
  have hN : ∀ᶠ k in atTop, 0 < N k := hCount.eventually (eventually_gt_atTop (0 : ℝ))
  have hdec : Tendsto (fun k => 7 * (Real.sqrt (N k))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hCount)).const_mul (7 : ℝ)
  let diff (k : ℕ) (z : DoubleSourceSample d) :=
    (∑ r ∈ W k, weight k r * (doubleSourceEvent (a k r) rank).indicator (fun _ => 4) z) -
      (rate k : ℝ) * ∑ r ∈ W k, (if Nonreturning z.1.1 (a k r) then weight k r else 0)
  have hBound (k : ℕ) :
      (∫ z, |diff k z| ∂doubleSourceSampleLaw d p (rate k)) ≤
        7 * Real.sqrt (N k) + N k * ρ k :=
    doubleSource_count_to_originalEscape_abs_le_fixedPort p (rate k) (hpos k) rank v
      (W k) (a k) (weight k) (ha k) (hv k) (hw k)
  have hInd (k : ℕ) :
      MeasurePreserving (fun z : DoubleSourceSample d => z.1.1)
        (doubleSourceSampleLaw d p (rate k)) (environmentLaw d p) := by
    let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
    let _ : IsProbabilityMeasure (latticeCutLaw d (rate k)) := by unfold latticeCutLaw; infer_instance
    exact measurePreserving_fst.comp measurePreserving_fst
  have hIntE (k : ℕ) : Integrable (E k) (environmentLaw d p) := by
    unfold E originalEscapeCountError
    exact integrable_finsetSum _ fun r _ =>
      (((integrable_const (1 : ℝ)).indicator (measurableSet_nonreturning _)).sub
        (integrable_const θ)).const_mul _
  have hIntD (k : ℕ) : Integrable (diff k) (doubleSourceSampleLaw d p (rate k)) := by
    let _ : IsProbabilityMeasure (doubleSourceSampleLaw d p (rate k)) := by
      unfold doubleSourceSampleLaw cutSampleLaw commonSignLaw latticeCutLaw
      infer_instance
    unfold diff
    apply Integrable.sub
    · exact integrable_finsetSum _ fun r _ =>
        ((integrable_const (4 : ℝ)).indicator (measurableSet_doubleSourceEvent _ _)).const_mul _
    · apply Integrable.const_mul
      exact integrable_finsetSum _ fun r _ =>
        (integrable_const _).indicator (measurable_fst (measurable_fst (measurableSet_nonreturning _)))
  have hUpper : ∀ᶠ k in atTop,
      (∫ z, |(∑ r ∈ W k, weight k r * (doubleSourceEvent (a k r) rank).indicator (fun _ => 4) z) -
        (rate k : ℝ) * θ * ∑ r ∈ W k, weight k r| ∂doubleSourceSampleLaw d p (rate k)) / N k ≤
      (7 * (Real.sqrt (N k))⁻¹ + ρ k) +
        (∫ ω, |E k ω| ∂environmentLaw d p) / ((W k).card : ℝ) := by
    filter_upwards [hN] with k hk
    let μ := doubleSourceSampleLaw d p (rate k)
    have hEm : (∫ z, |E k z.1.1| ∂μ) = ∫ ω, |E k ω| ∂environmentLaw d p := by
      have hm := hInd k
      have hh : AEStronglyMeasurable (fun ω => |E k ω|)
          (μ.map (fun z : DoubleSourceSample d => z.1.1)) := by
        rw [hm.map_eq]
        exact (hIntE k).abs.aestronglyMeasurable
      have ht := integral_map hm.measurable.aemeasurable hh
      rw [hm.map_eq] at ht
      exact ht.symm
    have hEi : Integrable (fun z : DoubleSourceSample d => E k z.1.1) μ :=
      (hInd k).integrable_comp_of_integrable (hIntE k)
    have hpoint (z : DoubleSourceSample d) :
        (∑ r ∈ W k, weight k r * (doubleSourceEvent (a k r) rank).indicator (fun _ => 4) z) -
        (rate k : ℝ) * θ * ∑ r ∈ W k, weight k r = diff k z + (rate k : ℝ) * E k z.1.1 := by
      rw [hEq]
      unfold diff
      ring
    simp_rw [hpoint]
    have hsum : (∫ z, |diff k z + (rate k : ℝ) * E k z.1.1| ∂μ) ≤
        (∫ z, |diff k z| ∂μ) + (rate k : ℝ) * ∫ ω, |E k ω| ∂environmentLaw d p := by
      have hi := integral_add (hIntD k).abs (hEi.abs.const_mul (rate k : ℝ))
      rw [← hEm,← integral_const_mul,← hi]
      apply integral_mono ((hIntD k).add (hEi.const_mul _)).abs
        ((hIntD k).abs.add (hEi.abs.const_mul _))
      intro z
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul,abs_of_pos (hpos k)]
      rfl
    refine (div_le_div_of_nonneg_right (hsum.trans (add_le_add (hBound k) le_rfl)) hk.le).trans_eq ?_
    have hk' : 0 < Real.sqrt (N k) := Real.sqrt_pos.2 hk
    have hc : 0 < ((W k).card : ℝ) := by
      by_contra! h
      exact (not_le_of_gt hk) (mul_nonpos_of_nonpos_of_nonneg h (hpos k).le)
    rw [add_div,add_div]
    have h₁ : 7 * Real.sqrt (N k) / N k = 7 * (Real.sqrt (N k))⁻¹ := by
      conv_lhs => congr; skip; rw [← Real.sq_sqrt hk.le]
      field_simp [hk'.ne']
      rw [Real.sqrt_sq hk'.le]
      nlinarith [Real.sq_sqrt hk.le]
    rw [h₁,mul_div_cancel_left₀ _ hk.ne']
    congr 1
    dsimp [N]
    field_simp [(hpos k).ne',hc.ne']
  have htotal := (hdec.add hρ).add hE
  rw [add_zero,add_zero] at htotal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htotal ?_ hUpper
  exact Eventually.of_forall fun k => div_nonneg (integral_nonneg fun _ => abs_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (hpos k).le)

end LorentzMirror.Homogenization
