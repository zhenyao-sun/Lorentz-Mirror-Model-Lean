module

public import Lorentz.Transport.InitialWireGeometry

@[expose] public section

namespace Lorentz.Transport

open Classical Exposure Geometry Network Network.ExposedWire Network.PhysicalEnergy
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The orientation chosen for the ordinary wire count depends only on
the stopped trace. The complete count is unchanged by filling outside
the inactive interior of the cut. -/
theorem longWireCount_congr_inactive {inside active : Finset Vertex} {ω ω' : Config}
    (h : ∀ x ∈ spliceInterior inside active, ω x = ω' x) (threshold : ℝ) :
    longWireCount inside active ω threshold = longWireCount inside active ω' threshold := by
  let e : Wires inside active ω ≃ Wires inside active ω' := by
    have he := otherIndex_agree_inactive h
    exact Equiv.subtypeEquivRight (fun i ↦ by rw [he])
  let P (η : Config) (a : Wires inside active η) :=
    ¬ diameterAtMost threshold ((endEquiv η (a,false)).trace η)
  have he (a : Wires inside active ω) : P ω a ↔ P ω' (e a) := by
    have ha : endEquiv ω (a,false) = endEquiv ω' (e a,false) := rfl
    dsimp only [P]
    rw [← ha, WireEnd.trace_eq_of_agree_inactive _ h]
  unfold longWireCount
  exact Finset.card_bij (fun a _ ↦ e a)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he a).mp (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ heq ↦ e.injective heq)
    (fun a ha ↦ ⟨e.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (he (e.symm a)).mpr (by simpa only [e.apply_symm_apply] using (Finset.mem_filter.mp ha).2)⟩,
      e.apply_symm_apply a⟩)

theorem longWireCount_eq_zero_of_cutDiameter {origin : Vertex} {R : ℕ}
    (active : Finset Vertex) (ω : Config) {threshold : ℝ}
    (h : 3 * (2 * (R : ℝ) + 1) ≤ threshold) :
    longWireCount (square origin R) active ω threshold = 0 := by
  unfold longWireCount
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_false_of_mem
  intro wire _
  have hdiam := wire_diameter_cap (endEquiv ω (wire,false)) ω
  exact fun hfail ↦ hfail (fun d hd e he p hp t ht ↦
    (hdiam d hd e he p hp t ht).trans h)

theorem sampledActiveVertices_eq_sampledCutActive {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (D : ClockTest ι) (exterior : Config) (cut : Finset Vertex) (z : ExposureOutcome ι sites) :
    sampledActiveVertices Finset.univ z.2.2 D.distance D.threshold D.start D.time D.alpha
      z.2.1 (fill sites exterior z.1) cut = sampledCutActive D exterior cut z := by
  ext x
  rw [sampledCutActive, mem_entranceActiveVertices]
  simp only [Finset.notMem_empty, not_false_eq_true, true_and, activeAnchorMask_eq_true]
  constructor
  · intro hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    have hi' := (Finset.mem_filter.mp hi).2
    obtain ⟨v, _, hnom, _⟩ := hi'.2
    rw [hnom] at hx
    exact ⟨i, hi', hnom.trans (congrArg some (Finset.mem_singleton.mp hx).symm)⟩
  · rintro ⟨i,hi,hnom⟩
    change z.2.1 i = some x at hnom
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, by simp [hnom]⟩

/-- Push the long-wire count through the exact finite energy law, including
its restricted physical filling and its own cut-return activity test. -/
theorem ofReal_physicalEnergyLaw_longCount_eq {ι : Type*} [Fintype ι]
    (sites cut : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (D : ClockTest ι) (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) (threshold : ℝ) :
    let μ := finiteExposureLaw sites exterior tile q hq mass hcap
    let ν := physicalEnergyLaw sites cut exterior tile q hq mass hcap Finset.univ
      D.distance D.threshold D.start D.time D.alpha
    ENNReal.ofReal (∫ a, a.longCount exterior threshold ∂ν) =
      ∫⁻ z, (longWireCount cut (sampledCutActive D exterior cut z)
        (fill sites exterior z.1) threshold : ℝ≥0∞) ∂μ := by
  intro μ ν
  let f : SquareSample cut → ℝ := fun a ↦ a.longCount exterior threshold
  let read := SquareSample.fromExposure sites cut exterior Finset.univ
    D.distance D.threshold D.start D.time D.alpha
  have hm : Measurable read :=
    SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _ hTime hmono hg hα
  let _ : IsProbabilityMeasure ν :=
    physicalEnergyLaw_probability _ _ _ _ _ _ _ _ _ _ _ _ _ _ hTime hmono hg hα
  have hf := SquareSample.integrable (μ := ν) f
  apply (ofReal_integral_eq_lintegral_ofReal hf
    (Filter.Eventually.of_forall fun a ↦ Nat.cast_nonneg _)).trans
  change (∫⁻ a, ENNReal.ofReal (f a) ∂Measure.map read μ) = _
  rw [lintegral_map ((measurable_of_finite f).ennreal_ofReal) hm]
  apply lintegral_congr
  intro z
  have ha : (read z).active = sampledCutActive D exterior cut z := by
    rw [SquareSample.fromExposure_active_eq, sampledActiveVertices_eq_sampledCutActive]
  have he : longWireCount cut (read z).active ((read z).field exterior) threshold =
      longWireCount cut (sampledCutActive D exterior cut z) (fill sites exterior z.1) threshold := by
    rw [← ha]
    apply longWireCount_congr_inactive _ threshold
    intro x hx
    exact SquareSample.fromExposure_field_eq_of_mem _ _ _ _ _ _ _ _ _ _
      (Finset.mem_sdiff.mp hx).1
  unfold f SquareSample.longCount
  rw [ENNReal.ofReal_natCast, he]

/-- For bounded depths the packing estimate directly bounds the mean
under the actual finite law. All packing windows read iid pairings. -/
theorem finiteExposureLaw_sampleEntranceMean_le_packing {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (D : ClockTest ι) (origin : Vertex) {R depth : ℕ} (hd : depth ≤ R) (u : ℕ)
    (hu : 4*2^u ≤ depth)
    (hcover : ∀ j ∈ wireCoverCenters origin R (8 * (2^u-1)), square j (8*2^u+1) ⊆ sites)
    (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    sampleEntranceMean (finiteExposureLaw sites exterior tile q hq mass hcap) D exterior
      origin R depth ≤ 2 * (wireCoverCenters origin R (8 * (2^u-1))).card * κ q hq u := by
  let μ := finiteExposureLaw sites exterior tile q hq mass hcap
  let p := (2 : ℕ)^u
  let cover := wireCoverCenters origin R (8*(p-1))
  let X (j : Vertex) (ω : Config) :=
    (packingNumber ω (square j (8*p+1)) (squarePoints j (8*p)) (p : ℝ) : ℝ)
  have hx (j : Vertex) (ω : Config) : X j ω = scalePacking (translateConfig j ω) u := by
    simpa only [X, zero_add, scalePacking, p, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : ℕ ↦ (n : ℝ))
        (CenteredMean.packingNumber_translate_square j 0 ω (8*p) (p : ℝ))
  have hI (j : Vertex) : Integrable (fun z : ExposureOutcome ι sites ↦ X j (fill sites exterior z.1)) μ := by
    let Z (x : sites → Pairing) := X j (fill sites exterior x)
    have hZ : Integrable Z (μ.map Prod.fst) := Integrable.of_finite
    simpa only [Z, Function.comp_def] using hZ.comp_aemeasurable
      (measurable_fst : Measurable (Prod.fst : ExposureOutcome ι sites → (sites → Pairing))).aemeasurable
  have hμ (j : Vertex) (hj : j ∈ cover) :
      (∫ z : ExposureOutcome ι sites, X j (fill sites exterior z.1) ∂μ) ≤ κ q hq u := by
    have hlocal (ω : Config) : X j (fill sites exterior (sites.restrict ω)) = X j ω := by
      have hagree : ∀ x ∈ square j (8*p+1), fill sites exterior (sites.restrict ω) x = ω x := by
        intro x hmem
        simp only [fill, dite_eq_left (hcover j hj hmem), Finset.restrict]
      unfold X
      rw [packingNumber_congr hagree]
    rw [integral_finiteExposureLaw_physical_local sites exterior tile q hq mass hcap _ hlocal]
    simp only [hx]
    have hm : Measurable (translateConfig j) := .of_eval fun v ↦ measurable_pi_apply (v+j)
    rw [← integral_map hm.aemeasurable (integrable_scalePacking _ _).aestronglyMeasurable,
      iidLaw_translate, κ]
    linarith
  let active (z : ExposureOutcome ι sites) : Set Vertex :=
    entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅
  have hBound (z : ExposureOutcome ι sites) :
      (depthEntranceCount origin R depth (fill sites exterior z.1) (active z) : ℝ) ≤
        2 * ∑ j ∈ cover, X j (fill sites exterior z.1) := by
    simp only [hx]
    exact_mod_cast depthEntranceCount_le_translatedScalePacking hd u hu
      (fill sites exterior z.1) (active z)
  have hCount := (memLp_sampleDepthEntranceCount μ D exterior origin R depth hTime hmono hg hα).integrable
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hSum : Integrable (fun z : ExposureOutcome ι sites ↦ ∑ j ∈ cover, X j (fill sites exterior z.1)) μ :=
    integrable_finsetSum _ fun j _ ↦ hI j
  have hDom := hSum.const_mul (2 : ℝ)
  calc
    _ ≤ ∫ z : ExposureOutcome ι sites, 2 * ∑ j ∈ cover, X j (fill sites exterior z.1) ∂μ :=
      integral_mono hCount hDom hBound
    _ ≤ 2 * ∑ _j ∈ cover, κ q hq u := by
      rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hI j]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hμ) (by norm_num)
    _ = _ := by simp only [cover, p, Finset.sum_const, nsmul_eq_mul, mul_assoc]

end Lorentz.Transport
