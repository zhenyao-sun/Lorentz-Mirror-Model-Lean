module

public import Lorentz.ExposureGoodCellProbability
public import Lorentz.NominatedAllScaleInputs

@[expose] public section

namespace Lorentz.Exposure

open MeasureTheory ArmCollisionSums ProbabilityTheory
open scoped ENNReal

/-- The Bernoulli parameter of one exponential lifetime at the sampling time. -/
noncomputable def lifetimeRetention (time : ℝ) (hTime : 0 ≤ time) : Set.Icc (0 : ℝ) 1 :=
  ⟨Real.exp (-time), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hTime)⟩

private theorem measurable_lifetimeKeep (time : ℝ) :
    Measurable (fun t : ℝ ↦ decide (time < t)) := by
  have he : (fun t : ℝ ↦ decide (time < t)) = fun t : ℝ ↦ if time < t then true else false := by
    funext t
    by_cases h : time < t <;> simp [h]
  rw [he]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

private theorem expMeasure_map_lifetimeKeep (time : ℝ) (hTime : 0 ≤ time) :
    (expMeasure 1).map (fun t ↦ decide (time < t)) =
      ProbabilityTheory.bernoulliMeasure true false (lifetimeRetention time hTime) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hm := measurable_lifetimeKeep time
  let : IsProbabilityMeasure ((expMeasure 1).map (fun t ↦ decide (time < t))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hTrue : (expMeasure 1).map (fun t ↦ decide (time < t)) {true} =
      ENNReal.ofReal (Real.exp (-time)) := by
    rw [Measure.map_apply hm (measurableSet_singleton _)]
    have he : (fun t ↦ decide (time < t)) ⁻¹' ({true} : Set Bool) = Set.Ioi time := by
      ext t
      simp
    rw [he]
    have h := expMeasure_tail (by norm_num : (0 : ℝ) < 1) hTime
    rw [one_mul, measureReal_def] at h
    rw [← h, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hBer : ProbabilityTheory.bernoulliMeasure true false (lifetimeRetention time hTime) {true} =
      ENNReal.ofReal (Real.exp (-time)) := by
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      (by simp) (by simp)]
    rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
    rfl
  apply Measure.ext_of_singleton
  intro b
  cases b
  · rw [show ({false} : Set Bool) = {true}ᶜ by ext x; cases x <;> simp]
    rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
      measure_compl (measurableSet_singleton _) (measure_ne_top _ _), hTrue, hBer]
    simp only [measure_univ]
  · exact hTrue.trans hBer.symm

theorem measurable_potentialAnchorMask {ι : Type*} (time : ℝ) :
    Measurable (potentialAnchorMask (ι := ι) time) := by
  exact Measurable.of_eval fun i ↦
    (measurable_lifetimeKeep time).comp (measurable_pi_apply (Sum.inl i : ι ⊕ ι))

/-- The actual lifetime mask is independent Bernoulli thinning, including
centers whose nomination was empty or became ineligible. -/
theorem clockLaw_map_potentialAnchorMask {ι : Type*} [Fintype ι] (time : ℝ) (hTime : 0 ≤ time) :
    (clockLaw ι).map (potentialAnchorMask time) = thinningLaw ι (lifetimeRetention time hTime) := by
  let life := fun v : ι ⊕ ι → ℝ ↦ fun i : ι ↦ v (.inl i)
  let B := fun t : ι → ℝ ↦ fun i : ι ↦ decide (time < t i)
  have hLife : Measurable life := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hB : Measurable B := Measurable.of_eval fun _ ↦ (measurable_lifetimeKeep time).comp (measurable_pi_apply _)
  let rates := fun i : ι ⊕ ι ↦ expMeasure (exposureClockRate i)
  let : ∀ i, IsProbabilityMeasure (rates i) :=
    fun i ↦ isProbabilityMeasure_expMeasure (by cases i <;> norm_num [exposureClockRate])
  have hLifeMap : (clockLaw ι).map life = Measure.pi (fun _ : ι ↦ expMeasure 1) := by
    let split := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι ↦ ℝ)
    have hp := (measurePreserving_sumPiEquivProdPi rates).map_eq
    change (Measure.pi rates).map split =
      (Measure.pi fun i : ι ↦ rates (.inl i)).prod (Measure.pi fun i : ι ↦ rates (.inr i)) at hp
    change (Measure.pi rates).map (Prod.fst ∘ split) = _
    calc
      _ = ((Measure.pi rates).map split).map Prod.fst := (Measure.map_map measurable_fst split.measurable).symm
      _ = _ := by rw [hp, Measure.map_fst_prod, measure_univ, one_smul]; rfl
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let : ∀ _ : ι, IsProbabilityMeasure ((expMeasure 1).map (fun t ↦ decide (time < t))) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff (measurable_lifetimeKeep time).aemeasurable).mpr inferInstance
  change (clockLaw ι).map (B ∘ life) = _
  rw [← Measure.map_map hB hLife, hLifeMap,
    Measure.pi_map_pi (μ := fun _ : ι ↦ expMeasure 1) (f := fun _ t ↦ decide (time < t))
      (fun _ ↦ (measurable_lifetimeKeep time).aemeasurable)]
  simp only [thinningLaw, expMeasure_map_lifetimeKeep time hTime]

theorem finiteExposureLaw_map_lifetime_retained {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (time : ℝ) (hTime : 0 ≤ time) :
    (finiteExposureLaw sites exterior tile q hq c hcap).map
      (fun z ↦ ((z.1, z.2.1), potentialAnchorMask time z.2.2)) =
      (fieldNominationLaw sites exterior tile q hq c hcap).prod
        (thinningLaw ι (lifetimeRetention time hTime)) := by
  let μ := finiteExposureLaw sites exterior tile q hq c hcap
  let ν := fieldNominationLaw sites exterior tile q hq c hcap
  let F := (sites → Pairing) × (ι → Option Vertex)
  let assoc : F × (ι ⊕ ι → ℝ) ≃ᵐ ExposureOutcome ι sites := MeasurableEquiv.prodAssoc
  have hμ : μ.map assoc.symm = ν.prod (clockLaw ι) :=
    finiteExposureLaw_clock_first sites exterior tile q hq c hcap
  change μ.map (Prod.map id (potentialAnchorMask time) ∘ assoc.symm) = _
  rw [← Measure.map_map (measurable_id.prodMap (measurable_potentialAnchorMask time)) assoc.symm.measurable,
    hμ, ← Measure.map_prod_map ν (clockLaw ι) measurable_id (measurable_potentialAnchorMask time),
    Measure.map_id, clockLaw_map_potentialAnchorMask time hTime]

/-- Erasing the clocks after reading their lifetime mask leaves
exactly the independently thinned field-and-nomination law needed
by the physical terminal moment. -/
theorem integral_sampleTerminalMoment_eq_thinning {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (inside core : Finset Vertex) (time : ℝ) (hTime : 0 ≤ time) :
    let μ := finiteExposureLaw sites exterior tile q hq c hcap
    (∫ z, terminalMoment exterior inside core (z, potentialAnchorMask time z.2.2) ∂μ) =
      ∫ z, terminalMoment exterior inside core z ∂(μ.prod (thinningLaw ι (lifetimeRetention time hTime))) := by
  let μ := finiteExposureLaw sites exterior tile q hq c hcap
  let ν := fieldNominationLaw sites exterior tile q hq c hcap
  let F := (sites → Pairing) × (ι → Option Vertex)
  let assoc : F × (ι ⊕ ι → ℝ) ≃ᵐ ExposureOutcome ι sites := MeasurableEquiv.prodAssoc
  let strip (z : ExposureOutcome ι sites) : F := (z.1, z.2.1)
  let ρ := thinningLaw ι (lifetimeRetention time hTime)
  let H (z : F × (ι → Bool)) : ℝ :=
    ∑ a ∈ terminals inside (fill sites exterior z.1.1),
      (retainedCount core (fill sites exterior z.1.1) z.1.2 z.2 a : ℝ)^2
  have hH : Measurable H := measurable_of_countable _
  have hstrip : Measurable strip := measurable_fst.prodMk measurable_snd.fst
  have hm : Measurable (fun z : ExposureOutcome ι sites ↦ (strip z, potentialAnchorMask time z.2.2)) :=
    hstrip.prodMk ((measurable_potentialAnchorMask time).comp measurable_snd.snd)
  have hμ : μ.map assoc.symm = ν.prod (clockLaw ι) :=
    finiteExposureLaw_clock_first sites exterior tile q hq c hcap
  have hstripMap : μ.map strip = ν := by
    change μ.map (Prod.fst ∘ assoc.symm) = _
    rw [← Measure.map_map measurable_fst assoc.symm.measurable, hμ, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hmaskMap : μ.map (fun z : ExposureOutcome ι sites ↦ (strip z, potentialAnchorMask time z.2.2)) =
      ν.prod ρ := finiteExposureLaw_map_lifetime_retained sites exterior tile q hq c hcap time hTime
  have hprod : (μ.prod ρ).map (Prod.map strip id) = ν.prod ρ := by
    rw [← Measure.map_prod_map μ ρ hstrip measurable_id, hstripMap, Measure.map_id]
  calc
    _ = ∫ x, H x ∂(ν.prod ρ) := by
      rw [← hmaskMap, integral_map hm.aemeasurable hH.aestronglyMeasurable]
      rfl
    _ = _ := by
      rw [← hprod, integral_map (hstrip.prodMap measurable_id).aemeasurable hH.aestronglyMeasurable]
      rfl

/-- The actual clock-thinned terminal moment has the all-scale collision
bound for the observed physical grid. -/
theorem exists_finiteExposureLaw_sampleTerminalMoment_bound (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {tiles sites : Finset Vertex} (exterior : Config) (inside core : Finset Vertex),
        core ⊆ inside →
      ∀ (anchor centre : Vertex) (Q : tiles → NominationSquare) (cap : tiles → ℕ)
        (mass : ℝ≥0∞)
        (hcap : ∀ (f : sites → Pairing) i,
          (∑ y ∈ ((Q i).nominationTile (cap i)).sites,
            ((Q i).nominationTile (cap i)).siteMass q mass (fill sites exterior f) y) ≤ 1)
        (time : ℝ) (_ : 0 ≤ time) {b a : ℕ}, 1 ≤ b → b ≤ a →
        tiles ⊆ square 0 (2 ^ (a - b)) → inside ⊆ square centre (8 * 2 ^ a) →
        (∀ i, (Q i).rectangle.vertices ⊆ square (tileCenter anchor b i) (2 ^ b)) →
        (∀ i, 4 ≤ (Q i).size) →
        (∀ i : tiles, square (tileCenter anchor b i) (2 ^ (a + 8)) ⊆ sites) →
        ∀ U : ℝ, 0 ≤ U → Real.exp (-time) * ((2 : ℝ)^a / 2^b)^2 ≤ U * κ q hq a →
        let tile (i : tiles) := (Q i).nominationTile (cap i)
        (∫ z, terminalMoment exterior inside core (z, potentialAnchorMask time z.2.2)
          ∂finiteExposureLaw sites exterior tile q hq mass hcap) ≤ M * (U + U^2) * κ q hq a := by
  obtain ⟨M, hM, h⟩ := exists_nominated_thinned_terminalMoment_bound q hq
  refine ⟨M, hM, ?_⟩
  intro tiles sites exterior inside core hcore anchor centre Q cap mass hcap time hTime b a hb hba
    hgrid hcut hTile hWidth hsites U hU hthin
  dsimp only
  rw [integral_sampleTerminalMoment_eq_thinning _ _ _ _ _ _ _ _ _ _ hTime]
  exact h exterior inside core hcore anchor centre Q cap mass hcap (lifetimeRetention time hTime) hb hba
    hgrid hcut hTile hWidth hsites U hU hthin

theorem integrable_sampleTerminalMoment {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (μ : Measure (ExposureOutcome ι sites)) [IsFiniteMeasure μ]
    (exterior : Config) (inside core : Finset Vertex) (time : ℝ) :
    Integrable (fun z ↦ terminalMoment exterior inside core (z, potentialAnchorMask time z.2.2)) μ := by
  let F := (sites → Pairing) × (ι → Option Vertex) × (ι → Bool)
  let G (z : F) : ℝ :=
    ∑ a ∈ terminals inside (fill sites exterior z.1),
      (retainedCount core (fill sites exterior z.1) z.2.1 z.2.2 a : ℝ)^2
  let read (z : ExposureOutcome ι sites) : F := (z.1, z.2.1, potentialAnchorMask time z.2.2)
  have hm : Measurable read := measurable_fst.prodMk (measurable_snd.fst.prodMk
    ((measurable_potentialAnchorMask time).comp measurable_snd.snd))
  have hg : Measurable G := measurable_of_countable _
  apply Integrable.of_mem_Icc (X := G ∘ read) (a := 0)
    (b := (Fintype.card (CutStub inside) : ℝ) * (Fintype.card ι : ℝ)^2)
    (hg.comp hm).aemeasurable
  filter_upwards with z
  have hb (a : CutStub inside) : (retainedCount core (fill sites exterior z.1) z.2.1
      (potentialAnchorMask time z.2.2) a : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Finset.card_le_univ _
  change 0 ≤ G (read z) ∧ G (read z) ≤ _
  refine ⟨Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _), ?_⟩
  dsimp [G, read]
  calc
    _ ≤ ∑ _a ∈ terminals inside (fill sites exterior z.1), (Fintype.card ι : ℝ)^2 :=
      Finset.sum_le_sum fun a _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (hb a) 2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (sq_nonneg _)

end Lorentz.Exposure
