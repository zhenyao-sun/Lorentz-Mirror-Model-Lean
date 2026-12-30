module

public import Lorentz.ExposureEntranceIteration
public import Lorentz.ExposureNominatedInputs
public import Lorentz.ExposureTileRestriction
public import Lorentz.EntranceRouteUniform

@[expose] public section

namespace Lorentz.Exposure

open Classical MeasureTheory ProbabilityTheory ArmCollisionSums
open scoped ENNReal

private theorem measurable_sampleAnchorLossCounts {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (D : ClockTest ι) (exterior : Config) (center : Vertex) (step seed large : ℕ)
    (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold) :
    (Measurable fun z : ExposureOutcome ι sites ↦
      ((anchorArmLoss center step seed large (entranceSampleTest D exterior z) z.2.2).card : ℝ≥0∞)) ∧
    (Measurable fun z : ExposureOutcome ι sites ↦
      ((anchorEligibilityLoss center step seed (entranceSampleTest D exterior z) z.2.2).card : ℝ≥0∞)) := by
  let Ω := ExposureOutcome ι sites
  let raw := entranceSampleTest (sites := sites) D exterior
  let E := sampleSeedAnchorEvent (ι := ι) (sites := sites) exterior center step seed D.time
  have hE (i : ι) : MeasurableSet (E i) := measurableSet_sampleSeedAnchorEvent exterior center step seed D.time i
  have hSeed (z : Ω) (i : ι) : i ∈ potentialSeedAnchors center step seed (raw z) z.2.2 ↔ z ∈ E i := by
    simp only [potentialSeedAnchors, Finset.mem_filter, Finset.mem_univ, true_and]
    change (decide (D.time < z.2.2 (.inl i)) = true ∧
      ∃ x ∈ entranceAnchorCore center step, z.2.1 i = some x ∧ ¬ blankReturn (fill sites exterior z.1) x seed) ↔
      D.time < z.2.2 (.inl i) ∧
        ∃ x ∈ entranceAnchorCore center step, z.2.1 i = some x ∧ ¬ blankReturn (fill sites exterior z.1) x seed
    by_cases h : D.time < z.2.2 (.inl i) <;> simp [h]
  let F (i : ι) : Set ((sites → Pairing) × Option Vertex) :=
    {z | ∃ x, z.2 = some x ∧ blankReturn (fill sites exterior z.1) x large}
  let read (i : ι) (z : Ω) := (z.1, z.2.1 i)
  have hR (i : ι) : Measurable (read i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.fst)
  let elig (i : ι) : Set (ι ⊕ ι → ℝ) := {v |
    Eligible (fun j ↦ v (.inl j)) D.distance D.threshold (fun j ↦ v (.inr j)) D.start D.time i}
  have hElig (i : ι) : MeasurableSet (elig i) := measurableSet_entrance_eligible D hTime hmono i
  have hCard (S : Ω → Finset ι) (H : ι → Set Ω) (hH : ∀ i, MeasurableSet (H i))
      (hMem : ∀ z i, i ∈ S z ↔ z ∈ H i) :
      Measurable fun z ↦ ((S z).card : ℝ≥0∞) := by
    have he (z : Ω) : ((S z).card : ℝ≥0∞) = ∑ i, (H i).indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
      rw [show S z = Finset.univ.filter (fun i ↦ z ∈ H i) from
        Finset.ext fun i ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hMem z i]
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : z ∈ H i <;> simp [h, Set.indicator_of_mem, Set.indicator_of_notMem]
    rw [funext he]
    exact Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hH i)
  constructor
  · apply hCard _ (fun i ↦ E i ∩ read i ⁻¹' F i) (fun i ↦ (hE i).inter
      (hR i (F i).to_countable.measurableSet))
    intro z i
    rw [anchorArmLoss, Finset.mem_filter, hSeed]
    rfl
  · apply hCard _ (fun i ↦ E i ∩ (fun z : Ω ↦ z.2.2) ⁻¹' (elig i)ᶜ)
      (fun i ↦ (hE i).inter ((measurable_snd.comp measurable_snd) (hElig i).compl))
    intro z i
    rw [anchorEligibilityLoss, Finset.mem_sdiff, hSeed]
    simp only [entranceEligibleCenters, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_compl_iff, elig, Set.mem_ofPred_eq]
    rfl

private theorem real_tail_of_lintegral_count {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (count : Ω → ℕ) (hm : Measurable fun z ↦ (count z : ℝ≥0∞))
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hint : (∫⁻ z, (count z : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal B) :
    μ.real {z | A < (count z : ℝ)} ≤ B / A := by
  have h := meas_ge_le_lintegral_div (μ := μ) hm.aemeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hA) ENNReal.ofReal_ne_top
  have h' : μ {z | A < (count z : ℝ)} ≤ ENNReal.ofReal (B / A) := by
    refine (measure_mono (fun z hz ↦ ?_)).trans (h.trans ?_)
    · change ENNReal.ofReal A ≤ (count z : ℝ≥0∞)
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hz)
    · rw [ENNReal.ofReal_div_of_pos hA]
      gcongr
  simpa only [measureReal_def, ENNReal.toReal_ofReal (div_nonneg hB hA.le)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h'

/-- Three loss probabilities and the measured seed lower tail give the
qualified-anchor probability for the actual sampled field. -/
theorem finiteExposureLaw_qualifiedAnchor_failure_of_counts {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (D : ClockTest ι) (center : Vertex) (step seed large : ℕ)
    (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hinside : (entranceAnchorCore center step : Set Vertex) ⊆ D.inside)
    (hα : 0 ≤ D.alpha) (hg : 0 ≤ D.threshold D.time)
    (hshort : D.alpha * D.threshold D.time ≤ ((2^large : ℕ) : ℝ))
    (hlarge : 9 * step ≤ 2^large) (A seedErr armCost clockCost : ℝ)
    (hA : 0 < A) (hArmCost : 0 ≤ armCost) (hClockCost : 0 ≤ clockCost) :
    let μ := finiteExposureLaw sites exterior tile q hq c hcap
    let raw := entranceSampleTest (sites := sites) D exterior
    μ.real {z | ((potentialSeedAnchors center step seed (raw z) z.2.2).card : ℝ) < 3 * A} ≤ seedErr →
    (∫⁻ z, ((anchorArmLoss center step seed large (raw z) z.2.2).card : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal armCost →
    (∫⁻ z, ((anchorEligibilityLoss center step seed (raw z) z.2.2).card : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal clockCost →
    μ.real {z | ((armQualifiedAnchors center step (raw z) z.2.2).card : ℝ) < A} ≤
      seedErr + armCost / A + clockCost / A := by
  intro μ raw hSeed hArm hClock
  have hnon : ∀ᵐ z ∂μ, ∀ i, 0 ≤ z.2.2 (.inr i) := by
    have hm : Measurable (fun z : ExposureOutcome ι sites ↦ z.2.2) := measurable_snd.comp measurable_snd
    have ha : ∀ᵐ a ∂μ.map (fun z : ExposureOutcome ι sites ↦ z.2.2), ∀ k, 0 ≤ a k := by
      rw [finiteExposureLaw_clock_marginal]
      exact clockLaw_ae_nonnegative
    filter_upwards [ae_of_ae_map hm.aemeasurable ha] with a ha i
    exact ha (.inr i)
  have hvalid : ∀ᵐ z ∂μ, (entranceAnchorCore center step : Set Vertex) ⊆ (raw z).inside ∧
      0 ≤ (raw z).alpha ∧ 0 ≤ (raw z).threshold (raw z).time ∧
      (raw z).alpha * (raw z).threshold (raw z).time ≤ ((2^large : ℕ) : ℝ) ∧
      ∀ i, 0 ≤ z.2.2 (.inr i) := by
    filter_upwards [hnon] with z hz
    exact ⟨hinside, hα, hg, hshort, hz⟩
  have hm := measurable_sampleAnchorLossCounts (sites := sites) D exterior center step seed large hTime hmono
  exact (armQualifiedAnchors_failure_le μ raw (fun z ↦ z.2.2) center step seed large hvalid hlarge A).trans
    (add_le_add (add_le_add hSeed (real_tail_of_lintegral_count μ _ hm.1 hA hArmCost hArm))
      (real_tail_of_lintegral_count μ _ hm.2 hA hClockCost hClock))

/-- Uniform rounded cell thresholds from the actual route means and
the physical cap. This calibrates the anchor threshold against the
qualified-anchor count and the potential-anchor collision moment. -/
theorem exists_finiteExposureLaw_goodCell_thresholds (q : ℝ) (hq : 0 < q ∧ q < 1)
    (ε A M : ℝ) (hε : 0 < ε) (hA : 0 < A) (hM : 0 ≤ M) :
    ∃ capRate anchorRate routeRate K : ℝ, 0 < capRate ∧ 0 < anchorRate ∧ 0 < routeRate ∧ 0 < K ∧
      ∀ {ι : Type} [Fintype ι] (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
        (c : ℝ≥0∞)
        (hcap : ∀ (x : sites → Pairing) i,
          (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
        (D : ClockTest ι) (center : Vertex) (u : ℕ),
        let a := u + 6
        let step := 2^a
        let k := κ q hq a
        let μ := finiteExposureLaw sites exterior tile q hq c hcap
        let raw := entranceSampleTest (sites := sites) D exterior
        entranceTestSquare center step ⊆ sites →
        K ≤ k →
        μ.real {z | ((armQualifiedAnchors center step (raw z) z.2.2).card : ℝ) < A * k} ≤ ε / 4 →
        (∫ z, terminalMoment exterior (entranceTestSquare center step) (entranceAnchorCore center step)
          (z, potentialAnchorMask D.time z.2.2) ∂μ) ≤ M * k →
        μ {z | ¬ goodEntranceCell center step ⌈capRate * k⌉₊ ⌊anchorRate * k⌋₊ ⌊routeRate * k⌋₊
          (raw z) z.2.2} ≤ ENNReal.ofReal ε := by
  obtain ⟨ζ, Kroute, hζ, hKroute, hroute⟩ := exists_entranceRoutePaths_mean q hq
  obtain ⟨_, _, reg, _, hreg⟩ := ExactTubeParameters.backwardPackingBound_and_regularAt q hq
  let A0 : ℝ := (1029 : ℝ)^2
  let B0 := (M + 1) * 4 / ε
  let F := (2 : ℝ)^((reg : ℝ) * 6)
  let capRate := 2 * A0 * F
  let anchorRate := A^2 / B0
  let routeRate := ζ / 2
  let K := max Kroute (max (768 * 723 * 2^6 / (ε * A0)) (55296 / (ε * ζ)))
  have hA0 : 0 < A0 := by norm_num [A0]
  have hB0 : 0 < B0 := by dsimp [B0]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨capRate, anchorRate, routeRate, K, by dsimp [capRate]; positivity,
    by dsimp [anchorRate]; positivity, by dsimp [routeRate]; positivity,
    hKroute.trans_le (le_max_left _ _), ?_⟩
  intro ι _ sites exterior tile c hcap D center u
  let a := u + 6
  let step := (2 : ℕ)^a
  let k := κ q hq a
  let μ := finiteExposureLaw sites exterior tile q hq c hcap
  let raw := entranceSampleTest (sites := sites) D exterior
  change entranceTestSquare center step ⊆ sites → K ≤ k →
    μ.real {z | ((armQualifiedAnchors center step (raw z) z.2.2).card : ℝ) < A * k} ≤ ε / 4 →
    (∫ z, terminalMoment exterior (entranceTestSquare center step) (entranceAnchorCore center step)
      (z, potentialAnchorMask D.time z.2.2) ∂μ) ≤ M * k → _
  intro hsite hK hAnchors hMoment
  have hk : 0 < k := zero_lt_one.trans_le (one_le_κ q hq a)
  have hu : 0 < κ q hq u := zero_lt_one.trans_le (one_le_κ q hq u)
  have hcapMean : 2 * (A0 * κ q hq u) ≤ (⌈capRate * k⌉₊ : ℝ) := by
    have hh := hreg a u (by dsimp [a]; omega)
    rw [show a - u = 6 by dsimp [a]; omega] at hh
    change κ q hq u ≤ F * k at hh
    calc
      _ ≤ (2 * A0) * (F * k) := by
        rw [← mul_assoc]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * A0)
      _ = capRate * k := by dsimp [capRate]; ring
      _ ≤ _ := Nat.le_ceil _
  have hrouteMean : ∀ g : Fin 9, ζ * k ≤
      ∫ ω, ((entranceRoutePaths center (8 * step) g ω).card : ℝ) ∂iidLaw q hq := by
    apply hroute center a (8 * step) _ le_rfl ((le_max_left _ _).trans hK)
    exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans (by omega)
  have hroutes : (⌊routeRate * k⌋₊ : ℝ) ≤ ζ * k / 2 := by
    simpa [routeRate, div_mul_eq_mul_div] using (Nat.floor_le (mul_nonneg (half_pos hζ).le hk.le))
  have hmark : (⌊anchorRate * k⌋₊ : ℝ) * (B0 * k) ≤ (A * k)^2 := by
    calc
      _ ≤ (anchorRate * k) * (B0 * k) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by dsimp [anchorRate]; positivity)) (by positivity)
      _ = _ := by dsimp [anchorRate]; field_simp [hB0.ne']
  have h := finiteExposureLaw_goodCell_failure_le sites exterior tile q hq c hcap D center u
    ⌈capRate * k⌉₊ ⌊anchorRate * k⌋₊ ⌊routeRate * k⌋₊ hsite hcapMean (ζ * k) hroutes
    hrouteMean (mul_nonneg hA.le hk.le) (mul_pos hB0 hk) hmark
  have hcollision : μ.real {z | B0 * k < terminalMoment exterior (entranceTestSquare center step)
      (entranceAnchorCore center step) (z, potentialAnchorMask D.time z.2.2)} ≤ ε / 4 := by
    let X := fun z : ExposureOutcome ι sites ↦ terminalMoment exterior (entranceTestSquare center step)
      (entranceAnchorCore center step) (z, potentialAnchorMask D.time z.2.2)
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := X)
      (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (integrable_sampleTerminalMoment μ exterior _ _ D.time) (B0 * k)
    have hmono : μ.real {z | B0 * k < X z} ≤ μ.real {z | B0 * k ≤ X z} :=
      measureReal_mono (fun z (hz : B0 * k < X z) ↦ show B0 * k ≤ X z from hz.le) (measure_ne_top _ _)
    have hh := (mul_le_mul_of_nonneg_left hmono (mul_pos hB0 hk).le).trans (hm.trans hMoment)
    have hB : ε * B0 = (M + 1) * 4 := by dsimp [B0]; field_simp [hε.ne']
    change μ.real {z | B0 * k < X z} ≤ ε / 4
    calc
      _ ≤ (M * k) / (B0 * k) := (le_div_iff₀ (mul_pos hB0 hk)).mpr (by rwa [mul_comm])
      _ = M / B0 := by field_simp [hB0.ne', hk.ne']
      _ ≤ _ := (div_le_iff₀ hB0).mpr (by nlinarith only [hB])
  have hCapExp : Real.exp (-(A0 * κ q hq u) / 192) ≤ ε / 4 := by
    have hf := ForwardPacking.kappa_le_forward q hq (u := u) (v := a) (by dsimp [a]; omega)
    rw [show a - u = 6 by dsimp [a]; omega] at hf
    have hmin : 768 * 723 * 2^6 / (ε * A0) ≤ k :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hK)
    have h1 := (div_le_iff₀ (mul_pos hε hA0)).mp hmin
    have h2 := mul_le_mul_of_nonneg_right hf (mul_pos hε hA0).le
    have h3 : 4 ≤ (A0 * κ q hq u / 192) * ε := by nlinarith only [h1, h2]
    rw [show -(A0 * κ q hq u) / 192 = -(A0 * κ q hq u / 192) by ring, Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have hex : A0 * κ q hq u / 192 ≤ Real.exp (A0 * κ q hq u / 192) := by
      linarith only [Real.add_one_le_exp (A0 * κ q hq u / 192)]
    have ht := h3.trans (mul_le_mul_of_nonneg_right hex hε.le)
    linarith only [ht]
  have hRouteExp : 9 * Real.exp (-(ζ * k) / 1536) ≤ ε / 4 := by
    have hmin : 55296 / (ε * ζ) ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hK)
    have h1 := (div_le_iff₀ (mul_pos hε hζ)).mp hmin
    have h3 : 36 ≤ (ζ * k / 1536) * ε := by nlinarith only [h1]
    rw [show -(ζ * k) / 1536 = -(ζ * k / 1536) by ring, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have hex : ζ * k / 1536 ≤ Real.exp (ζ * k / 1536) := by
      linarith only [Real.add_one_le_exp (ζ * k / 1536)]
    have ht := h3.trans (mul_le_mul_of_nonneg_right hex hε.le)
    linarith only [ht]
  have hreal := h.trans (add_le_add (add_le_add (add_le_add hCapExp hAnchors) hcollision) hRouteExp)
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  exact hreal.trans (by ring_nf; exact le_rfl)

/-- On the actual finite tile grid, the one-cell failure is uniformly
small in the source regime. The inputs count candidate tiles and
interior tiles and bound the reciprocal and crowding budgets. The
physical seed, first-loss, collision and route probabilities are
derived under the same nomination law. -/
theorem exists_squareExposureLaw_goodCell_bound (q : ℝ) (hq : 0 < q ∧ q < 1)
    (ε U V : ℝ) (hε : 0 < ε) (hU : 0 ≤ U) (hV : 0 < V) :
    ∃ (cap : ℕ → ℕ) (C η Kseed Kcell δ τ capRate anchorRate routeRate : ℝ)
      (hη : 0 ≤ η) (hsmall : (4*C^2)*η ≤ 1/2),
      0 < C ∧ 0 < Kseed ∧ 0 < Kcell ∧ 0 < δ ∧ 0 < τ ∧
      0 < capRate ∧ 0 < anchorRate ∧ 0 < routeRate ∧
      ∀ b, 10 ≤ b → Kseed ≤ κ q hq b →
      ∃ hcap : (cap b : ℝ) ≤ C * κ q hq b,
      ∀ (sites grid : Finset Vertex) (exterior : Config) (anchor center : Vertex)
        (u large : ℕ) (D : ClockTest grid) (M : ℝ),
        let a := u + 6
        let step := 2^a
        let k := κ q hq a
        let centers (i : grid) := tileCenter anchor b i.val
        let Q (j : grid) := centredNominationSquare (centers j) (2^(b-1)) (by positivity)
        let candidates := Finset.univ.filter fun i : grid ↦
          dist center.toPoint (Q i).center ≤ ((step / 2 : ℕ) : ℝ) + 2^b
        let coreTiles := Finset.univ.filter fun i : grid ↦ (Q i).rectangle.vertices ⊆ entranceAnchorCore center step
        b ≤ a → b + 10 ≤ large → 9 * step ≤ 2^large → Kcell ≤ k →
        entranceTestSquare center step ⊆ sites →
        (∀ i : grid, square (centers i) (2^(a+8)) ⊆ sites) →
        (∀ i : grid, square (centers i) (2^(large+3)) ⊆ sites) →
        0 < M → 0 ≤ D.start → D.start ≤ D.time → 0 ≤ D.alpha →
        (∀ i j, D.distance i j = dist (centers i).toPoint (centers j).toPoint) →
        (∀ t, D.threshold t = max (((2 : ℝ)^b * Real.exp (D.start/2)) * D.alpha)
          (((2 : ℝ)^b * Real.exp (t/2)) / M)) →
        (entranceAnchorCore center step : Set Vertex) ⊆ D.inside →
        D.alpha * D.threshold D.time ≤ ((2^large : ℕ) : ℝ) →
        V * k ≤ Real.exp (-D.time) * coreTiles.card →
        Real.exp (-D.time) * candidates.card ≤ U * k →
        Real.exp (-D.time) * ((2 : ℝ)^a / 2^b)^2 ≤ U * k →
        (∑ v ∈ Finset.Ico (b+10) large, (κ q hq v)⁻¹) ≤ δ →
        9 * D.alpha^2 + 9 * Real.exp 1 * (⌈D.time-D.start⌉₊ + 1 : ℕ) / M^2 ≤ τ →
        let μ := squareExposureLaw sites exterior Q (fun _ ↦ cap b) q hq b η C hη (fun _ ↦ hcap) hsmall
        μ {z | ¬ goodEntranceCell center step ⌈capRate * k⌉₊ ⌊anchorRate * k⌋₊ ⌊routeRate * k⌋₊
          (entranceSampleTest D exterior z) z.2.2} ≤ ENNReal.ofReal ε := by
  obtain ⟨cap,C,η,Kseed,ρ,hη,hsmall,hC,hKseed,hρ,hSeed⟩ :=
    exists_finiteExposureLaw_seedAnchorMean_lower q hq
  obtain ⟨L,hL,hLoss⟩ := exists_finiteExposureLaw_firstArmLoss_bound q hq
  obtain ⟨Mc,hMc,hCollision⟩ := exists_finiteExposureLaw_sampleTerminalMoment_bound q hq
  let A := ρ * V / 6
  let δ := ε * A / (12 * L * (U + 1))
  let τ := ε * A / (12 * (U + 1))
  have hA : 0 < A := by dsimp [A]; positivity
  let Mcol := Mc * (U + U^2)
  have hMcol : 0 ≤ Mcol := by dsimp [Mcol]; positivity
  obtain ⟨capRate,anchorRate,routeRate,K0,hCapRate,hAnchorRate,hRouteRate,hK0,hCell⟩ :=
    exists_finiteExposureLaw_goodCell_thresholds q hq ε A Mcol hε hA hMcol
  let CV : ℝ := 9 * 2050^2 + 1
  let Kcell := max K0 (48 * CV / (ε * ρ * V))
  refine ⟨cap,C,η,Kseed,Kcell,δ,τ,capRate,anchorRate,routeRate,hη,hsmall,hC,hKseed,
    hK0.trans_le (le_max_left _ _), by dsimp [δ]; positivity, by dsimp [τ]; positivity,
    hCapRate,hAnchorRate,hRouteRate,?_⟩
  intro b hb hKb
  obtain ⟨hCapB,hSeedB⟩ := hSeed b hb hKb
  refine ⟨hCapB,?_⟩
  intro sites grid exterior anchor center u large D M a step k centers Q candidates coreTiles
    hba hLarge hstepLarge hk hCellSites hPadMoment hPadLarge hM hS hTime hα hDist hThreshold hInside
    hShort hCoreCount hCandidateCount hIntensity hRec hCrowd μ
  let tiles (i : grid) := (Q i).nominationTile (cap b)
  let mass := nominationConstant q hq b η
  let hcap (f : sites → Pairing) (i : grid) : (∑ y ∈ (tiles i).sites,
      (tiles i).siteMass q mass (fill sites exterior f) y) ≤ 1 :=
    ((Q i).nomination_mass_cap (cap b) q hq b η C (fill sites exterior f)
      hη hCapB hsmall).trans ENNReal.half_le_self
  let hstep : (0 : ℕ) < step := by dsimp [step]; positivity
  have hs := hS.trans hTime
  have hkPos : 0 < k := zero_lt_one.trans_le (one_le_κ q hq a)
  have hg : 0 ≤ D.threshold D.time := by
    rw [hThreshold]
    exact (by positivity : 0 ≤ ((2 : ℝ)^b * Real.exp (D.time/2)) / M).trans (le_max_right _ _)
  have hmono : Monotone D.threshold := by
    intro r t hrt
    rw [hThreshold, hThreshold]
    exact max_le_max le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hrt])) (by positivity)) hM.le)
  have hQWidth (i : grid) : (Q i).size = (2 : ℝ)^b := by
    have he : b = (b-1)+1 := by omega
    change 2 * ((2^(b-1) : ℕ) : ℝ) = (2 : ℝ)^b
    push_cast
    conv_rhs => rw [he, pow_add, pow_one, mul_comm]
  have hQRadius (i : grid) : (Q i).rectangle.vertices ⊆ square (centers i) (2^b) :=
    (centredNominationSquare_vertices_subset _ _ _).trans
      (square_mono _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  have hQDist (i j : grid) : dist (Q i).center (Q j).center =
      dist (tileCenter anchor b i.val).toPoint (tileCenter anchor b j.val).toPoint :=
    centredNominationSquare_dist _ _ _ _
  have hQSize (i : grid) : (Q i).size / 2 ≤ (2 : ℝ)^b := by
    rw [hQWidth]
    linarith [show 0 < (2 : ℝ)^b by positivity]
  have hSeedPad (i : grid) : square (centers i) (2^(b+12)) ⊆ sites :=
    (square_mono _ (Nat.pow_le_pow_right (by decide) (by omega))).trans (hPadLarge i)
  have hSeedBlock (i : grid) : seedTileBlock (Q i) (b+10) ⊆ sites := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.mp hy
    have h1 := (mem_square _ _ _).mp (hQRadius i hx)
    have h2 := (mem_square _ _ _).mp hyx
    apply hSeedPad i
    rw [mem_square]
    have hp : ((2^(b+12) : ℕ) : ℤ) = 4096 * ((2^b : ℕ) : ℤ) := by rw [pow_add]; push_cast; ring
    have hp' : ((2^(b+10) : ℕ) : ℤ) = 1024 * ((2^b : ℕ) : ℤ) := by rw [pow_add]; push_cast; ring
    rw [hp]
    rw [hp'] at h2
    have hz : (0 : ℤ) ≤ ((2^b : ℕ) : ℤ) := Int.natCast_nonneg _
    omega
  have hCoreTiles (i : grid) (hi : i ∈ coreTiles) :
      (Q i).rectangle.vertices ⊆ entranceAnchorCore center step := (Finset.mem_filter.mp hi).2
  have hCover := finiteExposureLaw_ae_seedAnchors_near sites exterior Q (fun _ ↦ cap b) q hq mass hcap
    D center step (b+10) hQSize
  have hCandidate : ∀ᵐ z ∂μ,
      potentialSeedAnchors center step (b+10) (entranceSampleTest D exterior z) z.2.2 ⊆ candidates := hCover
  let X (z : ExposureOutcome grid sites) : ℝ :=
    (potentialSeedAnchors center step (b+10) (entranceSampleTest D exterior z) z.2.2).card
  let seedMean := ∫ z, X z ∂μ
  have hSeedLow : ρ * V * k ≤ seedMean := by
    have h := hSeedB exterior centers D hs center step coreTiles (fun i _ ↦ hSeedPad i) hCoreTiles
    change ENNReal.ofReal (Real.exp (-D.time)) * ((coreTiles.card : ℝ≥0∞) * ENNReal.ofReal ρ) ≤
      ∫⁻ z, ((potentialSeedAnchors center step (b+10) (entranceSampleTest D exterior z) z.2.2).card : ℝ≥0∞) ∂μ at h
    rw [lintegral_sampleSeedAnchors_count_eq, ← ENNReal.ofReal_natCast coreTiles.card,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h
    have hm : 0 ≤ seedMean := integral_nonneg (fun _ ↦ Nat.cast_nonneg _)
    have hh := (ENNReal.ofReal_le_ofReal_iff hm).mp h
    calc
      _ = ρ * (V * k) := by ring
      _ ≤ ρ * (Real.exp (-D.time) * coreTiles.card) := mul_le_mul_of_nonneg_left hCoreCount hρ.le
      _ ≤ _ := by simpa only [mul_comm ρ, mul_assoc] using hh
  have hSeedHi : seedMean ≤ U * k := by
    have h := finiteExposureLaw_seedAnchorMean_upper sites exterior tiles q hq mass hcap
      D hs center step (b+10) candidates hCandidate
    change (∫⁻ z, ((potentialSeedAnchors center step (b+10) (entranceSampleTest D exterior z) z.2.2).card : ℝ≥0∞) ∂μ)
      ≤ _ at h
    rw [lintegral_sampleSeedAnchors_count_eq] at h
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h).trans hCandidateCount
  have hSeedPos : 0 < seedMean := (mul_pos (mul_pos hρ hV) hkPos).trans_le hSeedLow
  have hSeedTail : μ.real {z | X z < 3 * (A * k)} ≤ ε / 12 := by
    have hCheb := finiteExposureLaw_grid_potentialSeedAnchors_lower_tail sites grid exterior Q (fun _ ↦ cap b)
      q hq mass hcap center anchor step b D hQDist hQSize hSeedBlock hSeedPos
    have hK' : 48 * CV / (ε * ρ * V) ≤ k := (le_max_right _ _).trans hk
    have hK'' := (div_le_iff₀ (by positivity : 0 < ε * ρ * V)).mp hK'
    have hsize : 3 * (A * k) ≤ seedMean / 2 := by dsimp [A]; linarith only [hSeedLow]
    refine ((measureReal_mono (fun _ hz ↦ (le_of_lt hz).trans hsize) (measure_ne_top _ _)).trans hCheb).trans ?_
    apply (div_le_iff₀ hSeedPos).mpr
    nlinarith only [hK'', mul_le_mul_of_nonneg_left hSeedLow hε.le]
  have hArmCost : (∫⁻ z, ((anchorArmLoss center step (b+10) large
      (entranceSampleTest D exterior z) z.2.2).card : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (ε * (A * k) / 12) := by
    have h := finiteExposureLaw_anchorArmLoss_mean_of_firstLoss sites exterior tiles q hq mass hcap
      D hs center step (b+10) large candidates L hL.le hCandidate
      (fun i _ v hv ↦ hLoss exterior tiles mass hcap i (centers i) b v (by omega)
        (Finset.mem_Ico.mp hv).1 (hQRadius i)
        ((square_mono _ (Nat.pow_le_pow_right (by decide) (by have := (Finset.mem_Ico.mp hv).2; omega))).trans
          (hPadLarge i)))
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hδ : L * δ = ε * A / (12 * (U + 1)) := by dsimp [δ]; field_simp [hL.ne']
    calc
      _ ≤ (U * k) * (L * δ) := mul_le_mul hCandidateCount (mul_le_mul_of_nonneg_left hRec hL.le)
        (mul_nonneg hL.le (Finset.sum_nonneg fun v _ ↦ inv_nonneg.mpr (zero_le_one.trans (one_le_κ q hq v))))
        (by positivity)
      _ ≤ ((U + 1) * k) * (L * δ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hkPos.le) (by dsimp [δ]; positivity)
      _ = _ := by rw [hδ]; field_simp [show U + 1 ≠ 0 by positivity]
  have hClockCost : (∫⁻ z, ((anchorEligibilityLoss center step (b+10)
      (entranceSampleTest D exterior z) z.2.2).card : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (ε * (A * k) / 12) := by
    have h := finiteExposureLaw_anchorEligibilityLoss_mean_le sites exterior tiles q hq mass hcap
      D hTime hmono hs center step (b+10) (ENNReal.ofReal τ) (fun i ↦ by
        have ht := clockLaw_grid_eligibility_loss_le grid anchor b D i M D.alpha hM hα hS hDist hThreshold hTime
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ht.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hCrowd (Real.exp_pos _).le)))
    refine h.trans ?_
    rw [lintegral_sampleSeedAnchors_count_eq, ← ENNReal.ofReal_mul (by dsimp [τ]; positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ τ * (U * k) := mul_le_mul_of_nonneg_left hSeedHi (by dsimp [τ]; positivity)
      _ ≤ τ * ((U + 1) * k) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) hkPos.le) (by dsimp [τ]; positivity)
      _ = _ := by dsimp [τ]; field_simp [show U + 1 ≠ 0 by positivity]
  have hQualified := finiteExposureLaw_qualifiedAnchor_failure_of_counts sites exterior tiles q hq mass hcap
    D center step (b+10) large hTime hmono hInside hα hg hShort hstepLarge (A*k) (ε/12)
    (ε*(A*k)/12) (ε*(A*k)/12) (by positivity) (by positivity) (by positivity) hSeedTail hArmCost hClockCost
  have hcost : (ε*(A*k)/12)/(A*k) = ε/12 := by field_simp [show A*k ≠ 0 by positivity]
  have hQualified' : μ.real {z | ((armQualifiedAnchors center step (entranceSampleTest D exterior z) z.2.2).card : ℝ) < A*k}
      ≤ ε/4 := hQualified.trans (by rw [hcost]; linarith)
  let localGrid := cellCollisionGrid grid anchor center b a
  let e := cellCollisionGridEmbedding grid anchor center b a
  let shiftedAnchor := tileCenter anchor b (cellGridOrigin anchor center b)
  have hGrid : localGrid ⊆ square 0 (2^(a-b)) := fun _ hi ↦ (Finset.mem_inter.mp hi).2
  have hQShift (i : localGrid) : tileCenter shiftedAnchor b i.val = centers (e i) :=
    cellCollisionGrid_center grid anchor center b a i
  have hQRadiusLocal (i : localGrid) : ((Q ∘ e) i).rectangle.vertices ⊆ square (tileCenter shiftedAnchor b i.val) (2^b) := by
    rw [hQShift i]
    exact hQRadius (e i)
  have hQSizeLocal (i : localGrid) : 4 ≤ ((Q ∘ e) i).size := by
    change 4 ≤ (Q (e i)).size
    rw [hQWidth]
    exact (by norm_num : (4 : ℝ) ≤ (2 : ℝ)^2).trans
      (pow_le_pow_right₀ (by norm_num) (by omega : 2 ≤ b))
  have hPadLocal (i : localGrid) : square (tileCenter shiftedAnchor b i.val) (2^(a+8)) ⊆ sites := by
    rw [hQShift i]
    exact hPadMoment (e i)
  have hMomentLocal := hCollision exterior (entranceTestSquare center step) (entranceAnchorCore center step)
    (square_mono center (by omega : step / 2 ≤ 8 * step)) shiftedAnchor center (Q ∘ e) (fun _ ↦ cap b)
    mass (fun f i ↦ hcap f (e i)) D.time hs (by omega) hba hGrid Finset.Subset.rfl
    hQRadiusLocal hQSizeLocal hPadLocal U hU hIntensity
  have hCoreNom : ∀ᵐ z ∂μ, ∀ i x, z.2.1 i = some x → x ∈ entranceAnchorCore center step → i ∈ Set.range e := by
    filter_upwards [finiteExposureLaw_ae_nomination_in_tile sites exterior Q (fun _ ↦ cap b) q hq mass hcap]
      with z hz i x hnom hx
    exact mem_range_cellCollisionGridEmbedding grid anchor center hba i x (hQRadius i (hz i x hnom)) hx
  have hRestrict := integral_sampleTerminalMoment_restrict_embedding sites exterior tiles q hq mass hcap
    (entranceTestSquare center step) (entranceAnchorCore center step) D.time hs e hCoreNom
  have hMoment := hRestrict.le.trans hMomentLocal
  exact hCell sites exterior tiles mass hcap D center u hCellSites ((le_max_left _ _).trans hk)
    hQualified' hMoment

end Lorentz.Exposure
