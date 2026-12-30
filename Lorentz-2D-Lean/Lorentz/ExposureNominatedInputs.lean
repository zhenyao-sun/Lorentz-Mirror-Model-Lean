module

public import Lorentz.ExposureSeedVariance
public import Lorentz.NominatedAllScaleInputs

@[expose] public section

namespace Lorentz.Exposure

open MeasureTheory ArmCollisionSums Geometry
open scoped ENNReal

theorem centredNominationSquare_center (center : Vertex) (r : ℕ) (hr : 0 < r) :
    (centredNominationSquare center r hr).center = (center.toPoint.1 + 1/2, center.toPoint.2 + 1/2) := by
  simp only [NominationSquare.center, centredNominationSquare, halfIntegerCut, Vertex.toPoint,
    Int.cast_sub, Int.cast_add, Int.cast_natCast, Prod.mk.injEq]
  constructor <;> ring

theorem centredNominationSquare_dist (center other : Vertex) (r : ℕ) (hr : 0 < r) :
    dist (centredNominationSquare center r hr).center (centredNominationSquare other r hr).center =
      dist center.toPoint other.toPoint := by
  simp only [centredNominationSquare_center, Prod.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]

/-- The actual first-arm loss has one uniform reciprocal packing
charge after inserting the audited axial catalog means. -/
theorem exists_finiteExposureLaw_firstArmLoss_bound (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ {ι : Type} [Fintype ι] {sites : Finset Vertex}
      (exterior : Config) (tile : ι → NominationTile) (mass : ℝ≥0∞)
      (hcap : ∀ (f : sites → Pairing) i,
        (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
      (i : ι) (a : Vertex) (b v : ℕ), 7 ≤ b → b + 10 ≤ v →
      (tile i).sites ⊆ square a (2^b) → square a (2^(v + 3)) ⊆ sites →
      (finiteExposureLaw sites exterior tile q hq mass hcap).real (firstArmLoss exterior i v) ≤
        L / κ q hq v := by
  obtain ⟨B, hBack, _⟩ := ExactTubeParameters.backwardPackingBound_and_regularAt q hq
  have hBPos : 0 < B := by
    have h := hBack 0 0 le_rfl
    norm_num at h
    have hp := zero_lt_one.trans_le (one_le_κ q hq 0)
    have hb : 1 ≤ B := le_of_mul_le_mul_right (by simpa only [one_mul] using h) hp
    linarith
  obtain ⟨η, K, hη, _, hCross, _⟩ := exists_nominated_arm_and_collision_crossbars q hq
  let ζ := meshReturnFraction q η B 17
  let A : ℝ := 4 * nominatedArmCatalogCap
  let T := max K (max (3072 : ℝ) (max (65536 / η) (4 / ζ)))
  let L := max T (768 * (finiteEnergy q).toReal * A / (ζ / 4) + A * (1536 / ζ))
  have hζ : 0 < ζ := meshReturnFraction_pos q η B hq hη hBPos.le _
  have hT : 0 < T := (by norm_num : (0 : ℝ) < 3072).trans_le
    ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨L, hT.trans_le (le_max_left _ _), ?_⟩
  intro ι _ sites exterior tile mass hcap i a b v hb hv htile hsite
  let μ := finiteExposureLaw sites exterior tile q hq mass hcap
  have hκ : 0 < κ q hq v := zero_lt_one.trans_le (one_le_κ q hq v)
  by_cases hLarge : T ≤ κ q hq v
  · have hK : K ≤ κ q hq v := (le_max_left _ _).trans hLarge
    have h1 : (3072 : ℝ) ≤ κ q hq v := (le_max_left _ _).trans ((le_max_right _ _).trans hLarge)
    have h2 : 65536 / η ≤ κ q hq v :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLarge))
    have h3 : 4 / ζ ≤ κ q hq v :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLarge))
    have h := nominated_firstLoss_probability_le_of_crossbar exterior tile q hq mass hcap
      i a b v (by omega) hv htile hsite B η hBPos.le hBack hη h1
      (by rw [mul_comm]; exact (div_le_iff₀ hη).mp h2)
      (by rw [mul_comm]; exact (div_le_iff₀ hζ).mp h3)
      (hCross v (by omega) hK)
    exact h.trans (div_le_div_of_nonneg_right (le_max_right _ _) hκ.le)
  · have htriv : 1 ≤ L / κ q hq v :=
      (le_div_iff₀ hκ).mpr (by simpa only [one_mul] using (lt_of_not_ge hLarge).le.trans (le_max_left _ _))
    exact measureReal_le_one.trans htriv

/-- The audited startup-arm probability yields a lower seed-anchor
mean proportional to the expected number of potential core tiles. -/
theorem exists_finiteExposureLaw_seedAnchorMean_lower (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ (cap : ℕ → ℕ) (C η K ρ : ℝ) (hη : 0 ≤ η) (hsmall : (4*C^2)*η ≤ 1/2),
      0 < C ∧ 0 < K ∧ 0 < ρ ∧
      ∀ b, 10 ≤ b → K ≤ κ q hq b →
        ∃ hcap : (cap b : ℝ) ≤ C * κ q hq b,
          ∀ {ι : Type} [Fintype ι] {sites : Finset Vertex} (exterior : Config)
            (centres : ι → Vertex) (D : ClockTest ι) (_ : 0 ≤ D.time)
            (center : Vertex) (step : ℕ) (coreTiles : Finset ι),
          let Q (j : ι) := centredNominationSquare (centres j) (2^(b-1)) (by positivity)
          (∀ i ∈ coreTiles, square (centres i) (2^(b+12)) ⊆ sites) →
          (∀ i ∈ coreTiles, (Q i).rectangle.vertices ⊆ entranceAnchorCore center step) →
          let μ := squareExposureLaw sites exterior Q (fun _ ↦ cap b) q hq b η C hη (fun _ ↦ hcap) hsmall
          ENNReal.ofReal (Real.exp (-D.time)) * ((coreTiles.card : ℝ≥0∞) * ENNReal.ofReal ρ) ≤
            ∫⁻ z, ((potentialSeedAnchors center step (b+10) (entranceSampleTest D exterior z) z.2.2).card : ℝ≥0∞) ∂μ := by
  obtain ⟨cap, C, η, K, ρ, hη, hsmall, hC, hK, hρ, hseed⟩ := exists_nominated_initial_arm_probability q hq
  refine ⟨cap, C, η, K, ρ, hη, hsmall, hC, hK, hρ, ?_⟩
  intro b hb hLarge
  obtain ⟨hcap, hSeed⟩ := hseed b hb hLarge
  refine ⟨hcap, ?_⟩
  intro ι _ sites exterior centres D hs center step coreTiles Q hsites hcore
  let tile (i : ι) := (Q i).nominationTile (cap b)
  let c := nominationConstant q hq b η
  let hCap (x : sites → Pairing) (i : ι) : (∑ y ∈ (tile i).sites,
    (tile i).siteMass q c (fill sites exterior x) y) ≤ 1 :=
      ((Q i).nomination_mass_cap (cap b) q hq b η C (fill sites exterior x) hη hcap hsmall).trans
        ENNReal.half_le_self
  let μ := finiteExposureLaw sites exterior tile q hq c hCap
  change _ ≤ ∫⁻ z, ((potentialSeedAnchors center step (b+10) (entranceSampleTest D exterior z) z.2.2).card : ℝ≥0∞) ∂μ
  rw [finiteExposureLaw_potentialSeedAnchors_mean sites exterior tile q hq c hCap D hs center step (b+10)]
  gcongr
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset coreTiles.subset_univ)
  intro i hi
  let E := {z : ExposureOutcome ι sites | ∃ x ∈ entranceAnchorCore center step, z.2.1 i = some x ∧
      ¬ blankReturn (fill sites exterior z.1) x (b+10)}
  have hp : ρ ≤ μ.real (armEvent exterior i (b+10)) := hSeed exterior centres i (hsites i hi)
  have hn := finiteExposureLaw_ae_nomination_in_tile sites exterior Q (fun _ ↦ cap b) q hq c hCap
  have hsub : armEvent exterior i (b+10) ≤ᵐ[μ] E := by
    filter_upwards [hn] with z hz hArm
    obtain ⟨x, hNom, hBlank⟩ := hArm
    exact ⟨x, hcore i hi (hz i x hNom), hNom, hBlank⟩
  exact (ENNReal.ofReal_le_ofReal hp).trans
    ((ENNReal.ofReal_toReal (measure_ne_top _ _)).le.trans (measure_mono_ae hsub))

/-- A count of all potential tiles in the core neighborhood bounds the
mean seed population before either kind of loss. -/
theorem finiteExposureLaw_seedAnchorMean_upper {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (D : ClockTest ι) (hs : 0 ≤ D.time) (center : Vertex) (step seed : ℕ)
    (candidates : Finset ι)
    (hcover : ∀ᵐ z ∂finiteExposureLaw sites exterior tile q hq c hcap,
      potentialSeedAnchors center step seed (entranceSampleTest D exterior z) z.2.2 ⊆ candidates) :
    let μ := finiteExposureLaw sites exterior tile q hq c hcap
    (∫⁻ z, ((potentialSeedAnchors center step seed (entranceSampleTest D exterior z) z.2.2).card : ℝ≥0∞) ∂μ) ≤
      ENNReal.ofReal (Real.exp (-D.time) * candidates.card) := by
  classical
  let μ := finiteExposureLaw sites exterior tile q hq c hcap
  let E (i : ι) : Set (ExposureOutcome ι sites) := {z | D.time < z.2.2 (.inl i)}
  have hm : Measurable (fun z : ExposureOutcome ι sites ↦ z.2.2) := measurable_snd.comp measurable_snd
  have hE (i : ι) : MeasurableSet (E i) :=
    (measurableSet_lt measurable_const (measurable_pi_apply (Sum.inl i : ι ⊕ ι))).preimage hm
  have hμ (i : ι) : μ (E i) = ENNReal.ofReal (Real.exp (-D.time)) := by
    change μ ((fun z : ExposureOutcome ι sites ↦ z.2.2) ⁻¹' {v | D.time < v (.inl i)}) = _
    rw [← Measure.map_apply hm (measurableSet_lt measurable_const (measurable_pi_apply (Sum.inl i : ι ⊕ ι))),
      finiteExposureLaw_clock_marginal]
    exact clockLaw_lifetime_tail i hs
  refine (lintegral_mono_ae (g := fun z ↦ (((candidates.filter (fun i ↦ z ∈ E i)).card : ℕ) : ℝ≥0∞))
    ?_).trans ?_
  · filter_upwards [hcover] with z hz
    have hs' : potentialSeedAnchors center step seed (entranceSampleTest D exterior z) z.2.2 ⊆
        candidates.filter (fun i ↦ z ∈ E i) := by
      intro i hi
      have hp := (Finset.mem_filter.mp hi).2.1
      refine Finset.mem_filter.mpr ⟨hz hi, ?_⟩
      exact of_decide_eq_true hp
    exact Nat.cast_le.mpr (Finset.card_le_card hs')
  · rw [lintegral_finite_indicator_card μ candidates E hE, Finset.sum_congr rfl (fun i _ ↦ hμ i),
      Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_natCast]
    exact le_of_eq (mul_comm _ _)

/-- Integrating the first physical loss over the surviving seed
population charges the available reciprocal-scale budget. -/
theorem finiteExposureLaw_anchorArmLoss_mean_of_firstLoss {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (D : ClockTest ι) (hs : 0 ≤ D.time) (center : Vertex) (step seed large : ℕ)
    (candidates : Finset ι) (L : ℝ) (hL : 0 ≤ L)
    (hcover : ∀ᵐ z ∂finiteExposureLaw sites exterior tile q hq c hcap,
      potentialSeedAnchors center step seed (entranceSampleTest D exterior z) z.2.2 ⊆ candidates)
    (hloss : ∀ i ∈ candidates, ∀ v ∈ Finset.Ico seed large,
      (finiteExposureLaw sites exterior tile q hq c hcap).real (firstArmLoss exterior i v) ≤ L / κ q hq v) :
    let μ := finiteExposureLaw sites exterior tile q hq c hcap
    (∫⁻ z, ((anchorArmLoss center step seed large (entranceSampleTest D exterior z) z.2.2).card : ℝ≥0∞) ∂μ) ≤
      ENNReal.ofReal (Real.exp (-D.time) * candidates.card *
        (L * ∑ v ∈ Finset.Ico seed large, (κ q hq v)⁻¹)) := by
  let μ := finiteExposureLaw sites exterior tile q hq c hcap
  let R := ∑ v ∈ Finset.Ico seed large, (κ q hq v)⁻¹
  have hR : 0 ≤ R := Finset.sum_nonneg fun v _ ↦ inv_nonneg.mpr (zero_le_one.trans (one_le_κ q hq v))
  have h := finiteExposureLaw_anchorArmLoss_mean_le sites exterior tile q hq c hcap
    D hs center step seed large candidates hcover
  refine h.trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)),
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_natCast, mul_assoc]
  gcongr
  calc
    _ ≤ ∑ _i ∈ candidates, ENNReal.ofReal (L * R) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [show L * R = ∑ v ∈ Finset.Ico seed large, L / κ q hq v by simp [R, Finset.mul_sum, div_eq_mul_inv],
        ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ div_nonneg hL (zero_le_one.trans (one_le_κ q hq v)))]
      apply Finset.sum_le_sum
      intro v hv
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hloss i hi v hv)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Lorentz.Exposure
