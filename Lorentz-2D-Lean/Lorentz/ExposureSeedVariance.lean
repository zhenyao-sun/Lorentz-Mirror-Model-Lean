module

public import Lorentz.ExposureAnchorAbundance
public import Lorentz.ExposureAnchorCrowding
public import Lorentz.ExposureGoodCellLocal
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace Lorentz.Exposure

open Classical MeasureTheory ProbabilityTheory ArmCollisionSums
open scoped ENNReal

/-- All sites read by a tile's nomination and its initial blank-arm test. -/
noncomputable def seedTileBlock (Q : NominationSquare) (seed : ℕ) : Finset Vertex :=
  Q.rectangle.vertices.biUnion fun x ↦ square x (2^seed)

private theorem tile_subset_seedTileBlock (Q : NominationSquare) (seed : ℕ) :
    Q.rectangle.vertices ⊆ seedTileBlock Q seed :=
  fun v hv ↦ Finset.mem_biUnion.mpr ⟨v, hv, by
    have hr : (0 : ℤ) ≤ ((2^seed : ℕ) : ℤ) := Int.natCast_nonneg _
    rw [mem_square]
    omega⟩

/-- The survival and physical startup tests for one actual seed anchor. -/
def sampleSeedAnchorEvent {ι : Type*} {sites : Finset Vertex} (exterior : Config)
    (center : Vertex) (step seed : ℕ) (time : ℝ) (i : ι) : Set (ExposureOutcome ι sites) :=
  {z | time < z.2.2 (.inl i) ∧ ∃ x ∈ entranceAnchorCore center step,
    z.2.1 i = some x ∧ ¬ blankReturn (fill sites exterior z.1) x seed}

theorem measurableSet_sampleSeedAnchorEvent {ι : Type*} {sites : Finset Vertex} (exterior : Config)
    (center : Vertex) (step seed : ℕ) (time : ℝ) (i : ι) :
    MeasurableSet (sampleSeedAnchorEvent (ι := ι) (sites := sites) exterior center step seed time i) := by
  let F : Set ((sites → Pairing) × Option Vertex) :=
    {v | ∃ x ∈ entranceAnchorCore center step, v.2 = some x ∧ ¬ blankReturn (fill sites exterior v.1) x seed}
  have hm : Measurable (fun z : ExposureOutcome ι sites ↦ (z.1, z.2.1 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.fst)
  exact (measurableSet_lt measurable_const ((measurable_pi_apply (Sum.inl i)).comp
    measurable_snd.snd)).inter (hm F.to_countable.measurableSet)

theorem sampleSeedAnchors_count_eq_sum {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (exterior : Config) (center : Vertex) (step seed : ℕ) (D : ClockTest ι)
    (z : ExposureOutcome ι sites) :
    ((potentialSeedAnchors center step seed (entranceSampleTest D exterior z) z.2.2).card : ℝ) =
      ∑ i : ι, (sampleSeedAnchorEvent exterior center step seed D.time i).indicator (fun _ ↦ (1 : ℝ)) z := by
  let E := sampleSeedAnchorEvent (ι := ι) (sites := sites) exterior center step seed D.time
  have he : potentialSeedAnchors center step seed (entranceSampleTest D exterior z) z.2.2 =
      Finset.univ.filter (fun i ↦ z ∈ E i) := by
    ext i
    simp only [potentialSeedAnchors, E, sampleSeedAnchorEvent, potentialAnchorMask, entranceSampleTest, Potential,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    by_cases h : D.time < z.2.2 (.inl i) <;> simp [h]
  rw [he, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((if z ∈ E i then 1 else 0 : ℕ) : ℝ) = (E i).indicator (fun _ ↦ (1 : ℝ)) z
  by_cases hz : z ∈ E i <;> simp [hz, Set.indicator_of_mem, Set.indicator_of_notMem]

theorem lintegral_sampleSeedAnchors_count_eq {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (μ : Measure (ExposureOutcome ι sites)) [IsFiniteMeasure μ] (exterior : Config)
    (center : Vertex) (step seed : ℕ) (D : ClockTest ι) :
    (∫⁻ z, ((potentialSeedAnchors center step seed (entranceSampleTest D exterior z) z.2.2).card : ℝ≥0∞) ∂μ) =
      ENNReal.ofReal (∫ z, ((potentialSeedAnchors center step seed
        (entranceSampleTest D exterior z) z.2.2).card : ℝ) ∂μ) := by
  let X (z : ExposureOutcome ι sites) : ℝ :=
    (potentialSeedAnchors center step seed (entranceSampleTest D exterior z) z.2.2).card
  have hm : Measurable X := by
    rw [show X = _ from funext (sampleSeedAnchors_count_eq_sum exterior center step seed D)]
    exact Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator
      (measurableSet_sampleSeedAnchorEvent exterior center step seed D.time i)
  have hi : Integrable X μ := Integrable.of_mem_Icc 0 (Fintype.card ι : ℝ) hm.aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Finset.card_le_univ _)⟩)
  simpa only [X, ENNReal.ofReal_natCast] using
    (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).symm

private noncomputable def seedPhysical (sites : Finset Vertex) (Q : NominationSquare) (seed : ℕ) : Finset sites :=
  Finset.univ.filter fun v ↦ v.val ∈ seedTileBlock Q seed

private noncomputable def seedAux {ι : Type*} (i : ι) : Finset (ι ⊕ (ι ⊕ ι)) :=
  {.inl i, .inr (.inl i)}

private noncomputable def seedLocalTest {ι : Type*} (sites : Finset Vertex) (exterior : Config)
    (Q : NominationSquare) (center : Vertex) (step seed : ℕ) (time : ℝ) (i : ι)
    (x : seedPhysical sites Q seed → Pairing) : Set (∀ k : seedAux i, ExposureAuxType ι k) :=
  let field := fill sites exterior fun v ↦ if h : v ∈ seedPhysical sites Q seed then x ⟨v, h⟩ else .straight
  {z | time < z ⟨.inr (.inl i), by simp [seedAux]⟩ ∧
    ∃ v ∈ entranceAnchorCore center step, v ∈ Q.rectangle.vertices ∧
      z ⟨.inl i, by simp [seedAux]⟩ = some v ∧ ¬ blankReturn field v seed}

private theorem measurableSet_seedLocalTest {ι : Type*} (sites : Finset Vertex) (exterior : Config)
    (Q : NominationSquare) (center : Vertex) (step seed : ℕ) (time : ℝ) (i : ι)
    (x : seedPhysical sites Q seed → Pairing) :
    MeasurableSet (seedLocalTest sites exterior Q center step seed time i x) := by
  let field := fill sites exterior fun v ↦ if h : v ∈ seedPhysical sites Q seed then x ⟨v, h⟩ else .straight
  let V := (entranceAnchorCore center step ∩ Q.rectangle.vertices).filter fun v ↦
    ¬ blankReturn field v seed
  have hEq : seedLocalTest sites exterior Q center step seed time i x =
      {z | time < z ⟨.inr (.inl i), by simp [seedAux]⟩} ∩
        ⋃ v ∈ V, {z | z ⟨.inl i, by simp [seedAux]⟩ = some v} := by
    ext z
    simp only [seedLocalTest, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, V,
      Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨ht, v, hcore, hQ, hnom, hno⟩
      exact ⟨ht, v, ⟨⟨hcore, hQ⟩, hno⟩, hnom⟩
    · rintro ⟨ht, v, ⟨⟨hcore, hQ⟩, hno⟩, hnom⟩
      exact ⟨ht, v, hcore, hQ, hnom, hno⟩
  rw [hEq]
  let life : seedAux i := ⟨.inr (.inl i), by simp [seedAux]⟩
  let nom : seedAux i := ⟨.inl i, by simp [seedAux]⟩
  have hlife : Measurable (fun z : ∀ k : seedAux i, ExposureAuxType ι k ↦ (z life : ℝ)) :=
    measurable_pi_apply life
  have hnom : Measurable (fun z : ∀ k : seedAux i, ExposureAuxType ι k ↦ (z nom : Option Vertex)) :=
    measurable_pi_apply nom
  exact (measurableSet_lt measurable_const hlife).inter
    (V.measurableSet_biUnion fun v _ ↦ hnom (measurableSet_singleton (some v)))

private theorem seedLocalTest_iff {ι : Type*} {sites : Finset Vertex} (exterior : Config)
    (Q : NominationSquare) (center : Vertex) (step seed : ℕ) (time : ℝ) (i : ι)
    (hblock : seedTileBlock Q seed ⊆ sites) (a : ExposureOutcome ι sites)
    (hnom : ∀ x, a.2.1 i = some x → x ∈ Q.rectangle.vertices) :
    a ∈ localExposureEvent (seedPhysical sites Q seed) (seedAux i)
      (seedLocalTest sites exterior Q center step seed time i) ↔
    a ∈ sampleSeedAnchorEvent exterior center step seed time i := by
  let field := fill sites exterior fun v ↦ if h : v ∈ seedPhysical sites Q seed then a.1 v else .straight
  have hagree (x : Vertex) (hx : x ∈ Q.rectangle.vertices) (v : Vertex) (hv : v ∈ square x (2^seed)) :
      field v = fill sites exterior a.1 v := by
    have hmem : v ∈ seedTileBlock Q seed := Finset.mem_biUnion.mpr ⟨x, hx, hv⟩
    have hs := hblock hmem
    have hp : (⟨v, hs⟩ : sites) ∈ seedPhysical sites Q seed :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
    simp only [field, fill, dite_eq_left hs, dite_eq_left hp]
  have hblank (x : Vertex) (hx : x ∈ Q.rectangle.vertices) :
      blankReturn field x seed ↔ blankReturn (fill sites exterior a.1) x seed :=
    ReturnWithin.congr fun v hv _ ↦ hagree x hx v hv
  change (time < a.2.2 (.inl i) ∧ ∃ x ∈ entranceAnchorCore center step, x ∈ Q.rectangle.vertices ∧
    a.2.1 i = some x ∧ ¬ blankReturn field x seed) ↔ _
  constructor
  · rintro ⟨ht, x, hx, hQ, hn, hb⟩
    exact ⟨ht, x, hx, hn, fun hr ↦ hb ((hblank x hQ).mpr hr)⟩
  · rintro ⟨ht, x, hx, hn, hb⟩
    have hQ := hnom x hn
    exact ⟨ht, x, hx, hQ, hn, fun hr ↦ hb ((hblank x hQ).mp hr)⟩

/-- Distant seed anchors are independent under the actual nomination and
clock law whenever their physical read blocks are disjoint. -/
theorem finiteExposureLaw_sampleSeedAnchorEvent_inter {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (Q : ι → NominationSquare) (capNom : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ ((Q i).nominationTile (capNom i)).sites,
      ((Q i).nominationTile (capNom i)).siteMass q c (fill sites exterior x) y) ≤ 1)
    (center : Vertex) (step seed : ℕ) (time : ℝ) {i j : ι} (hij : i ≠ j)
    (hi : seedTileBlock (Q i) seed ⊆ sites) (hj : seedTileBlock (Q j) seed ⊆ sites)
    (hdis : Disjoint (seedTileBlock (Q i) seed) (seedTileBlock (Q j) seed)) :
    let μ := finiteExposureLaw sites exterior (fun k ↦ (Q k).nominationTile (capNom k)) q hq c hcap
    let E := sampleSeedAnchorEvent (ι := ι) (sites := sites) exterior center step seed time
    μ (E i ∩ E j) = μ (E i) * μ (E j) := by
  let index : Bool → ι := fun b ↦ if b then i else j
  let physical (b : Bool) := seedPhysical sites (Q (index b)) seed
  let aux (b : Bool) := seedAux (index b)
  let test (b : Bool) := seedLocalTest sites exterior (Q (index b)) center step seed time (index b)
  let tiles (k : ι) := (Q k).nominationTile (capNom k)
  let μ := finiteExposureLaw sites exterior tiles q hq c hcap
  let E := sampleSeedAnchorEvent (ι := ι) (sites := sites) exterior center step seed time
  let P (b : Bool) := localExposureEvent (physical b) (aux b) (test b)
  have hphys : Disjoint (physical true) (physical false) := by
    apply Finset.disjoint_left.mpr
    intro v hv hu
    exact Finset.disjoint_left.mp hdis (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hu).2
  have haux : Disjoint (aux true) (aux false) := by
    simp [aux, index, seedAux, Finset.disjoint_left, hij]
  have htile (b : Bool) (k : ι) (hk : Sum.inl k ∈ aux b) (y : Vertex) (hy : y ∈ (tiles k).sites) :
      ∃ v ∈ physical b, (v : Vertex) = y := by
    have hki : k = index b := by simpa [aux, seedAux] using hk
    subst k
    have hmem := tile_subset_seedTileBlock (Q (index b)) seed hy
    have hs : y ∈ sites := (by cases b <;> assumption : seedTileBlock (Q (index b)) seed ⊆ sites) hmem
    exact ⟨⟨y, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
  have hf := finiteExposureLaw_measure_local_inter sites exterior tiles q hq c hcap physical aux
    (fun b b' h ↦ by cases b <;> cases b' <;> first | contradiction | exact hphys | exact hphys.symm)
    (fun b b' h ↦ by cases b <;> cases b' <;> first | contradiction | exact haux | exact haux.symm)
    htile test (fun _ _ ↦ measurableSet_seedLocalTest ..)
  have hpair : μ (P true ∩ P false) = μ (P true) * μ (P false) := by
    have he : (⋂ b, P b) = P true ∩ P false := by ext z; simp [Bool.forall_bool, and_comm]
    change μ (⋂ b, P b) = ∏ b, μ (P b) at hf
    rwa [he, Fintype.prod_bool] at hf
  have hnom := finiteExposureLaw_ae_nomination_in_tile sites exterior Q capNom q hq c hcap
  have hAE (b : Bool) : P b =ᵐ[μ] E (index b) := by
    filter_upwards [hnom] with a ha
    apply propext
    apply seedLocalTest_iff exterior (Q (index b)) center step seed time (index b)
    · cases b <;> assumption
    · exact ha (index b)
  have hinter : P true ∩ P false =ᵐ[μ] E i ∩ E j := by
    filter_upwards [hAE true, hAE false] with a ha hb
    simp only [Set.mem_inter_iff]
    exact propext (and_congr (Iff.of_eq ha) (Iff.of_eq hb))
  change μ (E i ∩ E j) = μ (E i) * μ (E j)
  have hai : P true =ᵐ[μ] E i := hAE true
  have haj : P false =ᵐ[μ] E j := hAE false
  rw [← measure_congr hinter, ← measure_congr hai, ← measure_congr haj]
  exact hpair

noncomputable def seedOverlapNeighbors {ι : Type*} [Fintype ι]
    (Q : ι → NominationSquare) (seed : ℕ) (i : ι) : Finset ι :=
  Finset.univ.filter fun j ↦ i = j ∨ ¬ Disjoint (seedTileBlock (Q i) seed) (seedTileBlock (Q j) seed)

private theorem mem_seedOverlapNeighbors {ι : Type*} [Fintype ι]
    (Q : ι → NominationSquare) (seed : ℕ) (i j : ι) :
    j ∈ seedOverlapNeighbors Q seed i ↔ i = j ∨ ¬ Disjoint (seedTileBlock (Q i) seed) (seedTileBlock (Q j) seed) := by
  simp [seedOverlapNeighbors]

/-- Each seed anchor contributes at most its mean to each covariance in
its physical overlap neighborhood. Distant covariance terms vanish. -/
theorem finiteExposureLaw_potentialSeedAnchors_variance {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (Q : ι → NominationSquare) (capNom : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ ((Q i).nominationTile (capNom i)).sites,
      ((Q i).nominationTile (capNom i)).siteMass q c (fill sites exterior x) y) ≤ 1)
    (center : Vertex) (step seed : ℕ) (D : ClockTest ι) (L : ℕ)
    (hblock : ∀ i, seedTileBlock (Q i) seed ⊆ sites)
    (hnear : ∀ i, (seedOverlapNeighbors Q seed i).card ≤ L) :
    let μ := finiteExposureLaw sites exterior (fun k ↦ (Q k).nominationTile (capNom k)) q hq c hcap
    let X (z : ExposureOutcome ι sites) : ℝ :=
      (potentialSeedAnchors center step seed (entranceSampleTest D exterior z) z.2.2).card
    Var[X; μ] ≤ (L : ℝ) * ∫ z, X z ∂μ := by
  let μ := finiteExposureLaw sites exterior (fun k ↦ (Q k).nominationTile (capNom k)) q hq c hcap
  let E := sampleSeedAnchorEvent (ι := ι) (sites := sites) exterior center step seed D.time
  let Z (i : ι) := (E i).indicator (fun _ ↦ (1 : ℝ))
  let close := seedOverlapNeighbors Q seed
  have hm (i : ι) : MeasurableSet (E i) :=
    measurableSet_sampleSeedAnchorEvent exterior center step seed D.time i
  have hLp (i : ι) : MemLp (Z i) 2 μ := by
    apply MemLp.of_bound (measurable_const.indicator (hm i)).aestronglyMeasurable 1
    filter_upwards with z
    by_cases hz : z ∈ E i <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz]
  have hZ (i : ι) : (∫ z, Z i z ∂μ) = μ.real (E i) := by
    rw [show Z i = (E i).indicator (fun _ ↦ (1 : ℝ)) from rfl, integral_indicator_const 1 (hm i)]
    simp
  have hZZ (i j : ι) : (∫ z, (Z i * Z j) z ∂μ) = μ.real (E i ∩ E j) := by
    have he : Z i * Z j = (E i ∩ E j).indicator (fun _ ↦ (1 : ℝ)) := by
      funext z
      by_cases hi : z ∈ E i <;> by_cases hj : z ∈ E j <;>
        simp [Z, hi, hj, Set.indicator_of_mem, Set.indicator_of_notMem]
    rw [he, integral_indicator_const 1 ((hm i).inter (hm j))]
    simp
  have covar (i j : ι) : cov[Z i, Z j; μ] = μ.real (E i ∩ E j) - μ.real (E i) * μ.real (E j) := by
    rw [covariance_eq_sub (hLp i) (hLp j), hZZ, hZ, hZ]
  have hCov (i j : ι) : cov[Z i, Z j; μ] ≤ if j ∈ close i then μ.real (E i) else 0 := by
    rw [covar]
    by_cases h : j ∈ close i
    · rw [ite_eq_left h]
      exact (sub_le_self _ (by positivity)).trans (measureReal_mono Set.inter_subset_left (measure_ne_top _ _))
    · have hfar : i ≠ j ∧ Disjoint (seedTileBlock (Q i) seed) (seedTileBlock (Q j) seed) := by
        simpa only [close, mem_seedOverlapNeighbors, not_or, not_not] using h
      have hμ := finiteExposureLaw_sampleSeedAnchorEvent_inter sites exterior Q capNom q hq c hcap
        center step seed D.time hfar.1 (hblock i) (hblock j) hfar.2
      change μ (E i ∩ E j) = μ (E i) * μ (E j) at hμ
      rw [ite_eq_right h, measureReal_def, hμ, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, sub_self]
  have hMean : (∫ z, ∑ i : ι, Z i z ∂μ) = ∑ i : ι, μ.real (E i) := by
    rw [integral_finsetSum _ (fun i _ ↦ (hLp i).integrable (by norm_num))]
    exact Finset.sum_congr rfl fun i _ ↦ hZ i
  dsimp only
  rw [funext (sampleSeedAnchors_count_eq_sum exterior center step seed D), variance_fun_sum hLp, hMean]
  calc
    _ ≤ ∑ i : ι, ∑ j : ι, if j ∈ close i then μ.real (E i) else 0 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hCov i j
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hnear i)) (by positivity)

/-- At startup radius `2^(b+10)` each tile has a uniformly bounded
number of possible dependent seed tests on the physical `20 * 2^b` grid. -/
theorem finiteExposureLaw_grid_potentialSeedAnchors_variance
    (sites grid : Finset Vertex) (exterior : Config) (Q : grid → NominationSquare) (capNom : grid → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ ((Q i).nominationTile (capNom i)).sites,
      ((Q i).nominationTile (capNom i)).siteMass q c (fill sites exterior x) y) ≤ 1)
    (center anchor : Vertex) (step b : ℕ) (D : ClockTest grid)
    (hgridDistance : ∀ i j, dist (Q i).center (Q j).center =
      dist (tileCenter anchor b i.val).toPoint (tileCenter anchor b j.val).toPoint)
    (hsize : ∀ i, (Q i).size / 2 ≤ (2 : ℝ)^b)
    (hblock : ∀ i, seedTileBlock (Q i) (b + 10) ⊆ sites) :
    let μ := finiteExposureLaw sites exterior (fun k ↦ (Q k).nominationTile (capNom k)) q hq c hcap
    let X (z : ExposureOutcome grid sites) : ℝ :=
      (potentialSeedAnchors center step (b + 10) (entranceSampleTest D exterior z) z.2.2).card
    Var[X; μ] ≤ (9 * 2050^2 + 1) * ∫ z, X z ∂μ := by
  let p := (2 : ℝ)^b
  let r := 2050 * p
  have hp : 0 < p := by dsimp [p]; positivity
  have hscale : (((2^(b + 10) : ℕ) : ℝ)) = 1024 * p := by
    push_cast
    rw [pow_add]
    norm_num [p, mul_comm]
  have hlocal (i : grid) (v : Vertex) (hv : v ∈ seedTileBlock (Q i) (b + 10)) :
      dist (Q i).center v.toPoint ≤ 1025 * p := by
    obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv
    have h₁ := ((Q i).dist_center_to_nominationTile_site (capNom i) hx).trans (hsize i)
    have h₂ := dist_toPoint_le_of_mem_square hvx
    rw [hscale] at h₂
    exact (dist_triangle _ x.toPoint _).trans (by linarith only [h₁, h₂])
  have hnear (i : grid) : (seedOverlapNeighbors Q (b + 10) i).card ≤ 9 * 2050^2 + 1 := by
    let close := grid.filter fun j ↦ j ≠ i.val ∧
      dist (tileCenter anchor b i.val).toPoint (tileCenter anchor b j).toPoint ≤ r
    have hc := card_tile_neighbors_real_radius grid anchor i.val b (r := r) (by dsimp [r]; positivity)
    change (close.card : ℝ) ≤ 9 * (r / p)^2 at hc
    have he : r / p = 2050 := by dsimp [r]; exact mul_div_cancel_right₀ _ hp.ne'
    rw [he] at hc
    have hc' : close.card ≤ 9 * 2050^2 := by exact_mod_cast hc
    have hi : (seedOverlapNeighbors Q (b + 10) i).card ≤
        (insert i.val close).card := by
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro j hj
        by_cases h : i = j
        · subst j
          exact Finset.mem_insert_self ..
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨j.property, fun hj ↦ h (Subtype.ext hj.symm), ?_⟩)
          have hov : ¬ Disjoint (seedTileBlock (Q i) (b + 10)) (seedTileBlock (Q j) (b + 10)) := by
            have h' : i = j ∨ ¬ Disjoint (seedTileBlock (Q i) (b + 10)) (seedTileBlock (Q j) (b + 10)) :=
              (mem_seedOverlapNeighbors Q (b + 10) i j).mp hj
            exact h'.resolve_left h
          obtain ⟨v, hv, hv'⟩ := Finset.not_disjoint_iff.mp hov
          rw [← hgridDistance i j]
          have hdist := dist_triangle (Q i).center v.toPoint (Q j).center
          rw [dist_comm v.toPoint] at hdist
          exact hdist.trans (by dsimp [r]; linarith only [hlocal i v hv, hlocal j v hv'])
      · exact Subtype.val_injective.injOn
    exact hi.trans ((Finset.card_insert_le _ _).trans (by omega))
  have h := finiteExposureLaw_potentialSeedAnchors_variance sites exterior Q capNom q hq c hcap
    center step (b + 10) D (9 * 2050^2 + 1) hblock hnear
  norm_num at h ⊢
  exact h

/-- The startup count lower tail under the physical grid exposure. Its
only mean input is the actual startup count, with no variance assumption. -/
theorem finiteExposureLaw_grid_potentialSeedAnchors_lower_tail
    (sites grid : Finset Vertex) (exterior : Config) (Q : grid → NominationSquare) (capNom : grid → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ ((Q i).nominationTile (capNom i)).sites,
      ((Q i).nominationTile (capNom i)).siteMass q c (fill sites exterior x) y) ≤ 1)
    (center anchor : Vertex) (step b : ℕ) (D : ClockTest grid)
    (hgridDistance : ∀ i j, dist (Q i).center (Q j).center =
      dist (tileCenter anchor b i.val).toPoint (tileCenter anchor b j.val).toPoint)
    (hsize : ∀ i, (Q i).size / 2 ≤ (2 : ℝ)^b)
    (hblock : ∀ i, seedTileBlock (Q i) (b + 10) ⊆ sites) :
    let μ := finiteExposureLaw sites exterior (fun k ↦ (Q k).nominationTile (capNom k)) q hq c hcap
    let X (z : ExposureOutcome grid sites) : ℝ :=
      (potentialSeedAnchors center step (b + 10) (entranceSampleTest D exterior z) z.2.2).card
    let rate := ∫ z, X z ∂μ
    0 < rate → μ.real {z | X z ≤ rate / 2} ≤ 4 * (9 * 2050^2 + 1) / rate := by
  let μ := finiteExposureLaw sites exterior (fun k ↦ (Q k).nominationTile (capNom k)) q hq c hcap
  let X (z : ExposureOutcome grid sites) : ℝ :=
    (potentialSeedAnchors center step (b + 10) (entranceSampleTest D exterior z) z.2.2).card
  let rate := ∫ z, X z ∂μ
  change 0 < rate → μ.real {z | X z ≤ rate / 2} ≤ 4 * (9 * 2050^2 + 1) / rate
  intro hr
  have hms : Measurable X := by
    rw [show X = _ from funext (sampleSeedAnchors_count_eq_sum exterior center step (b + 10) D)]
    exact Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator
      (measurableSet_sampleSeedAnchorEvent exterior center step (b + 10) D.time i)
  have hLp : MemLp X 2 μ := by
    apply MemLp.of_bound hms.aestronglyMeasurable (Fintype.card grid : ℝ)
    filter_upwards with z
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  have hf := meas_ge_le_variance_div_sq hLp (half_pos hr)
  have hvar : Var[X; μ] ≤ (9 * 2050^2 + 1) * rate :=
    finiteExposureLaw_grid_potentialSeedAnchors_variance sites grid exterior Q capNom q hq c hcap
      center anchor step b D hgridDistance hsize hblock
  have hsub : {z | X z ≤ rate / 2} ⊆ {z | rate / 2 ≤ |X z - rate|} := by
    intro z hz
    have hz' : X z ≤ rate / 2 := hz
    change rate / 2 ≤ |X z - rate|
    rw [abs_of_nonpos (by linarith only [hz', hr])]
    linarith only [hz']
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
  change μ.real {z | rate / 2 ≤ |X z - rate|} ≤ _ at ht
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg X μ) (sq_nonneg _))] at ht
  calc
    _ ≤ Var[X; μ] / (rate / 2)^2 := ht
    _ ≤ (9 * 2050^2 + 1) * rate / (rate / 2)^2 :=
      div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = _ := by field_simp [hr.ne']; norm_num

end Lorentz.Exposure
