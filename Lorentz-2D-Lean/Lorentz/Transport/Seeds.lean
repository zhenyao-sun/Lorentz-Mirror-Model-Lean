module

public import Lorentz.ExposureLocalLaw

@[expose] public section

namespace Lorentz.Transport

open Exposure MeasureTheory
open scoped ENNReal

/-- A nomination seed stores one independent draw for each possible
pairing pattern on the tile. Only the entry for the realized local
pattern is read. -/
abbrev TileSeed (tile : NominationTile) := ((tile.sites → Pairing) → Option Vertex)

def tilePattern (tile : NominationTile) (ω : Config) : tile.sites → Pairing :=
  fun x ↦ ω x.val

private theorem siteMass_congr_on_tile (tile : NominationTile) (q : ℝ) (c : ℝ≥0∞)
    {ω ω' : Config} (h : ∀ x ∈ tile.sites, ω x = ω' x) (x : Vertex) :
    tile.siteMass q c ω x = tile.siteMass q c ω' x := by
  have he := tile.choices_congr h
  unfold NominationTile.siteMass
  rw [← he]
  by_cases hx : x ∈ tile.choices ω
  · rw [ite_eq_left hx, ite_eq_left hx, h x (tile.choices_subset ω hx)]
  · simp [hx]

private theorem nominationMass_congr_on_tile (tile : NominationTile) (q : ℝ) (c : ℝ≥0∞)
    {ω ω' : Config} (h : ∀ x ∈ tile.sites, ω x = ω' x) (n : Option Vertex) :
    tile.mass q c ω n = tile.mass q c ω' n := by
  cases n with
  | none =>
    simp only [NominationTile.mass, NominationTile.emptyMass]
    rw [Finset.sum_congr rfl (fun x _ ↦ siteMass_congr_on_tile tile q c h x)]
  | some x => exact siteMass_congr_on_tile tile q c h x

noncomputable def tileSeedLaw (tile : NominationTile) (q : ℝ) (c : ℝ≥0∞) (exterior : Config)
    (hcap : ∀ ω, (∑ x ∈ tile.sites, tile.siteMass q c ω x) ≤ 1) :
    Measure (TileSeed tile) :=
  Measure.pi fun p ↦ (tile.law q c (fill tile.sites exterior p) (hcap _)).toMeasure

instance (tile : NominationTile) (q : ℝ) (c : ℝ≥0∞) (exterior : Config)
    (hcap : ∀ ω, (∑ x ∈ tile.sites, tile.siteMass q c ω x) ≤ 1) :
    IsProbabilityMeasure (tileSeedLaw tile q c exterior hcap) := by
  unfold tileSeedLaw
  infer_instance

theorem read_tileSeedLaw (tile : NominationTile) (q : ℝ) (c : ℝ≥0∞) (exterior ω : Config)
    (hcap : ∀ ω, (∑ x ∈ tile.sites, tile.siteMass q c ω x) ≤ 1) :
    (tileSeedLaw tile q c exterior hcap).map (fun s ↦ s (tilePattern tile ω)) =
      (tile.law q c ω (hcap ω)).toMeasure := by
  classical
  rw [tileSeedLaw, (measurePreserving_eval (μ := fun p : tile.sites → Pairing ↦
    (tile.law q c (fill tile.sites exterior p) (hcap _)).toMeasure) (tilePattern tile ω)).map_eq]
  congr 1
  apply PMF.ext
  intro n
  simp only [NominationTile.law_apply]
  apply nominationMass_congr_on_tile
  intro x hx
  simp [fill, hx, tilePattern]

noncomputable def nominationSeedsLaw {ι : Type*} [Fintype ι]
    (tile : ι → NominationTile) (q : ℝ) (c : ℝ≥0∞) (exterior : Config)
    (hcap : ∀ ω i, (∑ x ∈ (tile i).sites, (tile i).siteMass q c ω x) ≤ 1) :
    Measure (∀ i, TileSeed (tile i)) :=
  Measure.pi fun i ↦ tileSeedLaw (tile i) q c exterior (fun ω ↦ hcap ω i)

instance {ι : Type*} [Fintype ι]
    (tile : ι → NominationTile) (q : ℝ) (c : ℝ≥0∞) (exterior : Config)
    (hcap : ∀ ω i, (∑ x ∈ (tile i).sites, (tile i).siteMass q c ω x) ≤ 1) :
    IsProbabilityMeasure (nominationSeedsLaw tile q c exterior hcap) := by
  unfold nominationSeedsLaw
  infer_instance

def readNominationSeeds {ι : Type*} (tile : ι → NominationTile) (ω : Config)
    (seed : ∀ i, TileSeed (tile i)) : ι → Option Vertex :=
  fun i ↦ seed i (tilePattern (tile i) ω)

theorem measurable_readNominationSeeds {ι : Type*} (tile : ι → NominationTile) (ω : Config) :
    Measurable (readNominationSeeds tile ω) :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply (tilePattern (tile i) ω)).comp
    (measurable_pi_apply i)

theorem readNominationSeeds_law {ι : Type*} [Fintype ι]
    (tile : ι → NominationTile) (q : ℝ) (c : ℝ≥0∞) (exterior ω : Config)
    (hcap : ∀ ω i, (∑ x ∈ (tile i).sites, (tile i).siteMass q c ω x) ≤ 1) :
    (nominationSeedsLaw tile q c exterior hcap).map (readNominationSeeds tile ω) =
      nominationsLaw tile q c ω (hcap ω) := by
  classical
  let μ i := tileSeedLaw (tile i) q c exterior (fun ω ↦ hcap ω i)
  let f (i : ι) (s : TileSeed (tile i)) := s (tilePattern (tile i) ω)
  have hf (i : ι) : Measurable (f i) := measurable_pi_apply _
  change (Measure.pi μ).map (fun s i ↦ f i (s i)) = _
  rw [Measure.pi_map_pi (fun i ↦ (hf i).aemeasurable)]
  unfold nominationsLaw
  congr 1
  funext i
  exact read_tileSeedLaw (tile i) q c exterior ω (fun θ ↦ hcap θ i)

theorem readNominationSeeds_congr {ι : Type*}
    (tile : ι → NominationTile) (i : ι) {ω ω' : Config}
    {seed seed' : ∀ i, TileSeed (tile i)} (hs : seed i = seed' i)
    (hf : ∀ x ∈ (tile i).sites, ω x = ω' x) :
    readNominationSeeds tile ω seed i = readNominationSeeds tile ω' seed' i := by
  have hpattern : tilePattern (tile i) ω = tilePattern (tile i) ω' :=
    funext fun x ↦ hf x x.property
  simp only [readNominationSeeds, hs, hpattern]

/-- The independent inputs used by a local resampling consist of the
physical fillings, the nomination seed at each tile, and the two clocks. -/
abbrev ResamplingSample (ι : Type*) (sites : Finset Vertex) (tile : ι → NominationTile) :=
  (sites → Pairing) × ((∀ i, TileSeed (tile i)) × (ι ⊕ ι → ℝ))

noncomputable def resamplingSampleLaw {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c : ℝ≥0∞) (exterior : Config)
    (hcap : ∀ ω i, (∑ x ∈ (tile i).sites, (tile i).siteMass q c ω x) ≤ 1) :
    Measure (ResamplingSample ι sites tile) :=
  (Measure.pi fun _ : sites ↦ pairingLaw q hq).prod
    ((nominationSeedsLaw tile q c exterior hcap).prod (clockLaw ι))

def readResamplingSample {ι : Type*} {sites : Finset Vertex} {tile : ι → NominationTile}
    (exterior : Config) (a : ResamplingSample ι sites tile) : ExposureOutcome ι sites :=
  (a.1, readNominationSeeds tile (fill sites exterior a.1) a.2.1, a.2.2)

theorem measurable_readResamplingSample {ι : Type*} {sites : Finset Vertex} {tile : ι → NominationTile}
    (exterior : Config) : Measurable (readResamplingSample (sites := sites) (tile := tile) exterior) := by
  intro T hT
  let sectionAt (x : sites → Pairing) (r : (∀ i, TileSeed (tile i)) × (ι ⊕ ι → ℝ)) :=
    (x, readNominationSeeds tile (fill sites exterior x) r.1, r.2)
  have hsection (x : sites → Pairing) : Measurable (sectionAt x) :=
    measurable_const.prodMk
      (((measurable_readNominationSeeds tile _).comp measurable_fst).prodMk measurable_snd)
  have hpre : readResamplingSample (sites := sites) (tile := tile) exterior ⁻¹' T =
      ⋃ x, {x} ×ˢ (sectionAt x ⁻¹' T) := by
    ext a
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨a.1, rfl, h⟩
    · intro h
      obtain ⟨x, hx, hmem⟩ := Set.mem_iUnion.mp h
      have hx' : a.1 = x := Set.mem_singleton_iff.mp hx
      change sectionAt a.1 a.2 ∈ T
      rw [hx']
      exact hmem
  rw [hpre]
  exact MeasurableSet.iUnion fun x ↦ (measurableSet_singleton x).prod (hsection x hT)

/-- Reading the independent seeds produces exactly the project's finite
joint exposure law. There is no auxiliary randomness left in the result. -/
theorem resamplingSampleLaw_map_read {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c : ℝ≥0∞) (exterior : Config)
    (hcap : ∀ ω i, (∑ x ∈ (tile i).sites, (tile i).siteMass q c ω x) ≤ 1) :
    (resamplingSampleLaw sites tile q hq c exterior hcap).map (readResamplingSample exterior) =
      finiteExposureLaw sites exterior tile q hq c (fun x ↦ hcap (fill sites exterior x)) := by
  ext T hT
  rw [Measure.map_apply (measurable_readResamplingSample exterior) hT,
    resamplingSampleLaw, Measure.prod_apply (measurable_readResamplingSample exterior hT),
    finiteExposureLaw_apply_sections _ _ _ _ _ _ _ hT]
  apply lintegral_congr
  intro x
  let getAux (r : (∀ i, TileSeed (tile i)) × (ι ⊕ ι → ℝ)) :
      (ι → Option Vertex) × (ι ⊕ ι → ℝ) := (readNominationSeeds tile (fill sites exterior x) r.1, r.2)
  have hm : Measurable getAux :=
    ((measurable_readNominationSeeds tile _).comp measurable_fst).prodMk measurable_snd
  have hmap : ((nominationSeedsLaw tile q c exterior hcap).prod (clockLaw ι)).map getAux =
      (nominationsLaw tile q c (fill sites exterior x) (hcap (fill sites exterior x))).prod (clockLaw ι) := by
    change Measure.map (Prod.map (readNominationSeeds tile (fill sites exterior x)) id) _ = _
    rw [← Measure.map_prod_map _ _ (measurable_readNominationSeeds tile _) measurable_id,
      readNominationSeeds_law, Measure.map_id]
  rw [← hmap, Measure.map_apply hm (measurable_prodMk_left hT)]
  rfl

/-- Each seed coordinate carries the appropriate data at its physical site
or tile center. A tile's nomination table is one coordinate. -/
abbrev ResamplingCoordinate (ι : Type*) (sites : Finset Vertex) := sites ⊕ (ι ⊕ (ι ⊕ ι))

def ResamplingCoordinate.value {ι : Type*} {sites : Finset Vertex} (tile : ι → NominationTile) :
    ResamplingCoordinate ι sites → Type
  | .inl _ => Pairing
  | .inr (.inl i) => TileSeed (tile i)
  | .inr (.inr _) => ℝ

instance {ι : Type*} {sites : Finset Vertex} (tile : ι → NominationTile)
    (j : ResamplingCoordinate ι sites) : MeasurableSpace (j.value tile) := by
  rcases j with j | j | j <;> unfold ResamplingCoordinate.value <;> infer_instance

noncomputable def resamplingCoordinateLaw {ι : Type*} {sites : Finset Vertex}
    (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞) (exterior : Config)
    (hcap : ∀ ω i, (∑ x ∈ (tile i).sites, (tile i).siteMass q c ω x) ≤ 1) :
    (j : ResamplingCoordinate ι sites) → Measure (j.value tile)
  | .inl _ => pairingLaw q hq
  | .inr (.inl i) => tileSeedLaw (tile i) q c exterior (fun ω ↦ hcap ω i)
  | .inr (.inr k) => ProbabilityTheory.expMeasure (exposureClockRate k)

instance {ι : Type*} {sites : Finset Vertex}
    (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞) (exterior : Config)
    (hcap : ∀ ω i, (∑ x ∈ (tile i).sites, (tile i).siteMass q c ω x) ≤ 1)
    (j : ResamplingCoordinate ι sites) :
    IsProbabilityMeasure (resamplingCoordinateLaw tile q hq c exterior hcap j) := by
  rcases j with j | j | j
  · exact inferInstanceAs (IsProbabilityMeasure (pairingLaw q hq))
  · exact inferInstanceAs (IsProbabilityMeasure (tileSeedLaw (tile j) q c exterior (fun ω ↦ hcap ω j)))
  · exact ProbabilityTheory.isProbabilityMeasure_expMeasure (by cases j <;> norm_num [exposureClockRate])

noncomputable def resamplingSampleEquiv {ι : Type*} {sites : Finset Vertex}
    (tile : ι → NominationTile) :
    ((j : ResamplingCoordinate ι sites) → j.value tile) ≃ᵐ ResamplingSample ι sites tile :=
  (MeasurableEquiv.sumPiEquivProdPi (ResamplingCoordinate.value tile)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (sites → Pairing))
      (MeasurableEquiv.sumPiEquivProdPi (fun j ↦ ResamplingCoordinate.value tile (Sum.inr j : ResamplingCoordinate ι sites))))

/-- All three kinds of seed belong to a single independent product, so a
geometric block is selected by a predicate on its actual coordinates. -/
theorem resamplingSampleEquiv_preserving {ι : Type*} [Fintype ι] (sites : Finset Vertex)
    (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞) (exterior : Config)
    (hcap : ∀ ω i, (∑ x ∈ (tile i).sites, (tile i).siteMass q c ω x) ≤ 1) :
    MeasurePreserving (resamplingSampleEquiv (sites := sites) tile)
      (Measure.pi (resamplingCoordinateLaw tile q hq c exterior hcap))
      (resamplingSampleLaw sites tile q hq c exterior hcap) := by
  let μ := resamplingCoordinateLaw (sites := sites) tile q hq c exterior hcap
  exact ((MeasurePreserving.id (Measure.pi fun _ : sites ↦ pairingLaw q hq)).prod
    (measurePreserving_sumPiEquivProdPi (fun j ↦ μ (.inr j)))).comp
      (measurePreserving_sumPiEquivProdPi μ)

/-- Reassemble a local block of seeds and its exterior, then read the
physical field, nominations and clocks. Its pushforward is the actual
finite exposure law for every chosen block of seed coordinates. -/
theorem exposureLaw_from_resamplingBlocks {ι : Type*} [Fintype ι] (sites : Finset Vertex)
    (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞) (exterior : Config)
    (hcap : ∀ ω i, (∑ x ∈ (tile i).sites, (tile i).siteMass q c ω x) ≤ 1)
    (localSeed : ResamplingCoordinate ι sites → Prop) [DecidablePred localSeed] :
    let μ := resamplingCoordinateLaw (sites := sites) tile q hq c exterior hcap
    let split := MeasurableEquiv.piEquivPiSubtypeProd
      (ResamplingCoordinate.value tile) localSeed
    let decode := readResamplingSample exterior ∘ resamplingSampleEquiv tile ∘ split.symm
    ((Measure.pi fun j : {j // localSeed j} ↦ μ j.val).prod
      (Measure.pi fun j : {j // ¬localSeed j} ↦ μ j.val)).map decode =
        finiteExposureLaw sites exterior tile q hq c (fun x ↦ hcap (fill sites exterior x)) := by
  dsimp only
  let μ := resamplingCoordinateLaw (sites := sites) tile q hq c exterior hcap
  have hsplit := (measurePreserving_piEquivPiSubtypeProd μ localSeed).symm
  have hsample := resamplingSampleEquiv_preserving sites tile q hq c exterior hcap
  have hread := measurable_readResamplingSample (sites := sites) (tile := tile) exterior
  rw [← Measure.map_map hread (hsample.measurable.comp hsplit.measurable),
    (hsample.comp hsplit).map_eq, resamplingSampleLaw_map_read]

/-- Each seed coordinate is placed at the corresponding physical site
or tile center. -/
def resamplingSeedLocation {ι : Type*} {sites : Finset Vertex} (center : ι → Vertex) :
    ResamplingCoordinate ι sites → Vertex
  | .inl x => x.val
  | .inr (.inl i) => center i
  | .inr (.inr (.inl i)) => center i
  | .inr (.inr (.inr i)) => center i

/-- Replacing just the local block leaves each exterior seed exactly
unchanged, even when the coordinates have different value types. -/
theorem resamplingBlocks_agree_outside {ι : Type*} {sites : Finset Vertex}
    (tile : ι → NominationTile)
    (localSeed : ResamplingCoordinate ι sites → Prop) [DecidablePred localSeed]
    (l l' : (j : {j // localSeed j}) → ResamplingCoordinate.value tile j.val)
    (r : (j : {j // ¬localSeed j}) → ResamplingCoordinate.value tile j.val)
    (j : ResamplingCoordinate ι sites) (hj : ¬localSeed j) :
    let split := MeasurableEquiv.piEquivPiSubtypeProd (ResamplingCoordinate.value tile) localSeed
    split.symm (l, r) j = split.symm (l', r) j := by
  dsimp only
  change (Equiv.piEquivPiSubtypeProd localSeed (ResamplingCoordinate.value tile)).symm (l, r) j =
    (Equiv.piEquivPiSubtypeProd localSeed (ResamplingCoordinate.value tile)).symm (l', r) j
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right hj]

/-- The full readout of a change of local seeds preserves all exterior
physical pairings and clocks. An exterior nomination is also unchanged
when its entire tile misses the altered physical seed block. -/
theorem readResamplingSample_agree_off_region {ι : Type*} {sites : Finset Vertex}
    (tile : ι → NominationTile) (exterior : Config) (center : ι → Vertex) (region : Set Vertex)
    (seed seed' : (j : ResamplingCoordinate ι sites) → ResamplingCoordinate.value tile j)
    (h : ∀ j, resamplingSeedLocation center j ∉ region → seed j = seed' j) :
    let out := readResamplingSample exterior (resamplingSampleEquiv tile seed)
    let out' := readResamplingSample exterior (resamplingSampleEquiv tile seed')
    (∀ y ∉ region, fill sites exterior out.1 y = fill sites exterior out'.1 y) ∧
      (∀ k : ι ⊕ ι, resamplingSeedLocation center (.inr (.inr k) : ResamplingCoordinate ι sites) ∉ region →
        out.2.2 k = out'.2.2 k) ∧
      (∀ i, center i ∉ region → (∀ y ∈ (tile i).sites, y ∉ region) →
        out.2.1 i = out'.2.1 i) := by
  classical
  let a := resamplingSampleEquiv tile seed
  let a' := resamplingSampleEquiv tile seed'
  have hf (y : Vertex) (hy : y ∉ region) : fill sites exterior a.1 y = fill sites exterior a'.1 y := by
    by_cases hy' : y ∈ sites
    · rw [fill, fill, dite_eq_left hy', dite_eq_left hy']
      change seed (.inl ⟨y, hy'⟩) = seed' (.inl ⟨y, hy'⟩)
      exact h (.inl ⟨y, hy'⟩) hy
    · simp [fill_visible _ _ _ hy']
  refine ⟨hf, ?_, ?_⟩
  · intro k hk
    exact h (.inr (.inr k)) hk
  · intro i hi htile
    have hseed : a.2.1 i = a'.2.1 i := by
      change seed (.inr (.inl i)) = seed' (.inr (.inl i))
      exact h (.inr (.inl i)) hi
    exact readNominationSeeds_congr tile i hseed (fun y hy ↦ hf y (htile y hy))

end Lorentz.Transport
