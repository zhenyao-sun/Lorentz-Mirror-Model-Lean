module

public import Lorentz.ExposureLifetimeThinning

@[expose] public section

namespace Lorentz.Exposure

open Classical MeasureTheory ArmCollisionSums
open scoped ENNReal

private theorem pi_map_embedding {ι J α : Type*} [Fintype ι] [Fintype J] [MeasurableSpace α]
    (m : ι → Measure α) [∀ i, IsProbabilityMeasure (m i)] (e : J ↪ ι) :
    (Measure.pi m).map (fun f : ι → α ↦ f ∘ e) = Measure.pi (fun j ↦ m (e j)) := by
  let S := Finset.univ.image e
  let f (j : J) : S := ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
  let equiv : J ≃ S := Equiv.ofBijective f ⟨fun _ _ h ↦ e.injective (congrArg Subtype.val h),
    fun i ↦ by obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property; exact ⟨j, Subtype.ext hj⟩⟩
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : J ↦ α) equiv.symm
  have hm : Measurable (S.restrict : (ι → α) → S → α) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have hr : (Measure.pi m).map (S.restrict : (ι → α) → S → α) = Measure.pi (fun i : S ↦ m i.val) := by
    rw [← Measure.infinitePi_eq_pi, Measure.infinitePi_map_restrict]
  have hr' : (Measure.pi (fun i : S ↦ m i.val)).map reindex = Measure.pi (fun j ↦ m (e j)) := by
    have he (i : S) : e (equiv.symm i) = i.val := congrArg Subtype.val (equiv.apply_symm_apply i)
    simpa only [he] using Measure.pi_map_piCongrLeft equiv.symm (fun j ↦ m (e j))
  have he : (fun f : ι → α ↦ f ∘ e) = reindex ∘ S.restrict := by
    funext g j
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J ↦ α) equiv.symm (S.restrict g) (equiv j)
    calc
      _ = S.restrict g (equiv j) := by
        change g (e j) = g (equiv j).val
        rw [show equiv j = f j from rfl]
      _ = _ := by simpa only [reindex, Function.comp_apply, Equiv.symm_apply_apply] using h.symm
  rw [he, ← Measure.map_map reindex.measurable hm, hr, hr']

/-- Integrating unused nomination coordinates gives the original law on
a reindexed subgrid, with the physical filling unchanged. -/
theorem fieldNominationLaw_map_embedding {ι J : Type*} [Fintype ι] [Fintype J]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (e : J ↪ ι) :
    (fieldNominationLaw sites exterior tile q hq c hcap).map
      (fun z ↦ (z.1, z.2 ∘ e)) =
      fieldNominationLaw sites exterior (tile ∘ e) q hq c (fun x i ↦ hcap x (e i)) := by
  let read := fun z : (sites → Pairing) × (ι → Option Vertex) ↦ (z.1, z.2 ∘ e)
  have hm : Measurable read := measurable_fst.prodMk
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (e i)).comp measurable_snd)
  ext E hE
  rw [Measure.map_apply hm hE, fieldNominationLaw_apply_sections _ _ _ _ _ _ _ (hm hE),
    fieldNominationLaw_apply_sections _ _ _ _ _ _ _ hE]
  apply lintegral_congr
  intro x
  let readNom (n : ι → Option Vertex) := n ∘ e
  have hreadNom : Measurable readNom := Measurable.of_eval fun i ↦ measurable_pi_apply (e i)
  have hNom : (nominationsLaw tile q c (fill sites exterior x) (hcap x)).map readNom =
      nominationsLaw (tile ∘ e) q c (fill sites exterior x) (fun i ↦ hcap x (e i)) :=
    pi_map_embedding (fun i ↦ ((tile i).law q c (fill sites exterior x) (hcap x i)).toMeasure) e
  change nominationsLaw tile q c (fill sites exterior x) (hcap x) (readNom ⁻¹' (Prod.mk x ⁻¹' E)) = _
  rw [← Measure.map_apply hreadNom (measurable_prodMk_left hE), hNom]

private theorem retainedCount_restrict_embedding {ι J : Type*} [Fintype ι] [Fintype J]
    {inside : Finset Vertex} (core : Finset Vertex) (ω : Config) (nom : ι → Option Vertex)
    (keep : ι → Bool) (a : CutStub inside) (e : J ↪ ι)
    (hcore : ∀ i x, nom i = some x → x ∈ core → i ∈ Set.range e) :
    retainedCount core ω nom keep a = retainedCount core ω (nom ∘ e) (keep ∘ e) a := by
  classical
  let I := Finset.univ.filter fun i ↦ keep i = true ∧ terminalUses core ω nom a i
  let J' := Finset.univ.filter fun j ↦ keep (e j) = true ∧ terminalUses core ω nom a (e j)
  have he : I = J'.map e := by
    ext i
    constructor
    · intro hi
      obtain ⟨_, hkeep, x, hx, hnom, _⟩ := Finset.mem_filter.mp hi
      obtain ⟨j, rfl⟩ := hcore i x hnom hx
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  change I.card = J'.card
  rw [he, Finset.card_map]

/-- A subgrid containing all nominations that could lie in the anchor
core retains the exact collision statistic. Lifetime thinning remains
independent after the reindexing. -/
theorem integral_sampleTerminalMoment_restrict_embedding {ι J : Type} [Fintype ι] [Fintype J]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (inside core : Finset Vertex) (time : ℝ) (hTime : 0 ≤ time) (e : J ↪ ι)
    (hcore : ∀ᵐ z ∂finiteExposureLaw sites exterior tile q hq c hcap,
      ∀ i x, z.2.1 i = some x → x ∈ core → i ∈ Set.range e) :
    let μ := finiteExposureLaw sites exterior tile q hq c hcap
    let ν := finiteExposureLaw sites exterior (tile ∘ e) q hq c (fun f i ↦ hcap f (e i))
    (∫ z, terminalMoment exterior inside core (z, potentialAnchorMask time z.2.2) ∂μ) =
      ∫ z, terminalMoment exterior inside core (z, potentialAnchorMask time z.2.2) ∂ν := by
  let μ := finiteExposureLaw sites exterior tile q hq c hcap
  let ν := finiteExposureLaw sites exterior (tile ∘ e) q hq c (fun f i ↦ hcap f (e i))
  let F (K : Type) := ((sites → Pairing) × (K → Option Vertex)) × (K → Bool)
  let P (K : Type) [Fintype K] (z : F K) : ℝ :=
    ∑ a ∈ terminals inside (fill sites exterior z.1.1),
      (retainedCount core (fill sites exterior z.1.1) z.1.2 z.2 a : ℝ)^2
  let ρ := lifetimeRetention time hTime
  let readι (z : ExposureOutcome ι sites) : F ι := ((z.1, z.2.1), potentialAnchorMask time z.2.2)
  let readJ (z : ExposureOutcome J sites) : F J := ((z.1, z.2.1), potentialAnchorMask time z.2.2)
  let reindex (z : F ι) : F J := ((z.1.1, z.1.2 ∘ e), z.2 ∘ e)
  have hReadι : Measurable readι :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk
      ((measurable_potentialAnchorMask time).comp measurable_snd.snd)
  have hReadJ : Measurable readJ :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk
      ((measurable_potentialAnchorMask time).comp measurable_snd.snd)
  have hR : Measurable reindex :=
    (measurable_fst.fst.prodMk (Measurable.of_eval fun j ↦ (measurable_pi_apply (e j)).comp measurable_fst.snd)).prodMk
      (Measurable.of_eval fun j ↦ (measurable_pi_apply (e j)).comp measurable_snd)
  have hMap : μ.map (reindex ∘ readι) = ν.map readJ := by
    rw [← Measure.map_map hR hReadι]
    let nomRead (z : (sites → Pairing) × (ι → Option Vertex)) := (z.1, z.2 ∘ e)
    let maskRead (f : ι → Bool) := f ∘ e
    have hNom : Measurable nomRead := measurable_fst.prodMk
      (Measurable.of_eval fun j ↦ (measurable_pi_apply (e j)).comp measurable_snd)
    have hMask : Measurable maskRead := Measurable.of_eval fun j ↦ measurable_pi_apply (e j)
    change ((μ.map readι).map (Prod.map nomRead maskRead)) = _
    rw [show μ.map readι = _ from finiteExposureLaw_map_lifetime_retained sites exterior tile q hq c hcap time hTime,
      show ν.map readJ = _ from finiteExposureLaw_map_lifetime_retained sites exterior (tile ∘ e) q hq c
        (fun f i ↦ hcap f (e i)) time hTime,
      ← Measure.map_prod_map _ _ hNom hMask]
    rw [show (fieldNominationLaw sites exterior tile q hq c hcap).map nomRead = _ from
      fieldNominationLaw_map_embedding sites exterior tile q hq c hcap e]
    congr 1
    exact pi_map_embedding (fun _ ↦ ProbabilityTheory.bernoulliMeasure true false ρ) e
  have hP : Measurable (P J) := measurable_of_countable _
  change (∫ z, P ι (readι z) ∂μ) = ∫ z, P J (readJ z) ∂ν
  calc
    _ = ∫ z, P J (reindex (readι z)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hcore] with z hz
      unfold P
      apply Finset.sum_congr rfl
      intro a _
      rw [retainedCount_restrict_embedding core _ _ _ a e hz]
    _ = _ := by
      calc
        _ = ∫ z, P J z ∂μ.map (reindex ∘ readι) := (integral_map (hR.comp hReadι).aemeasurable
          hP.aestronglyMeasurable).symm
        _ = _ := by rw [hMap, integral_map hReadJ.aemeasurable hP.aestronglyMeasurable]

/-- The lattice reference tile below a cell center in both coordinates. -/
def cellGridOrigin (anchor center : Vertex) (b : ℕ) : Vertex :=
  ((center.1 - anchor.1) / (20 * (2 : ℤ)^b), (center.2 - anchor.2) / (20 * (2 : ℤ)^b))

/-- Recenter the original grid indices around the selected cell and
keep the square needed by the local collision estimate. -/
def cellCollisionGrid (grid : Finset Vertex) (anchor center : Vertex) (b a : ℕ) : Finset Vertex :=
  (grid.image fun i ↦ i - cellGridOrigin anchor center b) ∩ square 0 (2^(a-b))

def cellCollisionGridEmbedding (grid : Finset Vertex) (anchor center : Vertex) (b a : ℕ) :
    cellCollisionGrid grid anchor center b a ↪ grid where
  toFun i := ⟨i.val + cellGridOrigin anchor center b, by
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (Finset.mem_inter.mp i.property).1
    rw [← he, sub_add_cancel]
    exact hj⟩
  inj' := by
    intro i j h
    apply Subtype.ext
    exact add_right_cancel (congrArg Subtype.val h)

theorem cellCollisionGrid_center (grid : Finset Vertex) (anchor center : Vertex) (b a : ℕ)
    (i : cellCollisionGrid grid anchor center b a) :
    tileCenter (tileCenter anchor b (cellGridOrigin anchor center b)) b i.val =
      tileCenter anchor b (cellCollisionGridEmbedding grid anchor center b a i).val := by
  change tileCenter (tileCenter anchor b (cellGridOrigin anchor center b)) b i.val =
    tileCenter anchor b (i.val + cellGridOrigin anchor center b)
  ext <;> simp only [tileCenter, Prod.fst_add, Prod.snd_add] <;> ring

private theorem cellGrid_coordinate (origin center index d N : ℤ) (hd : 0 < d) (hN : 1 ≤ N)
    (hbelow : center - d*N - d ≤ origin + (20*d)*index)
    (habove : origin + (20*d)*index ≤ center + d*N + d) :
    -N ≤ index - (center-origin)/(20*d) ∧ index - (center-origin)/(20*d) ≤ N := by
  let m := 20*d
  let j := index - (center-origin)/m
  let r := (center-origin)%m
  have hm : 0 < m := by dsimp [m]; omega
  have hrem0 : 0 ≤ r := Int.emod_nonneg _ hm.ne'
  have hrem1 : r < m := Int.emod_lt_of_pos _ hm
  have heq := Int.mul_ediv_add_emod (center-origin) m
  have hej : m*j = origin + m*index - center + r := by
    change m * (index - (center-origin)/m) = _
    rw [mul_sub]
    linarith only [heq]
  change center - d*N - d ≤ origin + m*index at hbelow
  change origin + m*index ≤ center + d*N + d at habove
  have hprod := mul_nonneg hd.le (show 0 ≤ N-1 by omega)
  have hlow : m * (-(N+1)) < m*j := by
    dsimp [m] at *
    nlinarith only [hbelow, hrem0, hej, hprod, hd]
  have hhigh : m*j < m * (N+1) := by
    dsimp [m] at *
    nlinarith only [habove, hrem1, hej, hprod, hd]
  have h1 := lt_of_mul_lt_mul_left hlow hm.le
  have h2 := lt_of_mul_lt_mul_left hhigh hm.le
  change -N ≤ j ∧ j ≤ N
  omega

theorem mem_cellCollisionGrid_of_center_mem (grid : Finset Vertex) (anchor center : Vertex)
    {b a : ℕ} (hba : b ≤ a) (i : grid)
    (hi : tileCenter anchor b i.val ∈ square center (2^a + 2^b)) :
    i.val - cellGridOrigin anchor center b ∈ cellCollisionGrid grid anchor center b a := by
  let N : ℤ := (2 : ℤ)^(a-b)
  let d : ℤ := (2 : ℤ)^b
  have hd : 0 < d := by dsimp [d]; positivity
  have hN : 1 ≤ N := by dsimp [N]; exact one_le_pow₀ (by norm_num)
  have hScale : ((2^a : ℕ) : ℤ) = d*N := by
    dsimp [d, N]
    rw [← pow_add, Nat.add_sub_cancel' hba]
  obtain ⟨h1,h2,h3,h4⟩ := (mem_square _ _ _).mp hi
  simp only [tileCenter, Nat.cast_add, hScale, Nat.cast_pow, Nat.cast_ofNat, ← show d = (2 : ℤ)^b from rfl]
    at h1 h2 h3 h4
  have hX := cellGrid_coordinate anchor.1 center.1 i.val.1 d N hd hN
    (by linarith only [h1]) (by linarith only [h2])
  have hY := cellGrid_coordinate anchor.2 center.2 i.val.2 d N hd hN
    (by linarith only [h3]) (by linarith only [h4])
  refine Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ i.property, ?_⟩
  rw [mem_square]
  push_cast
  simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add]
  exact ⟨hX.1,hX.2,hY.1,hY.2⟩

/-- Every tile that can nominate in the physical core occurs in the
reindexed local collision grid. -/
theorem mem_range_cellCollisionGridEmbedding (grid : Finset Vertex) (anchor center : Vertex)
    {b a : ℕ} (hba : b ≤ a) (i : grid) (x : Vertex)
    (hx : x ∈ square (tileCenter anchor b i.val) (2^b))
    (hcore : x ∈ entranceAnchorCore center (2^a)) :
    i ∈ Set.range (cellCollisionGridEmbedding grid anchor center b a) := by
  let o := cellGridOrigin anchor center b
  let j := i.val - o
  have hcore' := (mem_square _ _ _).mp
    (square_mono center (Nat.div_le_self (2^a) 2) hcore)
  have hTile := (mem_square _ _ _).mp hx
  have hi : tileCenter anchor b i.val ∈ square center (2^a + 2^b) := by
    rw [mem_square]
    simp only [Nat.cast_add]
    obtain ⟨h1,h2,h3,h4⟩ := hcore'
    obtain ⟨g1,g2,g3,g4⟩ := hTile
    omega
  have hj : j ∈ cellCollisionGrid grid anchor center b a :=
    mem_cellCollisionGrid_of_center_mem grid anchor center hba i hi
  refine ⟨⟨j, hj⟩, Subtype.ext ?_⟩
  change (i.val - o) + o = i.val
  exact sub_add_cancel _ _

end Lorentz.Exposure
