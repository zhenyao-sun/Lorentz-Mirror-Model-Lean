module

public import Lorentz.NominatedCatalogExposure
public import Lorentz.NominatedFirstLossGeometry
public import Lorentz.NominatedRouteBounds

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Geometry Exposure Surgery MeasureTheory
open scoped Classical ENNReal

abbrev NominatedArmLine (v : ℕ) := Fin 4 × NominatedUKey v (fun _ : Unit ↦ v - 17)

theorem nominated_arm_unit_eq (v : ℕ) (hv : 17 ≤ v) :
    nominatedUUnit (v - 17) = 2 ^ (v - 11) := (nominated_arm_mesh_parameters v hv).1

/-- The first-loss probability on the common good event, using the
actual first blank return, the actual catalog at its exact mesh, and
the signed-frame terminal or confined-circuit inverse. -/
theorem nominated_firstLoss_good_catalog_weight {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (i : ι) (a : Vertex) (b v m : ℕ) (hv : 17 ≤ v) (hRange : b + 10 ≤ v)
    (hTile : (tile i).sites ⊆ square a (2 ^ b)) (hSites : square a (2 ^ (v + 3)) ⊆ sites) :
    let failure (n : Fin 4) := nominatedCatalogFailure v (fun _ : Unit ↦ v - 17) exterior a n.val m
    (m : ℝ≥0∞) * (finiteExposureLaw sites exterior tile q hq mass hcap)
      (firstArmLoss exterior i v ∩ Prod.fst ⁻¹' (⋃ n, failure n)ᶜ) ≤
      768 * finiteEnergy q * (Fintype.card (NominatedArmLine v) : ℝ≥0∞) := by
  classical
  intro failure
  let Good : Set (sites → Pairing) := (⋃ n, failure n)ᶜ
  let j : ({i} : Finset ι) := ⟨i, Finset.mem_singleton_self _⟩
  let E : Set (NominatedRecord sites {i}) := {z | z.1 ∈ Good ∧
    ∃ x ∈ (tile i).sites, z.2 j = some x ∧ ¬ blankReturn (fill sites exterior z.1) x v ∧
      blankReturn (fill sites exterior z.1) x (v + 1)}
  let back (l : NominatedArmLine v) (z : NominatedRecord sites {i}) :=
    match z.2 j with
    | none => ∅
    | some x => nominatedFrameCandidates a l.1.val (nomineeAtLineCandidates (nominatedUCut l.2))
      (fill sites exterior z.1) x x
  let μ := finiteExposureLaw sites exterior tile q hq mass hcap
  let N : Set (ExposureOutcome ι sites) := {z | ∀ x, z.2.1 i = some x → x ∈ (tile i).sites}
  have hN : μ Nᶜ = 0 := ae_iff.mp (ae_nomination_mem_tile exterior tile q hq mass hcap i)
  have hE : nominatedRecord {i} ⁻¹' E =
      (firstArmLoss exterior i v ∩ Prod.fst ⁻¹' Good) ∩ N := by
    ext z
    change (z.1 ∈ Good ∧ ∃ x ∈ (tile i).sites, z.2.1 i = some x ∧ _ ∧ _) ↔
      ((∃ y, z.2.1 i = some y ∧ _ ∧ _) ∧ _) ∧
        ∀ x, z.2.1 i = some x → x ∈ (tile i).sites
    constructor
    · rintro ⟨hg,x,hx,he,hn,hy⟩
      exact ⟨⟨⟨x,he,hn,hy⟩,hg⟩, fun y hy ↦ Option.some.inj (he.symm.trans hy) ▸ hx⟩
    · rintro ⟨⟨⟨x,hx,hn,hy⟩,hg⟩,hN'⟩
      exact ⟨hg,x,hN' x hx,hx,hn,hy⟩
  change (m : ℝ≥0∞) * μ (firstArmLoss exterior i v ∩ Prod.fst ⁻¹' Good) ≤ _
  rw [← measure_inter_conull hN, ← hE]
  let l₀ : NominatedUKey v (fun _ : Unit ↦ v - 17) := ⟨(), nominatedTemplateKey _ 0,
    Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
  let : Nonempty (NominatedArmLine v) := ⟨(0,l₀)⟩
  refine nominatedSwitch_measure_mul_le_of_families exterior tile q hq mass hcap
    {i} E m 768 back ?_ ?_
  · intro l z
    cases h : z.2 j with
    | none => simp [back, h]
    | some x =>
      simpa only [back, h] using nominatedFrameCandidates_card_le a l.1.val
        (nomineeAtLineCandidates (nominatedUCut l.2)) (fill sites exterior z.1) x x 768
        (nomineeAtLineCandidates_card_le _)
  · rintro z ⟨hg,x,hx,hnom,hlo,hhi⟩
    let ω := fill sites exterior z.1
    have hRet (n : Fin 4) (near : Vertex) (hNear : near ∈ square 0 (2 ^ (v + 2))) :
        let s := 2 ^ (v - 11)
        m ≤ (lowerReturnStarts (nominatedSupportCut v s (externalLineIndex (-near.2) s))
          near s (nominatedFrameField a n.val ω)).card := by
      intro s
      obtain ⟨l,_,_,hCount⟩ := nominatedUKey_returns_at_extreme (fun _ : Unit ↦ v - 17)
        () near hNear (nominatedFrameField a n.val ω)
      have hGood : m ≤ (lowerReturnStarts (nominatedUCut l) (nominatedUNear l)
          (nominatedUUnit (v - 17)) (nominatedFrameField a n.val ω)).card := by
        apply Nat.le_of_not_gt
        intro h
        exact hg (Set.mem_iUnion.mpr ⟨n, l, h⟩)
      rw [hCount, nominated_arm_unit_eq v hv] at hGood
      exact hGood
    obtain ⟨n,near,hNear,D,hD,hSwitch⟩ := nominated_firstLoss_support_switches a x ω
      (tile i).sites b v m hv hRange hTile hx hlo hhi
      (fun n ↦ nominated_catalog_padding a v n.val hSites) hRet
    obtain ⟨l,_,hEq,_⟩ := nominatedUKey_returns_at_extreme (fun _ : Unit ↦ v - 17) () near hNear
      (nominatedFrameField a n.val ω)
    have hEq' : nominatedUCut l = nominatedSupportCut v (2 ^ (v - 11))
        (externalLineIndex (-near.2) (2 ^ (v - 11))) := by simpa [nominated_arm_unit_eq v hv] using hEq
    refine ⟨(n,l), D, hD, fun y hy ↦ ?_⟩
    obtain ⟨hMiss,p,hp,hinv⟩ := hSwitch y hy
    refine ⟨fun k hk h ↦ hMiss (Finset.mem_singleton.mp hk ▸ h), p, ?_, ?_⟩
    · simpa [ω,fill,y.property] using hp
    · simpa [back, hnom, fill_update_eq_switch, hEq', ω] using hinv

/-- Uniform size bound for the actual arm-loss return catalog,
measured in the tile frame. -/
def nominatedArmCatalogCap : ℕ := 4 * (2 * 2 ^ 13 + 1)^2

theorem nominatedArmCatalog_card_le (v : ℕ) (hv : 17 ≤ v) :
    Fintype.card (NominatedUKey v (fun _ : Unit ↦ v - 17)) ≤ nominatedArmCatalogCap := by
  rw [Fintype.card_sigma]
  simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.card_coe, nominated_arm_unit_eq v hv]
  simpa [nominatedArmCatalogCap] using nominatedTemplateKeys_card_le v 11 1 (by omega) (by decide)

/-- The actual first-loss rate from the one axial crossbar mean at the
first-loss mesh. The only quantitative assumptions are the common
backward comparison, the crossbar mean and its large-mean thresholds. -/
theorem nominated_firstLoss_probability_le_of_crossbar {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (i : ι) (a : Vertex) (b v : ℕ) (hv : 17 ≤ v) (hRange : b + 10 ≤ v)
    (hTile : (tile i).sites ⊆ square a (2 ^ b)) (hSites : square a (2 ^ (v + 3)) ⊆ sites)
    (B c : ℝ) (hB : 0 ≤ B) (hBack : BackwardPackingBound q hq B) (hc : 0 < c)
    (hK : 3072 ≤ κ q hq v) (hcK : 65536 ≤ c * κ q hq v)
    (hζK : 4 ≤ meshReturnFraction q c B 17 * κ q hq v)
    (hMean : let m : ℕ := 4 * 2 ^ (v - 17)
      c * κ q hq v ≤ ∫ ω, (LocalCounts.orientedWindowCount (lowerUCenter 0 0 m)
        (lowerUCenterTest 0 0 m) ω : ℝ) ∂iidLaw q hq) :
    let ζ := meshReturnFraction q c B 17
    let cap' : ℝ := 4 * nominatedArmCatalogCap
    (finiteExposureLaw sites exterior tile q hq mass hcap).real (firstArmLoss exterior i v) ≤
      (768 * (finiteEnergy q).toReal * cap' / (ζ / 4) + cap' * (1536 / ζ)) / κ q hq v := by
  intro ζ cap'
  let w : Unit → ℕ := fun _ ↦ v - 17
  have hζ : 0 < ζ := meshReturnFraction_pos q c B hq hc hB _
  have hK₀ : 0 < κ q hq v := by linarith
  obtain ⟨m,hm,hTail⟩ := nominatedU_catalog_return_tails v 17 w q hq B hB hBack
    c hc hK hcK hζK (fun _ ↦ ⟨by dsimp [w]; omega, by dsimp [w]; omega⟩)
    (fun _ ↦ (nominated_arm_mesh_parameters v hv).2) (fun _ ↦ hMean)
  let f (n : Fin 4) := nominatedCatalogFailure (sites := sites) v w exterior a n.val m
  let ν := (iidLaw q hq).map sites.restrict
  let N : ℝ := Fintype.card (NominatedUKey v w)
  let e : ℝ := Real.exp (-(ζ * κ q hq v) / 1536)
  have hM : 0 < m := by exact_mod_cast (mul_pos (by positivity : 0 < ζ / 4) hK₀).trans_le hm
  have hN : N ≤ nominatedArmCatalogCap := by
    change (Fintype.card (NominatedUKey v w) : ℝ) ≤ nominatedArmCatalogCap
    exact Nat.cast_le.mpr (nominatedArmCatalog_card_le v hv)
  have hf (n : Fin 4) : ν.real (f n) ≤ N * e := by
    rw [nominatedCatalogFailure_measureReal_eq v w exterior q hq a n.val m hSites]
    exact hTail
  have hbad : ν.real (⋃ n, f n) ≤ cap' * e := by
    calc
      _ ≤ ∑ n, ν.real (f n) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin 4, N * e := Finset.sum_le_sum fun n _ ↦ hf n
      _ = 4 * (N * e) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        change 4 * (N * e) ≤ (4 * (nominatedArmCatalogCap : ℝ)) * e
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN (Real.exp_nonneg _)) (by norm_num)
  let C : ℝ≥0∞ := 768 * finiteEnergy q * (Fintype.card (NominatedArmLine v) : ℝ≥0∞)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) (finiteEnergy_ne_top _ hq)) (ENNReal.natCast_ne_top _)
  have hP := nominated_probability_le_of_good_switches exterior tile q hq mass hcap
    (firstArmLoss exterior i v) (⋃ n, f n)ᶜ m hM C hC
    (nominated_firstLoss_good_catalog_weight exterior tile q hq mass hcap i a b v m hv hRange hTile hSites)
  have hC' : C.toReal ≤ 768 * (finiteEnergy q).toReal * cap' := by
    simp only [C, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN (by norm_num)) (by positivity)
  have hInv : C.toReal / m ≤
      (768 * (finiteEnergy q).toReal * cap' / (ζ / 4)) / κ q hq v := by
    rw [div_div]
    exact (div_le_div_of_nonneg_left ENNReal.toReal_nonneg (by positivity) hm).trans
      (div_le_div_of_nonneg_right hC' (by positivity))
  have hExp : e ≤ (1536 / ζ) / κ q hq v := by
    have hη : 0 < ζ * κ q hq v / 1536 := by positivity
    have hh := Real.mul_exp_neg_le_exp_neg_one (ζ * κ q hq v / 1536)
    have hh' : e * (ζ * κ q hq v / 1536) ≤ 1 := by
      rw [mul_comm, show e = Real.exp (-(ζ * κ q hq v / 1536)) by
        dsimp [e]; rw [neg_div]]
      exact hh.trans (Real.exp_le_one_iff.mpr (by norm_num))
    have he := (le_div_iff₀ hη).mpr hh'
    convert he using 1
    field_simp
  calc
    _ ≤ C.toReal / m + ν.real (⋃ n, f n) := by simpa only [compl_compl] using hP
    _ ≤ _ := by
      rw [add_div]
      refine add_le_add hInv (hbad.trans ?_)
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hExp (by dsimp [cap']; positivity)

end Lorentz.ArmCollisionSums
