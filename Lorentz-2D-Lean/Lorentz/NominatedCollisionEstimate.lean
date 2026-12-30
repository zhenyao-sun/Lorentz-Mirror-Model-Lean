module

public import Lorentz.NominatedCollisionSwitchAssembly
public import Lorentz.NominatedRouteBounds

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Geometry Exposure Surgery MeasureTheory
open scoped Classical ENNReal

/-- The actual collision scale slices are weighted on the event where
every fixed physical template has enough returning paths. The decoder
uses only the nominated sites and the fixed frame and template label. -/
theorem nominated_collision_good_catalog_weight {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (exterior : Config) (Q : ι → NominationSquare) (cap : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ ((Q i).nominationTile (cap i)).sites,
        ((Q i).nominationTile (cap i)).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (i j : ι) (a c : Vertex) (inside core : Finset Vertex) (b k m : ℕ)
    (hGap : b + 24 ≤ k) (hk : 30 ≤ k)
    (hQ : 4 ≤ (Q i).size) (hR : 4 ≤ (Q j).size)
    (hTileQ : (Q i).rectangle.vertices ⊆ square a (2 ^ b))
    (hTileR : (Q j).rectangle.vertices ⊆ square c (2 ^ b))
    (hSites : square a (2 ^ (k + 3)) ⊆ sites) :
    let tile (u : ι) := (Q u).nominationTile (cap u)
    let failure (n : Fin 4) := nominatedCatalogFailure k (nominatedCollisionMeshIndex k) exterior a n.val m
    let bin (ω : Config) (A : CutStub inside) (x y : Vertex) :=
      ∃ S : NominatedArcSegment ω A x y, 2 ^ k ≤ S.diameter ∧ S.diameter < 2 ^ (k + 1)
    (m : ℝ≥0∞) * (finiteExposureLaw sites exterior tile q hq mass hcap)
      (nominatedCollisionSlice exterior inside core i j bin Set.univ ∩
        Prod.fst ⁻¹' (⋃ n, failure n)ᶜ) ≤
      768 * finiteEnergy q * (Fintype.card (NominatedCollisionLine k) : ℝ≥0∞) := by
  classical
  intro tile failure bin
  let marked : Finset ι := {i,j}
  let i' : marked := ⟨i,Finset.mem_insert_self _ _⟩
  let j' : marked := ⟨j,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  let Good : Set (sites → Pairing) := (⋃ n, failure n)ᶜ
  let E : Set (NominatedRecord sites marked) :=
    {z | let ω := fill sites exterior z.1
         z.1 ∈ Good ∧ ∃ x ∈ core, ∃ y ∈ core,
           z.2 i' = some x ∧ z.2 j' = some y ∧ (Q i).isChoice (cap i) ω x ∧
             (Q j).isChoice (cap j) ω y ∧
             ∃ A ∈ terminals inside ω, touches x (A.trace ω) ∧
               touches y (A.trace ω) ∧ bin ω A x y}
  let back (l : NominatedCollisionLine k) (z : NominatedRecord sites marked) :=
    match z.2 i', z.2 j' with
    | some x, some y => nominatedCollisionDecode k a l (fill sites exterior z.1) x y
    | _, _ => ∅
  let μ := finiteExposureLaw sites exterior tile q hq mass hcap
  let N : Set (ExposureOutcome ι sites) := {z |
    (∀ x, z.2.1 i = some x → (Q i).isChoice (cap i) (fill sites exterior z.1) x) ∧
    (∀ y, z.2.1 j = some y → (Q j).isChoice (cap j) (fill sites exterior z.1) y)}
  have hN : μ Nᶜ = 0 := by
    apply ae_iff.mp
    filter_upwards [ae_nomination_mem_choices exterior tile q hq mass hcap i,
      ae_nomination_mem_choices exterior tile q hq mass hcap j] with z hi hj
    exact ⟨fun x hx ↦ ((Q i).mem_choices _ _ _).mp (hi x hx),
      fun y hy ↦ ((Q j).mem_choices _ _ _).mp (hj y hy)⟩
  let event := nominatedCollisionSlice (sites := sites) exterior inside core i j bin (Set.univ : Set Config)
  have hE : nominatedRecord marked ⁻¹' E =
      (event ∩ Prod.fst ⁻¹' Good) ∩ N := by
    ext z
    constructor
    · rintro ⟨hg,x,hx,y,hy,hni,hnj,hq',hr',A,hA,hxt,hyt,hb⟩
      exact ⟨⟨⟨trivial,x,hx,y,hy,hni,hnj,A,hA,hxt,hyt,hb⟩,hg⟩,
        (fun u hu ↦ Option.some.inj (hni.symm.trans hu) ▸ hq'),
        (fun u hu ↦ Option.some.inj (hnj.symm.trans hu) ▸ hr')⟩
    · rintro ⟨⟨⟨_,x,hx,y,hy,hni,hnj,A,hA,hxt,hyt,hb⟩,hg⟩,hni',hnj'⟩
      exact ⟨hg,x,hx,y,hy,hni,hnj,hni' x hni,hnj' y hnj,A,hA,hxt,hyt,hb⟩
  change (m : ℝ≥0∞) * μ (event ∩ Prod.fst ⁻¹' Good) ≤ _
  rw [← measure_inter_conull hN, ← hE]
  let l₀ : NominatedUKey k (nominatedCollisionMeshIndex k) :=
    ⟨0, nominatedTemplateKey _ 0, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
  let : Nonempty (NominatedCollisionLine k) := ⟨(false,0,l₀)⟩
  refine nominatedSwitch_measure_mul_le_of_families exterior tile q hq mass hcap marked E m 768 back ?_ ?_
  · intro l z
    cases hi : z.2 i' <;> cases hj : z.2 j' <;>
      simp [back, hi, hj, nominatedCollisionDecode_card_le]
  · rintro z ⟨hg,x,_,y,_,hni,hnj,hqx,hrx,A,_,_,_,⟨S,hlo,hhi⟩⟩
    let ω := fill sites exterior z.1
    have hRet n l : m ≤ (lowerReturnStarts (nominatedUCut l) (nominatedUNear l)
       (nominatedUUnit (nominatedCollisionMeshIndex k l.1)) (nominatedFrameField a (n : Fin 4).val ω)).card :=
      Nat.le_of_not_gt (fun h ↦ hg (Set.mem_iUnion.mpr ⟨n,l,h⟩))
    obtain ⟨l,D,hD,h⟩ := nominated_collision_switches_of_segment S (Q i) (Q j)
      (cap i) (cap j) a c b k m hGap hk hTileQ hTileR hQ hR hqx hrx hSites hlo hhi hRet
    refine ⟨l,D,hD,fun u hu ↦ ?_⟩
    obtain ⟨hMiss,p,hp,hInv⟩ := h u hu
    refine ⟨fun v hv hTile ↦ hMiss ?_, p, ?_, ?_⟩
    · rcases Finset.mem_insert.mp hv with h | h
      · exact Finset.mem_union_left _ (h ▸ hTile)
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mp h ▸ hTile)
    · simpa [ω,fill,u.property] using hp
    · simpa [back, hni, hnj, fill_update_eq_switch, ω] using hInv

def nominatedCollisionCatalogCap : ℕ := 3 * (4 * (2 * 2 ^ 26 + 1)^2)

theorem nominatedCollisionCatalog_card_le (k : ℕ) (hk : 30 ≤ k) :
    Fintype.card (NominatedUKey k (nominatedCollisionMeshIndex k)) ≤ nominatedCollisionCatalogCap := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ t : Fin 3, (4 * (2 * 2 ^ 26 + 1)^2 : ℕ) := by
      apply Finset.sum_le_sum
      intro t _
      rw [Fintype.card_coe, nominated_collision_unit_eq k hk t]
      exact nominatedTemplateKeys_card_le k 24 _ (by omega) (by fin_cases t <;> decide)
    _ = _ := by simp [nominatedCollisionCatalogCap]

/-- The unconditional slice rate from the exact three mesh means, with
all loss from the physical catalog paid before sampling nominations. -/
theorem nominated_collision_slice_probability_le_of_crossbars
    {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (exterior : Config) (Q : ι → NominationSquare) (cap : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ ((Q i).nominationTile (cap i)).sites,
        ((Q i).nominationTile (cap i)).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (i j : ι) (a c : Vertex) (inside core : Finset Vertex) (b k : ℕ)
    (hGap : b + 24 ≤ k) (hk : 30 ≤ k)
    (hQ : 4 ≤ (Q i).size) (hR : 4 ≤ (Q j).size)
    (hTileQ : (Q i).rectangle.vertices ⊆ square a (2 ^ b))
    (hTileR : (Q j).rectangle.vertices ⊆ square c (2 ^ b))
    (hSites : square a (2 ^ (k + 3)) ⊆ sites)
    (B η : ℝ) (hB : 0 ≤ B) (hBack : BackwardPackingBound q hq B) (hη : 0 < η)
    (hK : 3072 ≤ κ q hq k) (hηK : 65536 ≤ η * κ q hq k)
    (hζK : 4 ≤ meshReturnFraction q η B 30 * κ q hq k)
    (hMeans : ∀ t : Fin 3, let m : ℕ := 4 * 2 ^ (nominatedCollisionMeshIndex k t)
      η * κ q hq k ≤ ∫ ω, (LocalCounts.orientedWindowCount (lowerUCenter 0 0 m)
        (lowerUCenterTest 0 0 m) ω : ℝ) ∂iidLaw q hq) :
    let ζ := meshReturnFraction q η B 30
    let cap' : ℝ := nominatedCollisionCatalogCap
    (finiteExposureLaw sites exterior (fun u ↦ (Q u).nominationTile (cap u)) q hq mass hcap).real
      (nominatedCollisionSlice exterior inside core i j (fun ω A x y ↦
        ∃ S : NominatedArcSegment ω A x y, 2 ^ k ≤ S.diameter ∧ S.diameter < 2 ^ (k + 1))
        Set.univ) ≤
      (768 * (finiteEnergy q).toReal * (8 * cap') / (ζ / 4) + 4 * cap' / (ζ / 1536)) /
        κ q hq k := by
  intro ζ cap'
  let w := nominatedCollisionMeshIndex k
  let E := nominatedCollisionSlice (sites := sites) exterior inside core i j (fun ω A x y ↦
    ∃ S : NominatedArcSegment ω A x y, 2 ^ k ≤ S.diameter ∧ S.diameter < 2 ^ (k + 1)) Set.univ
  let tile (u : ι) := (Q u).nominationTile (cap u)
  have hζ : 0 < ζ := meshReturnFraction_pos q η B hq hη hB _
  have hK₀ : 0 < κ q hq k := by linarith
  obtain ⟨m,hm,hTail⟩ := nominatedU_catalog_return_tails k 30 w q hq B hB hBack η hη
    hK hηK hζK (fun t ↦ by have h := t.isLt; dsimp [w, nominatedCollisionMeshIndex]; omega)
    (fun t ↦ by
      rw [nominated_collision_unit_eq k hk]
      have hh := (nominated_collision_mesh_parameters k hk t).2
      rw [(nominated_collision_mesh_parameters k hk t).1] at hh
      exact hh)
    hMeans
  let f (n : Fin 4) := nominatedCatalogFailure (sites := sites) k w exterior a n.val m
  let ν := (iidLaw q hq).map sites.restrict
  let N : ℝ := Fintype.card (NominatedUKey k w)
  let e : ℝ := Real.exp (-(ζ * κ q hq k) / 1536)
  have hN : N ≤ cap' := Nat.cast_le.mpr (nominatedCollisionCatalog_card_le k hk)
  have hf (n : Fin 4) : ν.real (f n) ≤ N * e := by
    rw [nominatedCatalogFailure_measureReal_eq k w exterior q hq a n.val m hSites]
    exact hTail
  have hbad : ν.real (⋃ n, f n) ≤ (4 * cap') * Real.exp (-(ζ / 1536 * κ q hq k)) := by
    have he : e = Real.exp (-(ζ / 1536 * κ q hq k)) := by
      dsimp [e]
      congr 1
      ring
    rw [← he]
    calc
      _ ≤ ∑ n, ν.real (f n) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin 4, N * e := Finset.sum_le_sum fun n _ ↦ hf n
      _ = 4 * (N * e) := by simp [nsmul_eq_mul]
      _ ≤ _ := by rw [mul_assoc]; gcongr
  let C : ℝ≥0∞ := 768 * finiteEnergy q * (Fintype.card (NominatedCollisionLine k) : ℝ≥0∞)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) (finiteEnergy_ne_top _ hq)) (ENNReal.natCast_ne_top _)
  have hC' : C.toReal ≤ 768 * (finiteEnergy q).toReal * (8 * cap') := by
    simp only [C, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = 768 * (finiteEnergy q).toReal * (8 * N) := by dsimp [N, w]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN (by norm_num)) (by positivity)
  exact (nominated_probability_le_of_catalog_failure exterior tile q hq mass hcap E (⋃ n, f n)
    m (κ q hq k) (ζ/4) (ζ/1536) (4 * cap') hK₀ (by positivity) (by positivity)
    (by dsimp [cap']; positivity) hm C hC hbad
    (nominated_collision_good_catalog_weight exterior Q cap q hq mass hcap i j a c inside core
      b k m hGap hk hQ hR hTileQ hTileR hSites)).trans (by gcongr)

end Lorentz.ArmCollisionSums
