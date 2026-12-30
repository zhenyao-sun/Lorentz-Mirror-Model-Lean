module

public import Lorentz.Transport.ContactTemplate
public import Lorentz.UReturnCatalogAssembly

@[expose] public section

namespace Lorentz.Transport

open Geometry MeasureTheory

/-- A finite ambient cut for a lower supporting return. The test still
uses the full trace of each terminal start and its actual midpoint tube. -/
def transportSupportCut (r : ℕ) (near : Vertex) (s : ℕ) : Finset Vertex :=
  (square 0 (r + 7 * s)).filter fun z => lowerSupportRow near.2 s < z.2

theorem lowerUCut_subset_transportSupportCut (r m : ℕ) (hm : 0 < m) (near : Vertex)
    (hn : near ∈ square 0 r) :
    let s := 16 * m
    lowerUCut (supportingTangentIndex near.1 s * (s : ℤ)) (lowerSupportRow near.2 s) m ⊆
      transportSupportCut r near s := by
  intro s z hz
  let X := supportingTangentIndex near.1 s * (s : ℤ)
  let Y := lowerSupportRow near.2 s
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨hx₁,hx₂⟩ := supportingTangentIndex_margin near.1 s hs
  obtain ⟨hy₁,hy₂⟩ := lowerSupportRow_margin near.2 s hs
  change 0 ≤ near.1 - X at hx₁
  change near.1 - X < (s : ℤ) at hx₂
  change (s : ℤ) < near.2 - Y at hy₁
  change near.2 - Y ≤ 2 * (s : ℤ) at hy₂
  have hm' : 0 ≤ (m : ℤ) := by positivity
  have hS : (s : ℤ) = 16 * (m : ℤ) := by simp [s]
  rw [hS] at hx₂ hy₁ hy₂
  have hb : X - 90 * (m : ℤ) ≤ z.1 ∧ z.1 ≤ X + 90 * (m : ℤ) ∧
      Y + 1 ≤ z.2 ∧ z.2 ≤ Y + 91 * (m : ℤ) := by
    change z ∈ lowerUCut X Y m at hz
    simp only [lowerUCut, lowerULeft, lowerUCenter, lowerURight, Finset.mem_union,
      mem_latticeBox] at hz
    omega
  obtain ⟨hn₁,hn₂,hn₃,hn₄⟩ := (mem_square _ _ _).mp hn
  simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at hn₁ hn₂ hn₃ hn₄
  apply Finset.mem_filter.mpr
  constructor
  · apply (mem_square _ _ _).mpr
    simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hS]
    omega
  · change Y < z.2
    omega

/-- The finite catalog records a route unit, its rounded supporting row
index and its rounded tangential index. Positions with the same key have
the same terminal test. -/
abbrev TransportCatalogKey := Fin 256 × (ℤ × ℤ)

def transportCatalogKey (v : ℕ) (j : Fin 256) (near : Vertex) : TransportCatalogKey :=
  let s := transportRouteUnit v j
  (j, externalLineIndex (-near.2) s, supportingTangentIndex near.1 s)

def transportCatalog (r v : ℕ) : Finset TransportCatalogKey :=
  (Finset.univ ×ˢ square 0 r).image fun p ↦ transportCatalogKey v p.1 p.2

theorem transportCatalog_card_le (r v B : ℕ) (hv : 530 ≤ v)
    (hroom : r ≤ transportRouteUnit v 0 * B) :
    (transportCatalog r v).card ≤ 256 * (2*B+1)^2 := by
  let box : Finset TransportCatalogKey :=
    Finset.univ ×ˢ (Finset.Icc (-(B : ℤ)+2) ((B : ℤ)+2) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ))
  have hsub : transportCatalog r v ⊆ box := by
    intro k hk
    obtain ⟨⟨j,near⟩, hp,hkey⟩ := Finset.mem_image.mp hk
    have hn : near ∈ square 0 r := (Finset.mem_product.mp hp).2
    subst k
    let s := transportRouteUnit v j
    have hs : 0 < s := by unfold s transportRouteUnit; positivity
    have hunit : transportRouteUnit v 0 ≤ s := by
      unfold s
      rw [transportRouteUnit_eq v 0 hv, transportRouteUnit_eq v j hv]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hbound : (r : ℤ) ≤ (s : ℤ) * B := by
      exact_mod_cast hroom.trans (Nat.mul_le_mul_right B hunit)
    obtain ⟨hx₁,hx₂,hy₁,hy₂⟩ := (mem_square _ _ _).mp hn
    simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at hx₁ hx₂ hy₁ hy₂
    have hx : |near.1| ≤ (s : ℤ) * B := (abs_le.mpr ⟨hx₁,hx₂⟩).trans hbound
    have hy : |-near.2| ≤ (s : ℤ) * B := (abs_le.mpr ⟨by omega,by omega⟩).trans hbound
    obtain ⟨hl,hu⟩ := supportingGrid_index_bounds (-near.2) s B hs hy
    obtain ⟨h₁,h₂⟩ := supportingGrid_index_bounds near.1 s B hs hx
    have hrow : externalLineIndex (-near.2) s ∈ Finset.Icc (-(B : ℤ)+2) ((B : ℤ)+2) := by
      apply Finset.mem_Icc.mpr
      unfold externalLineIndex
      exact ⟨by unfold supportingTangentIndex at hl; omega, by unfold supportingTangentIndex at hu; omega⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
      ⟨hrow, Finset.mem_Icc.mpr ⟨h₁,h₂⟩⟩⟩
  refine (Finset.card_le_card hsub).trans_eq ?_
  simp only [box, Finset.card_product, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  have he : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2*B+1 := by omega
  have he' : ((B : ℤ) + 2 + 1 - (-(B : ℤ) + 2)).toNat = 2*B+1 := by omega
  rw [he, he', pow_two]

theorem transportCatalog_returnCount_eq (r v : ℕ) (j : Fin 256) (x y : Vertex)
    (h : transportCatalogKey v j x = transportCatalogKey v j y) (ω : Config) :
    (lowerReturnStarts (transportSupportCut r x (transportRouteUnit v j)) x
      (transportRouteUnit v j) ω).card =
      (lowerReturnStarts (transportSupportCut r y (transportRouteUnit v j)) y
        (transportRouteUnit v j) ω).card := by
  have hrow : externalLineIndex (-x.2) (transportRouteUnit v j) =
      externalLineIndex (-y.2) (transportRouteUnit v j) :=
    congrArg (fun k : TransportCatalogKey ↦ k.2.1) h
  have htan : supportingTangentIndex x.1 (transportRouteUnit v j) =
      supportingTangentIndex y.1 (transportRouteUnit v j) :=
    congrArg (fun k : TransportCatalogKey ↦ k.2.2) h
  have hcut : transportSupportCut r x (transportRouteUnit v j) =
      transportSupportCut r y (transportRouteUnit v j) := by
    unfold transportSupportCut
    apply Finset.filter_congr
    intro z _
    simp only [lowerSupportRow, hrow]
  rw [hcut, lowerReturnStarts_eq_of_grid_indices _ _ x y hrow htan]

/-- The common rounded-catalog lower tail at the actual 256 transport
units, uniformly for every extremum in the specified local box. -/
theorem exists_transportCatalog_return_tails (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧
      ∀ r v : ℕ, K ≤ κ q hq v →
        ∃ m : ℕ, (ζ/4)*κ q hq v ≤ m ∧
          (iidLaw q hq).real {ω | ∃ j : Fin 256, ∃ near ∈ square 0 r,
            (lowerReturnStarts (transportSupportCut r near (transportRouteUnit v j))
              near (transportRouteUnit v j) ω).card < m} ≤
            ((transportCatalog r v).card : ℝ) * Real.exp (-(ζ * κ q hq v)/1536) := by
  classical
  obtain ⟨ζ, K, hζ, hK, htail⟩ := exists_mesh_catalog_return_tails q hq 530
  refine ⟨ζ, K, hζ, hK, ?_⟩
  intro r v hv
  let catalog := transportCatalog r v
  have hrep (key : catalog) : ∃ near ∈ square 0 r, transportCatalogKey v key.val.1 near = key.val := by
    obtain ⟨⟨j,near⟩, hp, he⟩ := Finset.mem_image.mp key.property
    have hunit : j = key.val.1 := congrArg Prod.fst he
    exact ⟨near, (Finset.mem_product.mp hp).2, hunit ▸ he⟩
  let near (key : catalog) := Classical.choose (hrep key)
  let w (key : catalog) := transportRouteCatalogIndex v key.val.1
  let cut (key : catalog) := transportSupportCut r (near key) (transportRouteUnit v key.val.1)
  obtain ⟨m, hm, hprob⟩ := htail (Finset.univ : Finset catalog) v w near cut hv
    (fun key _ ↦ transportRouteCatalog_gap v key.val.1)
    (fun key _ ↦ lowerUCut_subset_transportSupportCut r _ (by dsimp [w]; positivity)
      (near key) (Classical.choose_spec (hrep key)).1)
    (fun key _ p hp ↦ (Finset.mem_filter.mp hp).2)
  refine ⟨m,hm,?_⟩
  rw [Finset.card_univ, Fintype.card_coe] at hprob
  refine (measureReal_mono (fun ω hω ↦ ?_)).trans hprob
  obtain ⟨j,x,hx,hc⟩ := hω
  have hmem : transportCatalogKey v j x ∈ catalog :=
    Finset.mem_image.mpr ⟨(j,x), Finset.mem_product.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  let key : catalog := ⟨transportCatalogKey v j x,hmem⟩
  have he : transportCatalogKey v j (near key) = transportCatalogKey v j x :=
    (Classical.choose_spec (hrep key)).2
  have hcounts := transportCatalog_returnCount_eq r v j (near key) x he ω
  exact ⟨key,Finset.mem_univ _, hcounts.trans_lt hc⟩

end Lorentz.Transport
