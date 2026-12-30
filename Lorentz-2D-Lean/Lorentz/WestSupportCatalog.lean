module

public import Lorentz.WestRankReturns

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.BackwardMoments MeasureTheory

def westTemplateKey (s : ℕ) (near : Vertex) : ℤ × ℤ :=
  (externalLineIndex (-near.2) s, supportingTangentIndex near.1 s)

def westTemplateKeys (u v : ℕ) : Finset (ℤ × ℤ) :=
  (outerCut v).image (westTemplateKey (backwardSupportMesh u))

/-- Rounded return tests depend only on the two grid indices. -/
theorem lowerReturnTest_eq_of_westTemplateKey {s : ℕ} {p q : Vertex}
    (h : westTemplateKey s p = westTemplateKey s q) : lowerReturnTest p s = lowerReturnTest q s := by
  have hL : lowerSupportRow p.2 s = lowerSupportRow q.2 s := by
    have h' := congrArg Prod.fst h
    unfold lowerSupportRow
    rw [show externalLineIndex (-p.2) s = externalLineIndex (-q.2) s from h']
  have hT : tangentCenter p.1 s = tangentCenter q.1 s := by
    have h' := congrArg Prod.snd h
    unfold tangentCenter
    rw [show supportingTangentIndex p.1 s = supportingTangentIndex q.1 s from h']
  have hO : lowerSupportOrigin p s = lowerSupportOrigin q s := Prod.ext hT (congrArg (fun z : ℤ ↦ (z : ℝ)) hL)
  funext tr
  simp only [lowerReturnTest, hL, hT, hO]

theorem lowerReturnStarts_eq_of_westTemplateKey {s v : ℕ} {p q : Vertex} (ω : Config)
    (h : westTemplateKey s p = westTemplateKey s q) :
    (lowerReturnStarts (rankSupportCut v (lowerSupportRow p.2 s)) p s ω).card =
    (lowerReturnStarts (rankSupportCut v (lowerSupportRow q.2 s)) q s ω).card := by
  classical
  have hL : lowerSupportRow p.2 s = lowerSupportRow q.2 s := by
    have h' := congrArg Prod.fst h
    unfold lowerSupportRow
    rw [show externalLineIndex (-p.2) s = externalLineIndex (-q.2) s from h']
  rw [hL]
  unfold lowerReturnStarts
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro a _
  exact Iff.of_eq (congrFun (lowerReturnTest_eq_of_westTemplateKey h) (a.trace ω))

theorem westTemplateKeys_card_le (u v : ℕ) (hu : 11 ≤ u) (hv : u ≤ v) :
    (westTemplateKeys u v).card ≤ 268500996 * (2^(v-u) : ℕ)^2 := by
  classical
  apply Nat.le_trans (m := (supportingTemplates (backwardSupportRadius u v)).card) _
    (backwardSupport_catalog_card u v).2
  apply Finset.card_le_card_of_injOn (fun key : ℤ × ℤ ↦ ((Direction.west,key.1),key.2))
  · intro key hk
    obtain ⟨near,hn,rfl⟩ := Finset.mem_image.mp hk
    have hnear : (-near.2,near.1) ∈ outerCut v := (rotateVertex_mem_centered_square near (2*2^v)).mpr hn
    exact Finset.mem_coe.mpr (backwardSupport_template_mem_of_outer u v hu hv
      (-near.2,near.1) hnear Direction.west)
  · intro a _ b _ he
    have h : ((Direction.west,a.1),a.2) = ((Direction.west,b.1),b.2) := he
    exact Prod.ext (congrArg (fun t : (Direction × ℤ) × ℤ ↦ t.1.2) h) (congrArg (fun t : (Direction × ℤ) × ℤ ↦ t.2) h)

/-- Simultaneous availability of west returns at all possible rounded
extrema of a rank loss. -/
def westReturnsGood (u v m : ℕ) (ω : Config) : Prop :=
  ∀ near ∈ outerCut v,
    let s := backwardSupportMesh u
    m ≤ (lowerReturnStarts (rankSupportCut v (lowerSupportRow near.2 s)) near s ω).card

/-- The actual catalog failure has a quadratic spatial prefactor, by
counting rounded templates rather than lattice extrema. -/
theorem measureReal_westReturns_bad (u v m : ℕ) (hu : 11 ≤ u) (hv : u ≤ v)
    (μ : Measure Config) [IsFiniteMeasure μ] (δ : ℝ) (hδ : 0 ≤ δ)
    (hbad : ∀ near ∈ outerCut v,
      let s := backwardSupportMesh u
      μ.real {ω | (lowerReturnStarts (rankSupportCut v (lowerSupportRow near.2 s)) near s ω).card < m} ≤ δ) :
    μ.real {ω | ¬westReturnsGood u v m ω} ≤ 268500996 * ((2 : ℝ)^(v-u))^2 * δ := by
  classical
  let s := backwardSupportMesh u
  let K := westTemplateKeys u v
  have hRep (k : K) : ∃ p ∈ outerCut v, westTemplateKey s p = k.val := Finset.mem_image.mp k.property
  choose rep hrep hkey using hRep
  let bad (k : K) := {ω | (lowerReturnStarts (rankSupportCut v (lowerSupportRow (rep k).2 s)) (rep k) s ω).card < m}
  have hcover : {ω | ¬westReturnsGood u v m ω} ⊆ ⋃ k ∈ (Finset.univ : Finset K), bad k := by
    intro ω hω
    obtain ⟨p,hp,hb⟩ : ∃ p ∈ outerCut v,
        (lowerReturnStarts (rankSupportCut v (lowerSupportRow p.2 s)) p s ω).card < m := by
      simpa [westReturnsGood, s, not_le] using hω
    let k : K := ⟨westTemplateKey s p, Finset.mem_image_of_mem _ hp⟩
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_univ _,?_⟩⟩
    change (lowerReturnStarts (rankSupportCut v (lowerSupportRow (rep k).2 s)) (rep k) s ω).card < m
    rw [lowerReturnStarts_eq_of_westTemplateKey ω (hkey k)]
    exact hb
  calc
    _ ≤ μ.real (⋃ k ∈ (Finset.univ : Finset K), bad k) := measureReal_mono hcover (measure_ne_top μ _)
    _ ≤ ∑ k : K, μ.real (bad k) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k : K, δ := Finset.sum_le_sum fun k _ ↦ hbad (rep k) (hrep k)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast westTemplateKeys_card_le u v hu hv) hδ

end Lorentz.Geometry
