module

public import Lorentz.NominatedSupportCuts
public import Lorentz.UReturnCatalogLaw

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Geometry MeasureTheory
open scoped Classical

def nominatedUUnit (w : ℕ) : ℕ := 16 * (4 * 2 ^ w)

/-- The fixed catalog stores a mesh index and the two rounded grid
indices. It does not read the observed nominee or the field. -/
abbrev NominatedUKey {ι : Type*} (k : ℕ) (w : ι → ℕ) :=
  Σ i : ι, nominatedTemplateKeys k (nominatedUUnit (w i))

noncomputable def nominatedUNear {ι : Type*} {k : ℕ} {w : ι → ℕ}
    (l : NominatedUKey k w) : Vertex :=
  nominatedTemplateRepresentative k (nominatedUUnit (w l.1)) l.2

def nominatedUCut {ι : Type*} {k : ℕ} {w : ι → ℕ}
    (l : NominatedUKey k w) : Finset Vertex :=
  nominatedSupportCut k (nominatedUUnit (w l.1)) l.2.val.1

theorem nominatedUCut_spec {ι : Type*} {k : ℕ} {w : ι → ℕ} (l : NominatedUKey k w) :
    nominatedUCut l =
      nominatedSupportCut k (nominatedUUnit (w l.1))
        (externalLineIndex (-(nominatedUNear l).2) (nominatedUUnit (w l.1))) := by
  have h := congrArg Prod.fst (nominatedTemplateRepresentative_spec k
    (nominatedUUnit (w l.1)) l.2).2
  unfold nominatedUCut
  rw [← h]
  rfl

theorem nominatedUKey_returns_at_extreme {ι : Type*} {k : ℕ} (w : ι → ℕ)
    (i : ι) (near : Vertex) (hn : near ∈ square 0 (2 ^ (k + 2))) (ω : Config) :
    let s := nominatedUUnit (w i)
    let cut := nominatedSupportCut k s (externalLineIndex (-near.2) s)
    ∃ l : NominatedUKey k w, l.1 = i ∧ nominatedUCut l = cut ∧
      (lowerReturnStarts (nominatedUCut l) (nominatedUNear l)
        (nominatedUUnit (w l.1)) ω).card = (lowerReturnStarts cut near s ω).card := by
  intro s cut
  let j : nominatedTemplateKeys k s :=
    ⟨nominatedTemplateKey s near, Finset.mem_image.mpr ⟨near, hn, rfl⟩⟩
  let l : NominatedUKey k w := ⟨i,j⟩
  have h := (nominatedTemplateRepresentative_spec k s j).2
  refine ⟨l, rfl, rfl, ?_⟩
  exact congrArg Finset.card (lowerReturnStarts_eq_of_grid_indices cut s (nominatedUNear l) near
    (congrArg Prod.fst h) (congrArg Prod.snd h) ω)

/-- Propagate the checked crossbar result to the fixed nominated catalog.
The only mean hypotheses are for the canonical crossbar at the actual
requested mesh exponents. -/
theorem nominatedU_catalog_return_tails {ι : Type*} [Fintype ι] (k gap : ℕ) (w : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (B : ℝ) (hB : 0 ≤ B)
    (hBack : BackwardPackingBound q hq B) (c : ℝ) (hc : 0 < c)
    (hK : 3072 ≤ κ q hq k) (hcK : 65536 ≤ c * κ q hq k)
    (hζK : 4 ≤ meshReturnFraction q c B gap * κ q hq k)
    (hGap : ∀ i, w i ≤ k ∧ k - w i ≤ gap)
    (hRoom : ∀ i, 16 * nominatedUUnit (w i) ≤ 2 ^ (k + 2))
    (hMean : ∀ i, let m : ℕ := 4 * 2 ^ (w i)
      c * κ q hq k ≤ ∫ ω, (LocalCounts.orientedWindowCount (lowerUCenter 0 0 m)
        (lowerUCenterTest 0 0 m) ω : ℝ) ∂iidLaw q hq) :
    ∃ m₀ : ℕ, meshReturnFraction q c B gap / 4 * κ q hq k ≤ m₀ ∧
      (iidLaw q hq).real {ω | ∃ l : NominatedUKey k w,
        (lowerReturnStarts (nominatedUCut l) (nominatedUNear l) (nominatedUUnit (w l.1)) ω).card < m₀} ≤
      (Fintype.card (NominatedUKey k w) : ℝ) *
        Real.exp (-(meshReturnFraction q c B gap * κ q hq k) / 1536) := by
  have hCut (l : NominatedUKey k w) :
      let m : ℕ := 4 * 2 ^ (w l.1)
      lowerUCut (supportingTangentIndex (nominatedUNear l).1 (16*m) * (16*m : ℕ))
        (lowerSupportRow (nominatedUNear l).2 (16*m)) m ⊆ nominatedUCut l := by
    intro m
    rw [nominatedUCut_spec]
    apply lowerUCut_subset_nominatedSupportCut
    · dsimp [m]; positivity
    · exact (nominatedTemplateRepresentative_spec k _ l.2).1
    · exact hRoom l.1
  have hLine (l : NominatedUKey k w) (z : Vertex) (hz : z ∈ nominatedUCut l) :
      lowerSupportRow (nominatedUNear l).2 (16*(4*2^(w l.1))) < z.2 := by
    rw [nominatedUCut_spec] at hz
    exact (Finset.mem_filter.mp hz).2
  obtain ⟨m₀,hm₀,hTail⟩ := lowerU_catalog_return_tails (Finset.univ : Finset (NominatedUKey k w))
    q hq B hB hBack k gap (fun l ↦ w l.1) nominatedUNear nominatedUCut c hc hK hcK hζK
    (fun l _ ↦ hGap l.1) (fun l _ ↦ hCut l) (fun l _ ↦ hLine l) (fun l _ ↦ hMean l.1)
  exact ⟨m₀, hm₀, by simpa [nominatedUUnit] using hTail⟩

end Lorentz.ArmCollisionSums
