import LorentzMirror.Moments.RetainedProjection
import LorentzMirror.Escape.Retention.ClippedTripleGeometry
import LorentzMirror.Moments.ProjectionPhysicalGrid

namespace LorentzMirror.Homogenization

open Moments Retention
open Moments.CutVolume

variable {d : ℕ}

/-- A lattice block of exactly (b^k) cells fits into at most
(b^{k-h}+1) ancestor intervals per coordinate at level (h).
The estimate includes arbitrary translations across hierarchy seams. -/
theorem block_ancestor_card_le (c : Site d) {b h k : ℕ}
    (hb : 0 < b) (hk : h ≤ k) :
    ((cellSites c (b^k)).image ((tileParent b)^[h])).card ≤ (b^(k-h)+1)^d := by
  have hs : ((cellSites c (b^k)).image ((tileParent b)^[h])) ⊆
      cellSites (((tileParent b)^[h]) c) (b^(k-h)+1) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    apply mem_cellSites_iff_coordinates.mpr
    intro i
    have hi := mem_cellSites_iff_coordinates.mp hx i
    have hn : (0 : ℤ) < (b : ℤ)^h := by positivity
    rw [iterate_tileParent_apply,iterate_tileParent_apply]
    push_cast
    constructor
    · exact Int.ediv_le_ediv hn hi.1
    · have hu : x i ≤ c i + (b : ℤ)^h*(b : ℤ)^(k-h) := by
        push_cast at hi
        rw [← pow_add,show h+(k-h) = k by omega]
        exact hi.2.le
      have he := Int.ediv_le_ediv hn hu
      rw [Int.add_mul_ediv_left _ _ hn.ne'] at he
      omega
  refine (Finset.card_le_card hs).trans ?_
  unfold cellSites
  exact Finset.card_image_le.trans (by simp)

/-- Every elementary cell meeting a translated block aligned with
elementary cell boundaries belongs to its corresponding cell block. -/
theorem block_cell_cover (anchor c i x : Site d) {B R : ℕ}
    (hB : 0 < B) (hx : x ∈ cellSites (scaledCellCorner anchor B c) (B*R))
    (hi : x ∈ cellSites (scaledCellCorner anchor B i) B) :
    i ∈ cellSites c R := by
  apply mem_cellSites_iff_coordinates.mpr
  intro a
  have h₁ := mem_cellSites_iff_coordinates.mp hx a
  have h₂ := mem_cellSites_iff_coordinates.mp hi a
  have hBp : (0 : ℤ) < B := by exact_mod_cast hB
  simp only [scaledCellCorner, Nat.cast_mul] at h₁ h₂
  constructor
  · by_contra! hn
    have he := mul_le_mul_of_nonneg_left (show i a + 1 ≤ c a by omega) hBp.le
    nlinarith only [h₁.1,h₂.2,he]
  · by_contra! hn
    have he := mul_le_mul_of_nonneg_left hn hBp.le
    nlinarith only [h₁.2,h₂.1,he]

end LorentzMirror.Homogenization
