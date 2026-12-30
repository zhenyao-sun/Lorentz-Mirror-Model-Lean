module

public import Lorentz.SupportContacts
public import Lorentz.CollisionGeometry

@[expose] public section

namespace Lorentz.Geometry

/-- Fixed grid index of an external support line on the positive side of an
integer extremum. The actual cut is shifted by half a lattice unit. -/
def externalLineIndex (z : ℤ) (s : ℕ) : ℤ := z / (s : ℤ) + 2

noncomputable def externalLineLevel (z : ℤ) (s : ℕ) : ℝ :=
  ((externalLineIndex z s * (s : ℤ) : ℤ) : ℝ) - 1/2

def supportingTangentIndex (z : ℤ) (s : ℕ) : ℤ := z / (s : ℤ)

theorem externalLineLevel_margin (z : ℤ) (s : ℕ) (hs : 0 < s) :
    (s : ℝ) < externalLineLevel z s - z ∧ externalLineLevel z s - z < 2 * (s : ℝ) := by
  have hs' : 0 < (s : ℤ) := by exact_mod_cast hs
  have hrem := Int.emod_nonneg z hs'.ne'
  have hrem' := Int.emod_lt_of_pos z hs'
  have he := Int.mul_ediv_add_emod z (s : ℤ)
  have hA : (s : ℤ) + 1 ≤ externalLineIndex z s * (s : ℤ) - z := by
    unfold externalLineIndex
    rw [add_mul, Int.mul_comm (z / (s : ℤ))]
    omega
  have hB : externalLineIndex z s * (s : ℤ) - z ≤ 2 * (s : ℤ) := by
    unfold externalLineIndex
    rw [add_mul, Int.mul_comm (z / (s : ℤ))]
    omega
  have hA' : (s : ℝ) + 1 ≤ (↑(externalLineIndex z s * (s : ℤ)) : ℝ) - z := by exact_mod_cast hA
  have hB' : (↑(externalLineIndex z s * (s : ℤ)) : ℝ) - z ≤ 2 * (s : ℝ) := by exact_mod_cast hB
  unfold externalLineLevel
  exact ⟨by linarith, by linarith⟩

theorem supportingTangentIndex_margin (z : ℤ) (s : ℕ) (hs : 0 < s) :
    0 ≤ z - supportingTangentIndex z s * (s : ℤ) ∧
      z - supportingTangentIndex z s * (s : ℤ) < (s : ℤ) := by
  have hs' : 0 < (s : ℤ) := by exact_mod_cast hs
  have he := Int.mul_ediv_add_emod z (s : ℤ)
  have hm₀ := Int.emod_nonneg z hs'.ne'
  have hm₁ := Int.emod_lt_of_pos z hs'
  unfold supportingTangentIndex
  rw [Int.mul_comm]
  omega

/-- The normal direction and line index are enough to name the possible
support lines in a fixed box. Tangential position indexes the route template. -/
def supportingLines (B : ℕ) : Finset (Direction × ℤ) :=
  Finset.univ ×ˢ Finset.Icc (-(B : ℤ) + 2) ((B : ℤ)+2)

def supportingTemplates (B : ℕ) : Finset ((Direction × ℤ) × ℤ) :=
  supportingLines B ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)

theorem supportingGrid_index_bounds (z : ℤ) (s B : ℕ) (hs : 0 < s)
    (hz : |z| ≤ (s : ℤ) * B) :
    -(B : ℤ) ≤ supportingTangentIndex z s ∧ supportingTangentIndex z s ≤ B := by
  have hs' : 0 < (s : ℤ) := by exact_mod_cast hs
  obtain ⟨h₁, h₂⟩ := abs_le.mp hz
  unfold supportingTangentIndex
  exact ⟨Int.le_ediv_of_mul_le hs' (by nlinarith only [h₁]),
    Int.ediv_le_of_le_mul hs' (by nlinarith only [h₂])⟩

theorem supportingTemplate_mem (normal : Direction) (z t : ℤ) (s B : ℕ) (hs : 0 < s)
    (hz : |z| ≤ (s : ℤ) * B) (ht : |t| ≤ (s : ℤ) * B) :
    ((normal, externalLineIndex z s), supportingTangentIndex t s) ∈ supportingTemplates B := by
  obtain ⟨hz₁, hz₂⟩ := supportingGrid_index_bounds z s B hs hz
  obtain ⟨ht₁, ht₂⟩ := supportingGrid_index_bounds t s B hs ht
  unfold supportingTangentIndex at hz₁ hz₂
  have hindex : externalLineIndex z s ∈ Finset.Icc (-(B : ℤ)+2) ((B : ℤ)+2) := by
    unfold externalLineIndex
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hindex⟩,
    Finset.mem_Icc.mpr ⟨ht₁, ht₂⟩⟩

theorem supportingLines_card (B : ℕ) : (supportingLines B).card = 4 * (2 * B + 1) := by
  have h : Fintype.card Direction = 4 := by decide
  simp only [supportingLines, Finset.card_product, Finset.card_univ, h, Int.card_Icc]
  congr 1
  omega

theorem supportingTemplates_card (B : ℕ) : (supportingTemplates B).card = 4 * (2 * B + 1)^2 := by
  simp only [supportingTemplates, Finset.card_product, supportingLines_card, Int.card_Icc]
  have he : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  rw [he]
  ring

/-- A support tube outside a distant extremum avoids the protected tag box
when its route scale is small relative to the separation. -/
theorem supportTube_misses_protected_box {s r : ℝ} {origin z p : Point}
    (hs : 0 < s) (hT : supportTube s (p-origin))
    (hz : r ≤ pointRadius 0 z) (hclose : pointRadius z origin ≤ 2*s)
    (hsmall : 12*s < r/2) :
    r/2 < pointRadius 0 p := by
  have h₁ := pointRadius_triangle 0 z p
  have h₂ := pointRadius_triangle p z origin
  have hrad := (supportTube_radial s hs hT).2
  have hsym (a b : Point) : pointRadius a b = pointRadius b a := by
    unfold pointRadius
    rw [abs_sub_comm b.1 a.1, abs_sub_comm b.2 a.2]
  have he : pointRadius 0 (p-origin) = pointRadius origin p := by simp [pointRadius]
  rw [he] at hrad
  rw [hsym p z, hsym p origin, hsym origin z] at h₂
  rw [hsym p z] at h₁
  linarith

end Lorentz.Geometry
