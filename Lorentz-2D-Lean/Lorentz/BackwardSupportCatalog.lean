module

public import Lorentz.GridSupportGeometry
public import Lorentz.BackwardMoments.Representatives

@[expose] public section

namespace Lorentz.Geometry

/-- Integer mesh and rounding radius for the regular-scale backward supports. -/
def backwardSupportMesh (u : ℕ) : ℕ := 2 ^ (u - 11)
def backwardSupportRadius (u v : ℕ) : ℕ := 4096 * 2 ^ (v - u)

theorem backwardSupportMesh_eq_sixteen_mul (u : ℕ) (hu : 15 ≤ u) :
    backwardSupportMesh u = 16 * 2 ^ (u - 15) := by
  have h : u - 11 = 4 + (u - 15) := by omega
  rw [backwardSupportMesh, h, pow_add]
  norm_num

theorem backwardSupportMesh_mul_radius (u v : ℕ) (hu : 11 ≤ u) (hv : u ≤ v) :
    backwardSupportMesh u * backwardSupportRadius u v = 2 * 2 ^ v := by
  unfold backwardSupportMesh backwardSupportRadius
  have h : (u - 11) + (12 + (v - u)) = v + 1 := by omega
  rw [show (4096 : ℕ) = 2^12 by norm_num, ← pow_add, ← pow_add, h, pow_add]
  ring

theorem backwardSupport_template_mem_of_outer (u v : ℕ) (hu : 11 ≤ u) (hv : u ≤ v)
    (near : Vertex) (hn : near ∈ BackwardMoments.outerCut v) (normal : Direction) :
    ((normal, externalLineIndex near.1 (backwardSupportMesh u)),
      supportingTangentIndex near.2 (backwardSupportMesh u)) ∈ supportingTemplates (backwardSupportRadius u v) := by
  have hm : 0 < backwardSupportMesh u := by unfold backwardSupportMesh; positivity
  apply supportingTemplate_mem normal near.1 near.2 _ _ hm
  · have h := (mem_square 0 near (2 * 2 ^ v)).mp hn
    rw [← Int.natCast_mul, backwardSupportMesh_mul_radius u v hu hv]
    exact abs_le.mpr ⟨by simpa using h.1, by simpa using h.2.1⟩
  · have h := (mem_square 0 near (2 * 2 ^ v)).mp hn
    rw [← Int.natCast_mul, backwardSupportMesh_mul_radius u v hu hv]
    exact abs_le.mpr ⟨by simpa using h.2.2.1, by simpa using h.2.2.2⟩

/-- The rank inverse stores one grid line, while the bad event ranges over
both grid indices. Their budgets are linear and quadratic in the dyadic ratio. -/
theorem backwardSupport_catalog_card (u v : ℕ) :
    (supportingLines (backwardSupportRadius u v)).card ≤ 32772 * 2 ^ (v - u) ∧
    (supportingTemplates (backwardSupportRadius u v)).card ≤ 268500996 * (2 ^ (v - u))^2 := by
  rw [supportingLines_card, supportingTemplates_card]
  let B : ℕ := 2 ^ (v-u)
  have hB : 1 ≤ B := Nat.succ_le_of_lt (by dsimp [B]; positivity)
  change 4*(2*(4096*B)+1) ≤ 32772*B ∧ 4*(2*(4096*B)+1)^2 ≤ 268500996*B^2
  have hc : 2*(4096*B)+1 ≤ 8193*B := by omega
  refine ⟨by omega, ?_⟩
  calc
    _ ≤ 4*(8193*B)^2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hc 2)
    _ = _ := by ring

end Lorentz.Geometry
