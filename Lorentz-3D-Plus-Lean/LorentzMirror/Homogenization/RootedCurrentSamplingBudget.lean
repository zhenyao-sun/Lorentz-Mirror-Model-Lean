import LorentzMirror.Homogenization.CellRootNormalization

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d B m : ℕ}

/-- Sampling one fixed-offset site per ambient root costs at most one
base-cell volume in the normalized nonnegative error. The zero
extension accounts for observations outside the original finite box. -/
theorem ambientCell_fixedOffset_cost_le (hB : 0 < B) (hm : 0 < m)
    (offset : Site d) (cost : Site d → ℝ) (nonneg : ∀ x, 0 ≤ cost x) :
    let sites := cube d (B*m)
    ((∑ c : AmbientCell d m, if ambientCellCorner B c + offset ∈ sites then
      cost (ambientCellCorner B c + offset) else 0) / Fintype.card (AmbientCell d m)) ≤
      (B : ℝ)^d * ((∑ x ∈ sites, cost x) / sites.card) := by
  intro sites
  let f (c : AmbientCell d m) := ambientCellCorner B c + offset
  let inside := Finset.univ.filter fun c : AmbientCell d m => f c ∈ sites
  have hsub : inside.image f ⊆ sites := by
    rintro x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hc).2
  have hsum : (∑ c : AmbientCell d m, if f c ∈ sites then cost (f c) else 0) ≤
      ∑ x ∈ sites, cost x := by
    rw [← Finset.sum_filter]
    change (∑ c ∈ inside, cost (f c)) ≤ _
    have himage : (∑ x ∈ inside.image f, cost x) = ∑ c ∈ inside, cost (f c) :=
      Finset.sum_image (fun _ _ _ _ h => ambientCellOffset_injective hB offset h)
    rw [← himage]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => nonneg x
  have hs : (0 : ℝ) < sites.card := by
    dsimp [sites]
    rw [card_cube,Nat.cast_pow]
    positivity
  calc
    _ ≤ (∑ x ∈ sites, cost x) / Fintype.card (AmbientCell d m) :=
      div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = _ := by
      rw [← ambientCell_volume_ratio B m hm]
      change _ = ((sites.card : ℝ) / Fintype.card (AmbientCell d m)) * _
      field_simp

end LorentzMirror.Homogenization
