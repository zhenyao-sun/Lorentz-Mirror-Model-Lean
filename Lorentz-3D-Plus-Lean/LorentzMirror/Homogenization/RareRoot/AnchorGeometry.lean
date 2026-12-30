import LorentzMirror.Homogenization.RareRoot.ActualAnchors
import LorentzMirror.Homogenization.RootCharging

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d b : ℕ}

theorem alignedAncestor_eq_offset_div (hb : 0 < b) (digits : Fin d → ℕ → Fin b)
    (q : Site d) (j : ℕ) (i : Fin d) :
    alignedAncestor digits q j i =
      (q i + ((digitAmbientRoot digits j i).val : ℤ)) / (b : ℤ)^j := by
  have he := congrFun (physicalAncestor_aligned hb digits q (m := j) (n := j) le_rfl) i
  have hp : (0 : ℤ) < (b : ℤ)^j := pow_pos (by exact_mod_cast hb) _
  have huv : ((digitAmbientRoot digits j i).val : ℤ) < (b : ℤ)^j := by
    exact_mod_cast (digitAmbientRoot digits j i).isLt
  rw [physicalAncestor_eq_div] at he
  simpa [tileOrigin,Int.ediv_eq_zero_of_lt (by positivity :
    (0 : ℤ) ≤ ((digitAmbientRoot digits j i).val : ℤ)) huv] using he.symm

/-- Base cells in one actual digit ancestor differ by less than that
ancestor's side in every coordinate. -/
theorem alignedAncestor_same_cell_radius (hb : 0 < b) (digits : Fin d → ℕ → Fin b)
    (q r : Site d) (j : ℕ)
    (h : alignedAncestor digits q j = alignedAncestor digits r j) :
    cellWithin (b^j) q r := by
  intro i
  have he := congrFun h i
  rw [alignedAncestor_eq_offset_div hb,alignedAncestor_eq_offset_div hb] at he
  let N : ℤ := (b : ℤ)^j
  let t : ℤ := (digitAmbientRoot digits j i).val
  change (q i + t) / N = (r i + t) / N at he
  have hN : 0 < N := pow_pos (by exact_mod_cast hb) _
  have hq := Int.emod_add_mul_ediv (q i + t) N
  have hr := Int.emod_add_mul_ediv (r i + t) N
  rw [he] at hq
  have hq₁ := Int.emod_nonneg (q i+t) hN.ne'
  have hr₁ := Int.emod_nonneg (r i+t) hN.ne'
  have hq₂ := Int.emod_lt_of_pos (q i+t) hN
  have hr₂ := Int.emod_lt_of_pos (r i+t) hN
  change |q i - r i| ≤ (b^j : ℕ)
  rw [Nat.cast_pow,abs_le]
  exact ⟨by change -N ≤ q i-r i; omega,by change q i-r i ≤ N; omega⟩

/-- The quotient coordinates of two unit-neighboring cells either
coincide or form unit neighbors in the same aligned parent grid. -/
theorem alignedAncestor_unit_step (hb : 0 < b) (digits : Fin d → ℕ → Fin b)
    (q : Site d) (i : Fin d) (j : ℕ) :
    let r := q + Port.displacement (i,true)
    ∀ t, (alignedAncestor digits r j) t - (alignedAncestor digits q j) t =
      if t = i then
        (alignedAncestor digits r j) i - (alignedAncestor digits q j) i
      else 0 := by
  intro r t
  by_cases h : t = i
  · simp [h]
  · simp only [if_neg h,alignedAncestor_eq_offset_div hb]
    have hc : r t = q t := by
      change q t + Port.displacement (i,true) t = q t
      simp [Port.displacement,h]
    rw [hc,sub_self]

theorem alignedAncestor_unit_step_axis (hb : 0 < b) (digits : Fin d → ℕ → Fin b)
    (q : Site d) (i : Fin d) (j : ℕ) :
    let r := q + Port.displacement (i,true)
    let distance := alignedAncestor digits r j i - alignedAncestor digits q j i
    0 ≤ distance ∧ distance ≤ 1 := by
  intro r distance
  have hp : (0 : ℤ) < (b : ℤ)^j := pow_pos (by exact_mod_cast hb) _
  let t : ℤ := (digitAmbientRoot digits j i).val
  have hq : r i = q i + 1 := by
    simp [r,Port.displacement]
  change 0 ≤ alignedAncestor digits r j i - alignedAncestor digits q j i ∧
    alignedAncestor digits r j i - alignedAncestor digits q j i ≤ 1
  rw [alignedAncestor_eq_offset_div hb,alignedAncestor_eq_offset_div hb,hq]
  have h₁ := Int.ediv_le_ediv hp (show q i + t ≤ q i + 1 + t by omega)
  have h₂ := Int.ediv_le_ediv hp (show q i + 1 + t ≤ q i + t + 1 * (b : ℤ)^j by omega)
  rw [Int.add_mul_ediv_right _ _ hp.ne'] at h₂
  have hleft : 0 ≤ (q i + 1 + t) / (b : ℤ)^j - (q i + t) / (b : ℤ)^j := by omega
  have hright : (q i + 1 + t) / (b : ℤ)^j - (q i + t) / (b : ℤ)^j ≤ 1 := by omega
  exact ⟨hleft,hright⟩

theorem alignedAncestor_unit_adj_or_eq (hb : 0 < b) (digits : Fin d → ℕ → Fin b)
    (q : Site d) (i : Fin d) (j : ℕ) :
    let r := q + Port.displacement (i,true)
    alignedAncestor digits q j = alignedAncestor digits r j ∨
      (tileGrid d).Adj (alignedAncestor digits q j) (alignedAncestor digits r j) := by
  intro r
  let x := alignedAncestor digits q j
  let y := alignedAncestor digits r j
  have h := alignedAncestor_unit_step_axis hb digits q i j
  have he := alignedAncestor_unit_step hb digits q i j
  change 0 ≤ y i - x i ∧ y i - x i ≤ 1 at h
  change ∀ t, y t - x t = if t = i then y i - x i else 0 at he
  by_cases hz : y i - x i = 0
  · left
    funext t
    have hzero : y t - x t = 0 := (he t).trans (by rw [hz]; split <;> rfl)
    exact (sub_eq_zero.mp hzero).symm
  · have h₁ : y i - x i = 1 := by omega
    right
    apply (tileGrid_adj_iff_port x y).mpr
    refine ⟨(i,true),?_⟩
    funext t
    change y t = x t + Port.displacement (i,true) t
    have h' := he t
    by_cases ht : t = i
    · subst t
      simp [Port.displacement]
      omega
    · have htZero : y t - x t = 0 := by simpa only [if_neg ht] using h'
      have hdisp : Port.displacement (i,true) t = 0 := by simp [Port.displacement,ht]
      rw [hdisp,add_zero]
      exact sub_eq_zero.mp htZero

end LorentzMirror.Homogenization
