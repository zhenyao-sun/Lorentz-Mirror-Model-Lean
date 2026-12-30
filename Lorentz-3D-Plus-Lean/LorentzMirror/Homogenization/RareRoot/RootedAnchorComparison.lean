import LorentzMirror.Homogenization.RareRoot.RootedAnchorMeans
import LorentzMirror.Homogenization.RareRoot.SelectedRouteWindowEnergy

open LorentzMirror.Moments LorentzMirror.Retention
open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

variable {d : ℕ}

noncomputable def exclusionCubeVariation (g : Site d → ℂ) (q : Site d) (r : ℕ) : ℝ :=
  ∑ e ∈ exclusionCubeEdges q r, ‖g (e.1 + Port.displacement (e.2,true)) - g e.1‖

/-- The exact physical neighbor sum controls the difference of two
concentric coarse cube averages. The constant is (W/s^d), where
(W) and (s) are their outer and inner side lengths. -/
theorem exclusionCubeMean_norm_sub_le_variation (g : Site d → ℂ)
    (q : Site d) (r R : ℕ) (hr : r ≤ R) :
    ‖exclusionCubeMean g q r - exclusionCubeMean g q R‖ ≤
      ((2*R+1 : ℕ) : ℝ) / (((2*r+1 : ℕ) : ℝ)^d) * exclusionCubeVariation g q R := by
  let offset : Fin d → ℕ := fun _ => R-r
  have hoff (i : Fin d) : offset i + (2*r+1) ≤ 2*R+1 := by
    dsimp [offset]
    omega
  let emb := gridSubchart offset hoff
  let S := Finset.univ.map emb
  let u (x : Fin d → Fin (2*R+1)) := g (exclusionCubeSite q R x)
  letI : NeZero (2*R+1) := ⟨by omega⟩
  have hS : S.Nonempty := ⟨emb (fun _ => ⟨0,by omega⟩),by simp [S]⟩
  have hcard : S.card = (2*r+1)^d := by simp [S,Fintype.card_fun]
  have hchart (x : Fin d → Fin (2*r+1)) :
      exclusionCubeSite q R (emb x) = exclusionCubeSite q r x := by
    funext i
    change q i - R + (((R-r) + (x i).val : ℕ) : ℤ) = q i - r + (x i : ℤ)
    rw [Nat.cast_add,Nat.cast_sub hr]
    ring
  have hsum : (∑ x ∈ S, u x) = ∑ x, g (exclusionCubeSite q r x) := by
    rw [Finset.sum_map]
    simp only [u,hchart]
  have hv : gridVariation u = exclusionCubeVariation g q R := by
    rw [gridVariation_eq_positiveEdges,exclusionCubeVariation,exclusionCubeEdges,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro e _
    change ‖g (exclusionCubeSite q R e.head) - g (exclusionCubeSite q R e.2.val)‖ = _
    rw [exclusionCubeEdgeName_head]
    rfl
  have h := grid_subaverage_norm_le u S hS
  rw [hsum,hcard,hv] at h
  simpa [exclusionCubeMean,u,Fintype.card_fun] using h

/-- Comparing both averages to the same doubled cube permits a final
nondyadic scale without changing the physical route family. -/
theorem exclusionCubeMean_norm_sub_le_doubleVariation (g : Site d → ℂ)
    (q : Site d) (r R : ℕ) (hr : r ≤ R) (hR : R ≤ 2*r) :
    ‖exclusionCubeMean g q r - exclusionCubeMean g q R‖ ≤
      (2 * ((4*r+1 : ℕ) : ℝ) / (((2*r+1 : ℕ) : ℝ)^d)) *
        exclusionCubeVariation g q (2*r) := by
  let M := exclusionCubeMean g q
  let V := exclusionCubeVariation g q (2*r)
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hpow : (((2*r+1 : ℕ) : ℝ)^d) ≤ (((2*R+1 : ℕ) : ℝ)^d) := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (show 2*r+1 ≤ 2*R+1 by omega)
  have hden : 0 < (((2*r+1 : ℕ) : ℝ)^d) := by positivity
  have hc := div_le_div_of_nonneg_left (a := (((4*r+1 : ℕ) : ℝ))) (by positivity) hden hpow
  have hE₁ := exclusionCubeMean_norm_sub_le_variation g q r (2*r) (by omega)
  have hE₂ := exclusionCubeMean_norm_sub_le_variation g q R (2*r) hR
  rw [show 2*(2*r)+1 = 4*r+1 by omega] at hE₁ hE₂
  change ‖M r - M R‖ ≤ _
  calc
    _ = ‖(M r - M (2*r)) + (M (2*r) - M R)‖ := by ring_nf
    _ ≤ ‖M r - M (2*r)‖ + ‖M R - M (2*r)‖ := by
      rw [norm_sub_rev (M R) (M (2*r))]
      exact norm_add_le _ _
    _ ≤ (((4*r+1 : ℕ) : ℝ) / (((2*r+1 : ℕ) : ℝ)^d)) * V +
        (((4*r+1 : ℕ) : ℝ) / (((2*R+1 : ℕ) : ℝ)^d)) * V := add_le_add hE₁ hE₂
    _ ≤ _ := by
      change _ ≤ _ * V
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ hV
      rw [show (2 : ℝ) * ((4*r+1 : ℕ) : ℝ) / (((2*r+1 : ℕ) : ℝ)^d) =
        ((4*r+1 : ℕ) : ℝ) / (((2*r+1 : ℕ) : ℝ)^d) +
          ((4*r+1 : ℕ) : ℝ) / (((2*r+1 : ℕ) : ℝ)^d) by ring]
      exact add_le_add le_rfl hc

end LorentzMirror.Homogenization
