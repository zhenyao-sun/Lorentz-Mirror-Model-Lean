import LorentzMirror.Homogenization.SignedErgodicity.HilbertBlockAverage
import LorentzMirror.Homogenization.SignedErgodicity.BlockBoundary

open Filter
open scoped Classical BigOperators Topology

namespace LorentzMirror.Homogenization

open Moments.CutVolume

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Average of a translation action over a finite lattice block. -/
noncomputable def latticeLinearAverage (T : Site d → H →ₗᵢ[ℝ] H) (S : Finset (Site d)) :
    H →L[ℝ] H :=
  ((S.card : ℝ)⁻¹) • ∑ q ∈ S, (T q).toContinuousLinearMap

theorem latticeLinearAverage_apply (T : Site d → H →ₗᵢ[ℝ] H) (S : Finset (Site d)) (v : H) :
    latticeLinearAverage T S v = ((S.card : ℝ)⁻¹) • ∑ q ∈ S, T q v := by
  simp [latticeLinearAverage,ContinuousLinearMap.sum_apply]

theorem norm_latticeLinearAverage_le (T : Site d → H →ₗᵢ[ℝ] H) (S : Finset (Site d)) (v : H) :
    ‖latticeLinearAverage T S v‖ ≤ ‖v‖ := by
  by_cases hs : S.card = 0
  · simp [latticeLinearAverage_apply,hs]
  have hS : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
  rw [latticeLinearAverage_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hS.le)]
  calc
    _ ≤ (S.card : ℝ)⁻¹*∑ q ∈ S, ‖T q v‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hS.le)
    _ = ‖v‖ := by
      simp only [LinearIsometry.norm_map,Finset.sum_const,nsmul_eq_mul]
      rw [← mul_assoc,inv_mul_cancel₀ hS.ne',one_mul]

private theorem latticeLinearAverage_fixed (T : Site d → H →ₗᵢ[ℝ] H) (S : Finset (Site d))
    (hS : S.Nonempty) (v : H) (h : ∀ q, T q v = v) :
    latticeLinearAverage T S v = v := by
  have hp : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  rw [latticeLinearAverage_apply]
  simp_rw [h,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]

private theorem norm_sum_diff_le_collar (T : Site d → H →ₗᵢ[ℝ] H) (S U : Finset (Site d))
    (v : H) :
    ‖(∑ q ∈ S,T q v)-(∑ q ∈ U,T q v)‖ ≤
      (((S \ U).card+(U \ S).card : ℕ) : ℝ)*‖v‖ := by
  have hd₁ : S \ (S ∩ U) = S \ U := by
    ext q
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hd₂ : U \ (S ∩ U) = U \ S := by
    ext q
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have he₁ : (∑ q ∈ S \ U,T q v)+(∑ q ∈ S ∩ U,T q v) = ∑ q ∈ S,T q v := by
    simpa only [hd₁] using (Finset.sum_sdiff (f := fun q => T q v)
      (show S ∩ U ⊆ S from Finset.inter_subset_left))
  have he₂ : (∑ q ∈ U \ S,T q v)+(∑ q ∈ S ∩ U,T q v) = ∑ q ∈ U,T q v := by
    simpa only [hd₂] using (Finset.sum_sdiff (f := fun q => T q v)
      (show S ∩ U ⊆ U from Finset.inter_subset_right))
  rw [← he₁,← he₂,add_sub_add_right_eq_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_)
  simp only [LinearIsometry.norm_map,Finset.sum_const,nsmul_eq_mul,Nat.cast_add,add_mul,le_refl]

/-- Square-integrable translation averages on expanding lattice
blocks converge to a common fixed vector, uniformly in the choice of
block corners. Indexing by side (k+1) avoids the empty block. -/
theorem tendsto_latticeLinearAverage_to_fixed
    (T : Site d → H →ₗᵢ[ℝ] H) (hadd : ∀ q r v, T q (T r v) = T (r+q) v)
    (x : ℕ → Site d) (v : H) :
    ∃ w : H, (∀ i, T i w = w) ∧
      Tendsto (fun k => latticeLinearAverage T (cellSites (x (k+1)) (k+1)) v) atTop (𝓝 w) := by
  apply tendsto_contractingAverages_to_fixed T (fun k => latticeLinearAverage T
    (cellSites (x (k+1)) (k+1))) (fun k => norm_latticeLinearAverage_le T _) _ _ v
  · intro u hu k
    refine latticeLinearAverage_fixed T _ ?_ u hu
    refine ⟨x (k+1),Retention.mem_cellSites_iff_coordinates.mpr (fun i => ?_)⟩
    simp
  · intro q u
    have hr := (tendsto_latticeBlock_sdiff_ratio q x).comp (tendsto_add_atTop_nat 1)
    have hh := hr.mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => ‖u‖) atTop (𝓝 ‖u‖))
    rw [zero_mul] at hh
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ hh
    intro k
    let R := k+1
    let S := cellSites (x R) R
    let U := cellSites (q+x R) R
    have hcard : (S.card : ℝ) = (R : ℝ)^d := by simp [S,latticeBlock_card]
    have hscale : 0 ≤ (S.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have he : (∑ r ∈ S,T r (T q u)) = ∑ r ∈ U,T r u := by
      simp_rw [hadd]
      rw [show U = S.image (fun s => q+s) from (latticeBlock_image_add (x R) q R).symm,Finset.sum_image]
      exact fun _ _ _ _ hr => add_left_cancel hr
    change ‖latticeLinearAverage T S (T q u-u)‖ ≤
      (((S \ U).card+(U \ S).card : ℕ) : ℝ)/(R : ℝ)^d*‖u‖
    rw [Nat.add_comm (S \ U).card (U \ S).card]
    rw [latticeLinearAverage_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hscale]
    simp_rw [map_sub,Finset.sum_sub_distrib,he]
    refine (mul_le_mul_of_nonneg_left (norm_sum_diff_le_collar T U S u) hscale).trans ?_
    rw [hcard,div_eq_mul_inv]
    exact le_of_eq (by ring)

end LorentzMirror.Homogenization
