import LorentzMirror.Moments.MeanTransferAssembly
import LorentzMirror.Moments.DualEnergy

namespace LorentzMirror.Moments

open scoped BigOperators Classical

/-- A subfamily of post-cut cells can be charged to the full old projection.
The majorant uses the old projection and the per-cell volume cap only. -/
theorem pushCellMass_embed_le {A C R : Type*} [Fintype A] [Fintype C] [Fintype R]
    (embed : A ↪ C) (q : C → R) (m : A → ℝ) (volume : ℝ) (hv : 0 ≤ volume)
    (hm : ∀ x, m x ≤ volume) (y : R) :
    pushCellMass (q ∘ embed) m y ≤ pushCellMass q (fun _ => volume) y := by
  classical
  unfold pushCellMass
  calc
    _ ≤ ∑ x : A, if q (embed x) = y then volume else 0 := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : q (embed x) = y <;> simp [hx, hm x]
    _ = ∑ x ∈ Finset.univ.map embed, if q x = y then volume else 0 := by
      rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro x _ _
      split
      · exact hv
      · exact le_rfl)

namespace DirectedNetwork

variable {I T E R : Type*} [Fintype I] [Fintype E] [Fintype R]

/-- Combining the squared transfer error with the fixed-mass old grounding
budget controls the all-ones resolvent. The old means are tested only on
nonnegative potentials, so a deterministic pre-cut mass majorant suffices. -/
theorem grounded_ones_le_oldMean_transfer (G : DirectedNetwork I T E) (hg : G.ReachesGround)
    (oldMean : (I → ℝ) → R → ℝ) (actual fixed : R → ℝ)
    (hle : ∀ i, actual i ≤ fixed i)
    (hmean : ∀ u, (∀ x, 0 ≤ u x) → ∀ i, 0 ≤ oldMean u i)
    (transfer budget : ℝ)
    (htransfer : ∀ u, ((∑ x, u x) - ∑ i, actual i * oldMean u i)^2 ≤ transfer * G.energy u)
    (hbudget : ∀ u, (∑ i, fixed i * oldMean u i)^2 ≤ budget * G.energy u)
    {z : I → ℝ} (hz : G.grounded z = fun _ => 1) (hcost : 0 ≤ transfer + budget) :
    (∑ x, z x) ≤ 2 * (transfer + budget) := by
  have hn := G.grounded_solution_nonneg hg hz (fun _ => zero_le_one)
  let s := ∑ x, z x
  have hs : 0 ≤ s := Finset.sum_nonneg fun x _ => hn x
  have he : G.energy z = s := by
    rw [energy, ← G.grounded_green, hz]
    simp [s]
  let a := ∑ i, actual i * oldMean z i
  let f := ∑ i, fixed i * oldMean z i
  have haf : a ≤ f :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (hmean z hn i)
  have htr : (s - a)^2 ≤ transfer * s := by
    simpa only [he] using htransfer z
  have hbd : f^2 ≤ budget * s := by
    simpa only [he] using hbudget z
  have hsq : s^2 ≤ 2 * (transfer + budget) * s := by
    have hl : s ≤ (s - a) + f := by linarith
    have hmono := pow_le_pow_left₀ hs hl 2
    nlinarith only [hmono, htr, hbd, sq_nonneg ((s - a) - f)]
  rcases hs.eq_or_lt with hzero | hpos
  · change s ≤ _
    rw [← hzero]
    positivity
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hsq) hpos

end DirectedNetwork
end LorentzMirror.Moments
