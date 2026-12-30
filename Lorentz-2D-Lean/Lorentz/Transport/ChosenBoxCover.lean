module

public import Lorentz.Transport.ChosenLocal
public import Lorentz.UniqueRay.Confinement

@[expose] public section

namespace Lorentz.Transport

open Exposure ScaleParameterBudget Network.PhysicalEnergy Filter
open scoped Topology Classical

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

def chosenBoxIndex (anchor : Vertex) (step : ℕ) (x : Vertex) : Vertex :=
  (((x.1 - anchor.1) + (step : ℤ) / 2) / (step : ℤ),
    ((x.2 - anchor.2) + (step : ℤ) / 2) / (step : ℤ))

private theorem twice_abs_rounded_offset_le (z : ℤ) {p : ℕ} (hp : 0 < p) :
    2 * |(p : ℤ) * ((z + (p : ℤ)/2) / (p : ℤ)) - z| ≤ (p : ℤ) := by
  let k : ℤ := p
  have hk : 0 < k := by change (0 : ℤ) < (p : ℤ); exact_mod_cast hp
  have hrem := Int.emod_add_mul_ediv (z + k / 2) k
  have hn := Int.emod_nonneg (z + k / 2) hk.ne'
  have hl := Int.emod_lt_of_pos (z + k / 2) hk
  change 2 * |k * ((z + k/2) / k) - z| ≤ k
  have hhalf : k - 1 ≤ 2 * (k / 2) ∧ 2 * (k / 2) ≤ k := by omega
  rw [show 2 * |k * ((z + k/2) / k) - z| =
      |2 * (k * ((z + k/2) / k) - z)| from by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2)]]
  exact abs_le.mpr ⟨by omega, by omega⟩

private theorem chosenBox_center_dist (anchor x : Vertex) {step : ℕ} (hp : 0 < step) :
    dist (anchor + resamplingBoxAnchor step (chosenBoxIndex anchor step x)).toPoint x.toPoint ≤
      (step : ℝ) / 2 := by
  have h₁ := twice_abs_rounded_offset_le (x.1-anchor.1) hp
  have h₂ := twice_abs_rounded_offset_le (x.2-anchor.2) hp
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  have castHalf (z : ℤ) (hz : 2 * |z| ≤ (step : ℤ)) : |(z : ℝ)| ≤ (step : ℝ) / 2 := by
    have h : (2 : ℝ) * |(z : ℝ)| ≤ (step : ℝ) := by exact_mod_cast hz
    linarith only [h]
  constructor
  · simpa [Vertex.toPoint, resamplingBoxAnchor,chosenBoxIndex,Int.cast_add,Int.cast_mul,
      Int.cast_sub,add_comm,sub_sub_eq_add_sub] using castHalf _ h₁
  · simpa [Vertex.toPoint, resamplingBoxAnchor,chosenBoxIndex,Int.cast_add,Int.cast_mul,
      Int.cast_sub,add_comm,sub_sub_eq_add_sub] using castHalf _ h₂

/-- The actual rounded resampling boxes used to cover the energy cut,
with just one nearest lattice center selected for each cut vertex. -/
noncomputable def chosenResamplingBoxes (input : EnergyInput q hq n j) (s : ℝ) : Finset Vertex :=
  (square input.anchor (energyRadius n j)).image
    (chosenBoxIndex input.anchor (chosenResamplingPhysicalStep q hq n j s))

theorem chosenResamplingBoxes_covers (input : EnergyInput q hq n j) (s : ℝ)
    (hL : mesh q hq n j ≤ blockSide q hq n j s) (x : Vertex)
    (hx : x ∈ square input.anchor (energyRadius n j)) :
    ∃ b ∈ chosenResamplingBoxes input s,
      dist (input.anchor + resamplingBoxAnchor (chosenResamplingPhysicalStep q hq n j s) b).toPoint
        x.toPoint ≤ blockSide q hq n j s := by
  refine ⟨_,Finset.mem_image_of_mem _ hx,(chosenBox_center_dist input.anchor x
    (chosenResamplingPhysicalStep_pos q hq n j s)).trans ?_⟩
  have hu := (chosenResamplingPhysicalStep_bounds q hq n j s hL).2
  linarith only [hu,hL]

theorem chosenResamplingBoxes_card_le (input : EnergyInput q hq n j) (s : ℝ) :
    (chosenResamplingBoxes input s).card ≤ (2 * energyRadius n j + 1)^2 := by
  exact Finset.card_image_le.trans_eq (UniqueRay.square_card _ _)

theorem chosenResamplingBoxes_center_mem (input : EnergyInput q hq n j) (s : ℝ)
    (b : Vertex) (hb : b ∈ chosenResamplingBoxes input s) :
    resamplingBoxAnchor (chosenResamplingPhysicalStep q hq n j s) b ∈
      square 0 (energyRadius n j + chosenResamplingPhysicalStep q hq n j s) := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
  let step := chosenResamplingPhysicalStep q hq n j s
  let z := resamplingBoxAnchor step (chosenBoxIndex input.anchor step x)
  have hd := chosenBox_center_dist input.anchor x (chosenResamplingPhysicalStep_pos q hq n j s)
  change dist (input.anchor + z).toPoint x.toPoint ≤ (step : ℝ) / 2 at hd
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le] at hd
  obtain ⟨⟨l₁,u₁⟩,⟨l₂,u₂⟩⟩ := hd
  simp only [Vertex.toPoint,Prod.fst_add,Prod.snd_add,Int.cast_add] at l₁ u₁ l₂ u₂
  have hstep : (0 : ℝ) ≤ step := Nat.cast_nonneg _
  obtain ⟨a₁,b₁,a₂,b₂⟩ := (mem_square _ _ _).mp hx
  have cast {z w : ℤ} (h : z ≤ w) : (z : ℝ) ≤ w := Int.cast_le.mpr h
  have cs₁ := cast a₁
  have ct₁ := cast b₁
  have cs₂ := cast a₂
  have ct₂ := cast b₂
  push_cast at cs₁ ct₁ cs₂ ct₂
  change z ∈ square 0 (energyRadius n j + step)
  rw [mem_square]
  simp only [Prod.fst_zero,Prod.snd_zero,zero_add,zero_sub,Nat.cast_add]
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (show -((energyRadius n j : ℝ) + step) ≤ (z.1 : ℝ) by linarith only [l₁,cs₁,hstep])
  · exact_mod_cast (show (z.1 : ℝ) ≤ (energyRadius n j : ℝ) + step by linarith only [u₁,ct₁,hstep])
  · exact_mod_cast (show -((energyRadius n j : ℝ) + step) ≤ (z.2 : ℝ) by linarith only [l₂,cs₂,hstep])
  · exact_mod_cast (show (z.2 : ℝ) ≤ (energyRadius n j : ℝ) + step by linarith only [u₂,ct₂,hstep])

theorem chosenBlockSide_bounds {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ endTime q hq n j)
    (hM : 1 ≤ moderate q hq n j) :
    mesh q hq n j ≤ blockSide q hq n j s ∧
      blockSide q hq n j s ≤ (moderate q hq n j)^6 * finalSide n j := by
  let M := moderate q hq n j
  let d := mesh q hq n j
  have hM0 := zero_lt_one.trans_le hM
  have hd : 0 < d := by unfold d mesh; positivity
  have hScale : d ≤ lambda q hq n j s := by
    change d ≤ d * Real.exp (s/2)
    exact le_mul_of_one_le_right hd.le (Real.one_le_exp (by linarith only [hs]))
  have hScale' : lambda q hq n j s ≤ lambda q hq n j (endTime q hq n j) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ht])) hd.le
  rw [lambda_end q hq n hM0] at hScale'
  have hbound : endSpacing q hq n j ≤ finalSide n j :=
    div_le_self (by unfold finalSide; positivity) (Real.one_le_sqrt.mpr hM)
  exact ⟨hScale.trans (le_mul_of_one_le_left (hd.le.trans hScale) (one_le_pow₀ hM)),
    mul_le_mul_of_nonneg_left (hScale'.trans hbound) (by positivity)⟩

end Lorentz.Transport
