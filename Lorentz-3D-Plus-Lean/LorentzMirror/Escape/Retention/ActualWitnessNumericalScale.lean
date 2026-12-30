import LorentzMirror.Escape.Retention.HighestBadGroundedCurrent
import LorentzMirror.Escape.Retention.ClippedWitnessPathScale
import LorentzMirror.Escape.RootLate.LeastOddRetainedConstants

namespace LorentzMirror.Retention.ClippedProbeScale

open LorentzMirror.Escape.RootLate Filter
open scoped Topology

/-- Choose the constants for the genuine same-code witness current.
The expansion test and the mark and face caps are the literal source
scale tests. The cutoff is uniform in the number of witness leaves. -/
theorem actualWitnessNumericalScale_eventually (n b : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ p : ℝ in 𝓝[>] 0,
      let B := box p
      let M := leastOddLineMarkCap p
      let loss := leastOddFaceLoss n p
      let α : ℝ := c/2
      let β : ℝ := 1/2
      let δ : ℝ := (4*(3:ℝ)^(n+3))⁻¹
      let D := (8*(100+1280*((n+3:ℕ):ℝ)^2/α^2)/β) * ((M:ℝ)/(B:ℝ)^(n+2))
      1 ≤ M ∧ loss < B^(n+2) ∧ α*(M:ℝ) ≤ c*(p*(B:ℝ)) ∧
      β*(B:ℝ)^(n+2) ≤ ((B^(n+2)-2*loss:ℕ):ℝ) ∧
      ∀ s : ℕ, 0 < s → ∃ k : ℕ,
        2*κ*(s:ℝ)*(B:ℝ)^(n+2)/(p*(B:ℝ)) ≤ ((k+1:ℕ):ℝ) ∧
        ∀ W : ℝ, δ*s ≤ W →
        4*(2*(2*((s:ℝ)*groundedWitnessEnergyConstant b n+s)*D +
          (s:ℝ)/(B:ℝ)^(n+2)))*k/W^2 ≤ 1/2 := by
  let α : ℝ := c/2
  let β : ℝ := 1/2
  let δ : ℝ := (4*(3:ℝ)^(n+3))⁻¹
  let G := groundedWitnessEnergyConstant b n
  let D₀ := 8*(100+1280*((n+3:ℕ):ℝ)^2/α^2)/β
  let C := 8*(G+1)*D₀+2
  have hG : 0 ≤ G := by dsimp [G,groundedWitnessEnergyConstant]; positivity
  have hD₀ : 0 < D₀ := by dsimp [D₀,α,β]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨a,ha,hpath⟩ := witnessPathThreshold_eventually (n+3) (by omega) hC hδ
  let κ := a/2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ,hκ,?_⟩
  filter_upwards [self_mem_nhdsWithin,leastOddRetainedCaps_eventually n,hpath,
      logDensity_tendsto.eventually_ge_atTop (1:ℝ)]
    with p hp hcap hpairs hH B M loss α' β' δ' D
  change 0 < p at hp
  obtain ⟨hm,hmcap,hwidth⟩ := hcap
  have hB : 0 < (B:ℝ) := by
    obtain ⟨j,hj⟩ := odd_box p
    change 0 < (box p:ℝ)
    exact Nat.cast_pos.mpr (by omega)
  have hsmall : loss < B^(n+2) := by
    by_contra! hcontra
    have hz : B^(n+2)-2*loss = 0 := by omega
    rw [hz] at hwidth
    simp only [Nat.cast_zero] at hwidth
    exact (mul_pos (by norm_num : (0:ℝ) < 1/2) (pow_pos hB _)).not_ge hwidth
  have hco : α'*(M:ℝ) ≤ c*(p*(B:ℝ)) := by
    change (c/2)*(M:ℝ) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hmcap hc.le]
  refine ⟨hm,hsmall,hco,hwidth,?_⟩
  intro s hs
  obtain ⟨hk,hk'⟩ := hpairs s hs
  let k : ℕ := ⌈a*(s:ℝ)*(B:ℝ)^(n+3-1)/(p*(B:ℝ))⌉₊
  refine ⟨k,?_,?_⟩
  · have he : 2*κ = a := by dsimp [κ]; ring
    rw [he, ← show n+3-1 = n+2 by omega]
    exact hk.trans (Nat.cast_le.mpr (Nat.le_succ k))
  · intro W hW
    let K := 2*(2*((s:ℝ)*G+s)*D + (s:ℝ)/(B:ℝ)^(n+2))
    have hbase : logDensity p^4 ≤ p*(B:ℝ) := (box_mul_bounds hp).1
    have hBp : 1 ≤ p*(B:ℝ) := (one_le_pow₀ hH).trans hbase
    have hD : D ≤ D₀*(2*(p*(B:ℝ))/(B:ℝ)^(n+2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmcap (by positivity)) hD₀.le
    have hK : 0 ≤ K := by dsimp [K,D,D₀,α',β',α,β]; positivity
    have hK' : K ≤ C*(s:ℝ)*(p*(B:ℝ))/(B:ℝ)^(n+3-1) := by
      rw [show n+3-1 = n+2 by omega]
      have hh := mul_le_mul_of_nonneg_left hD (show 0 ≤ 4*((s:ℝ)*G+s) by positivity)
      have he := mul_le_mul_of_nonneg_left hBp (show 0 ≤ 2*(s:ℝ)/(B:ℝ)^(n+2) by positivity)
      calc
        K = 4*((s:ℝ)*G+s)*D+2*(s:ℝ)/(B:ℝ)^(n+2) := by dsimp [K]; ring
        _ ≤ 4*((s:ℝ)*G+s)*(D₀*(2*(p*(B:ℝ))/(B:ℝ)^(n+2))) +
              (2*(s:ℝ)/(B:ℝ)^(n+2))*(p*(B:ℝ)) := add_le_add hh (by simpa only [mul_one] using he)
        _ = _ := by dsimp [C]; ring
    exact hk' W K hW hK hK'

end LorentzMirror.Retention.ClippedProbeScale
