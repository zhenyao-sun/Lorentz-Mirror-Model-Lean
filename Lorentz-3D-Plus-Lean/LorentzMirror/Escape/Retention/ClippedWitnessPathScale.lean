import LorentzMirror.Escape.Retention.ClippedProbeLogScales

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter
open scoped Topology

/-- Choose the integer terminal count at the source scale. The ceiling
still costs at most a factor two since even one witness has kinetic
arm scale tending to infinity. With this choice the actual fair
shortfall coefficient is at most one half. -/
theorem witnessPathThreshold_eventually (d : ℕ) (hd : 3 ≤ d)
    {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ s : ℕ, 0 < s →
      let B := box p
      let m := p*(B:ℝ)
      let k : ℕ := ⌈α*(s:ℝ)*(B:ℝ)^(d-1)/m⌉₊
      α*(s:ℝ)*(B:ℝ)^(d-1)/m ≤ k ∧
      ∀ W K : ℝ, δ*s ≤ W → 0 ≤ K → K ≤ C*s*m/(B:ℝ)^(d-1) →
        4*K*k/W^2 ≤ 1/2 := by
  let α := δ^2/(16*C)
  have hα : 0 < α := by dsimp [α]; positivity
  refine ⟨α,hα,?_⟩
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT hα,
    logDensity_tendsto.eventually (eventually_ge_atTop (2:ℝ))] with p hp hpα hH s hs
  change 0 < p at hp
  intro B m k
  obtain ⟨hB4,_⟩ := box_mul_bounds hp
  have hpB : 0 < m := lt_of_lt_of_le (by positivity : 0 < logDensity p^4) hB4
  have hB : 0 < (B:ℝ) := pos_of_mul_pos_right hpB hp.le
  have hB1 : 1 ≤ (B:ℝ) := by exact_mod_cast (Nat.cast_pos.mp hB : 0 < B)
  let R := α*(s:ℝ)*(B:ℝ)^(d-1)/m
  have hR : 1 ≤ R := by
    have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
    have hpow : (B:ℝ) ≤ (B:ℝ)^(d-1) := by
      simpa using pow_le_pow_right₀ hB1 (show 1 ≤ d-1 by omega)
    have hc := mul_le_mul hpα.2.le hs' (by norm_num : (0:ℝ) ≤ 1) hα.le
    have hm := mul_le_mul (show p ≤ α*(s:ℝ) by simpa using hc) hpow hB.le (by positivity : 0 ≤ α*(s:ℝ))
    exact (le_div_iff₀ hpB).mpr (by simpa [R,m] using hm)
  refine ⟨Nat.le_ceil _,?_⟩
  intro W K hW hK hcap
  have hk : (k:ℝ) ≤ 2*R := by
    have he : (k:ℝ) < R+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hWpos : 0 < W := lt_of_lt_of_le (by positivity : 0 < δ*(s:ℝ)) hW
  have hWsq := pow_le_pow_left₀ (by positivity : 0 ≤ δ*(s:ℝ)) hW 2
  have he := mul_le_mul hcap hk (Nat.cast_nonneg (α := ℝ) k) (by positivity)
  have hh : (C*(s:ℝ)*m/(B:ℝ)^(d-1))*(2*R) = 2*C*α*(s:ℝ)^2 := by
    dsimp [R]
    field_simp [hpB.ne',pow_ne_zero _ hB.ne'] <;> ring
  rw [hh] at he
  have heq : 8*C*α = δ^2/2 := by dsimp [α]; field_simp [hC.ne'] <;> ring
  have hle : 4*K*k ≤ W^2/2 := by
    have hj := mul_le_mul_of_nonneg_right (le_of_eq heq) (sq_nonneg (s:ℝ))
    nlinarith only [he,hWsq,hj]
  exact (div_le_iff₀ (sq_pos_of_pos hWpos)).mpr (by linarith only [hle])

end LorentzMirror.Retention.ClippedProbeScale
