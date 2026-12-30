import LorentzMirror.Escape.RootLate.LeastOddRootBox
import LorentzMirror.Escape.RootLate.ActualOriginalReportHalf
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention Filter
open scoped Classical Topology

/-- The integer cap for at most twice the kinetic number of marks on
one elementary line. -/
noncomputable def leastOddLineMarkCap (p : ℝ) : ℕ :=
  ⌊2*p*(ClippedProbeScale.box p : ℝ)⌋₊

/-- The two shifted positive row tests each lose at most ζB rows
per plane. Multiplying by the actual number of parallel planes
bounds the number of incomplete ports on a face. -/
noncomputable def leastOddFaceLoss (n : ℕ) (p : ℝ) : ℕ :=
  2 * ⌊p ^ (1/20 : ℝ) * (ClippedProbeScale.box p : ℝ)⌋₊ * (ClippedProbeScale.box p)^(n+1)

/-- An odd branching ratio can be chosen once in each dimension so
that the retained hierarchy's decay factor is strictly below one. -/
theorem exists_odd_retainedBranching (n : ℕ) : ∃ b : ℕ, 3 ≤ b ∧ Odd b ∧
    ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1 := by
  let a : ℝ := ((2*(n+3) : ℕ) : ℝ)*(12+30*((n : ℝ)+6))
  obtain ⟨m,hm⟩ := exists_nat_gt a
  let b := 2*m+3
  have hb : 3 ≤ b := by dsimp [b]; omega
  have hodd : Odd b := ⟨m+1,by dsimp [b]; omega⟩
  refine ⟨b,hb,hodd,?_⟩
  have hpow : (b : ℝ) ≤ (b : ℝ)^(n+1) := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ b by exact_mod_cast (show 1 ≤ b by omega))
      (show 1 ≤ n+1 by omega)
  have hm' : (m : ℝ) ≤ b := by exact_mod_cast (show m ≤ b by dsimp [b]; omega)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul]
  exact hm.trans_le (hm'.trans hpow)

theorem leastOddRetainedCaps_eventually (n : ℕ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let B := ClippedProbeScale.box p
      let M := leastOddLineMarkCap p
      let loss := leastOddFaceLoss n p
      1 ≤ M ∧ (M : ℝ) ≤ 2*(p*B) ∧
        (1/2 : ℝ)*(B : ℝ)^(n+2) ≤ (B^(n+2)-2*loss : ℕ) := by
  have hζ : Tendsto (fun p : ℝ => p ^ (1/20 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const_nhds_zero (by norm_num)
  filter_upwards [self_mem_nhdsWithin, ClippedProbeScale.logDensity_tendsto.eventually_ge_atTop 2,
    hζ.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))] with p hp hlog hsz
  change 0 < p at hp
  let B := ClippedProbeScale.box p
  let ζ := p ^ (1/20 : ℝ)
  let F := ⌊ζ*(B : ℝ)⌋₊
  let loss := 2*F*B^(n+1)
  let M := ⌊2*p*(B : ℝ)⌋₊
  have hb := (ClippedProbeScale.box_mul_bounds hp).1
  change ClippedProbeScale.logDensity p ^ 4 ≤ p*(B:ℝ) at hb
  have hhigh := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hlog 4
  have hm1 : 1 ≤ M := Nat.le_floor (by norm_num at hhigh ⊢; linarith)
  have hm2 : (M:ℝ) ≤ 2*(p*B) := by
    simpa only [M, mul_assoc] using Nat.floor_le (show 0 ≤ 2*p*(B:ℝ) by positivity)
  have hF : (F:ℝ) ≤ ζ*(B:ℝ) := Nat.floor_le (by positivity)
  have hF' : (F:ℝ) ≤ (1/8 : ℝ)*B :=
    hF.trans (mul_le_mul_of_nonneg_right hsz.le (by positivity))
  have hcharge : ((2*loss : ℕ):ℝ) ≤ (1/2 : ℝ)*(B:ℝ)^(n+2) := by
    have hd := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hF' (show 0 ≤ (B:ℝ)^(n+1) by positivity))
      (show (0:ℝ) ≤ 4 by norm_num)
    simp only [loss,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    convert hd using 1
    · ring
    · rw [show n+2 = (n+1)+1 by omega, pow_succ]
      ring
  have hs : 2*loss ≤ B^(n+2) := by
    exact_mod_cast hcharge.trans (mul_le_of_le_one_left (by positivity) (by norm_num : (1/2:ℝ) ≤ 1))
  refine ⟨hm1, hm2, ?_⟩
  change (1/2 : ℝ)*(B:ℝ)^(n+2) ≤ ((B^(n+2)-2*loss : ℕ):ℝ)
  rw [Nat.cast_sub hs, Nat.cast_pow]
  linarith

/-- Once the dimension fixes b and the positive expansion factor c₀,
all real constants for the central half-mass argument can be fixed
before p tends to zero. -/
theorem leastOddCentreScale_eventually (n b : ℕ) {c₀ : ℝ} (hc : 0 < c₀) :
    ∃ D κ : ℝ, 0 < D ∧ 0 < κ ∧ 8*(Fintype.card (Port (n+3)):ℝ)*κ*D ≤ 1 ∧
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let B := ClippedProbeScale.box p
      let M := leastOddLineMarkCap p
      let loss := leastOddFaceLoss n p
      let gap := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
      let S := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt gap)+1)^2
      1 ≤ M ∧ (c₀/2)*(M : ℝ) ≤ c₀*(p*B) ∧
        (1/2 : ℝ)*(B:ℝ)^(n+2) ≤ (B^(n+2)-2*loss : ℕ) ∧
        (4*max S 1) * ((8*(100+1280*((n+3 : ℕ):ℝ)^2/(c₀/2)^2)/(1/2)) *
          ((M:ℝ)/(B:ℝ)^(n+2))) ≤ D*(p*B)/(B:ℝ)^(n+2) := by
  let gap := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
  let S := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt gap)+1)^2
  let C := (4*max S 1) * (8*(100+1280*((n+3 : ℕ):ℝ)^2/(c₀/2)^2)/(1/2))
  let D := C*2
  let card : ℝ := Fintype.card (Port (n+3))
  let κ := (16*card*D)⁻¹
  have hC : 0 < C := by
    dsimp only [C]
    have hS : 0 < max S 1 := zero_lt_one.trans_le (le_max_right _ _)
    positivity
  have hD : 0 < D := mul_pos hC (by norm_num)
  have hcard : 0 < card := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Port.first (by omega)⟩)
  have hκ : 0 < κ := inv_pos.mpr (by positivity)
  refine ⟨D,κ,hD,hκ,?_,?_⟩
  · change 8*card*(16*card*D)⁻¹*D ≤ 1
    field_simp
    nlinarith
  · filter_upwards [leastOddRetainedCaps_eventually n] with p ⟨hm1,hm2,hloss⟩
    refine ⟨hm1,?_,hloss,?_⟩
    · have hr := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ c₀/2 by positivity)
      linarith
    · have hbound := centreFace_budget_of_markCap n b (ClippedProbeScale.box p)
        (leastOddLineMarkCap p) (c₀/2) (1/2) p 2 (by norm_num) hm2
      simpa only [D,C,S,gap,mul_assoc] using hbound

end LorentzMirror.Escape.RootLate
