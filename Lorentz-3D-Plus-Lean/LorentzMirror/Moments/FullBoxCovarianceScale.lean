import LorentzMirror.Moments.FullBoxJumpScale
import LorentzMirror.Escape.Retention.PhysicalWitnessTreeFlow

namespace LorentzMirror.Moments

open Filter LorentzMirror.Retention LorentzMirror.Retention.ClippedProbeScale
open scoped Topology

/-- The source trail, slice and contact budgets give the full-box
coercivity inequality for every sufficiently small density. -/
theorem fullBoxCovarianceScale_eventually (n b : ℕ) (a s : ℝ)
    (ha : 0 < a) (hs : 0 < s) (hb : 4*(n+3)*(12+30*(n+6)) < b) :
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    η < 1 ∧ ∀ᶠ p : ℝ in 𝓝[>] 0,
      let B := box p
      let L := ⌊a*p*(B:ℝ)⌋₊
      let K := expansionSliceQuota p
      let slope := s*p*(B:ℝ)
      let face := B^((n+3)-1) - 2*(K*B^((n+3)-2))
      let Q : ℝ := 8 * (L : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 * L * (L+1)^2 / slope^2
      let C : ℝ := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
      K < B ∧ 2*((n+3 : ℕ) : ℝ) < slope ∧ 0 < face ∧ 16*C*(10*Q+20) ≤ face := by
  intro η
  have hη : η < 1 := by linarith only [physical_witness_eta_lt_half b n hb]
  refine ⟨hη,?_⟩
  let d := n+3
  let C : ℝ := (Real.sqrt ((b^d) : ℕ) / (1-Real.sqrt η)+1)^2
  let R : ℝ := 8*a + 128 * (d:ℝ)^2 * a * (a+1)^2 / s^2
  let H₀ : ℝ := 32*C*(10*R+20) + 2*(d:ℝ)/s + 2
  have hC : 0 ≤ C := sq_nonneg _
  have hR : 0 ≤ R := by dsimp [R]; positivity
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    logDensity_tendsto.eventually (eventually_ge_atTop H₀),
    fullBoxJumpScale_eventually d b (by dsimp [d]; omega)] with p hp hp1 hH hJ
  change 0 < p at hp
  intro B L K h face Q C'
  let H := logDensity p
  let m := p*(B:ℝ)
  obtain ⟨hB,hloss,-⟩ := hJ
  have hH₂ : 2 ≤ H := le_trans (show 2 ≤ H₀ from by
    dsimp [H₀]
    linarith only [show 0 ≤ 32*C*(10*R+20) by positivity,show 0 ≤ 2*(d:ℝ)/s by positivity]) hH
  have hHm : H ≤ m := by
    have hH₄ : H ≤ H^4 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ H by linarith) (show 1 ≤ 4 by norm_num)
    exact hH₄.trans (box_mul_bounds hp).1
  have hm₁ : 1 ≤ m := by linarith
  have hmB : m ≤ B := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp1.2.le (Nat.cast_nonneg (α := ℝ) B)
  have hSlope : 2*(d:ℝ) < h := by
    have ht : 2*(d:ℝ)/s < H₀ := by
      dsimp [H₀]
      linarith only [show 0 ≤ 32*C*(10*R+20) by positivity]
    have hh := (div_lt_iff₀ hs).mp (ht.trans_le (hH.trans hHm))
    simpa only [h,m,mul_assoc,mul_comm s] using hh
  have hL : (L:ℝ) ≤ a*m := by
    rw [← mul_assoc]
    exact Nat.floor_le (by positivity)
  have hL' : (L:ℝ)+1 ≤ (a+1)*m := by linarith only [hL,hm₁,show (a+1)*m = a*m+m by ring]
  have hQ : Q ≤ R*m := by
    have hmul := mul_le_mul hL (pow_le_pow_left₀ (by positivity) hL' 2)
      (by positivity : (0:ℝ) ≤ ((L:ℝ)+1)^2) (by positivity : 0 ≤ a*m)
    calc
      Q ≤ 8*(a*m) + 128*(d:ℝ)^2*(a*m)*((a+1)*m)^2/h^2 := by
        apply add_le_add (by gcongr)
        apply div_le_div_of_nonneg_right _ (sq_nonneg h)
        nlinarith only [mul_le_mul_of_nonneg_left hmul (show 0 ≤ 128*(d:ℝ)^2 by positivity)]
      _ = R*m := by
        have hh : h = s*m := by dsimp [h,m]; ring
        rw [hh]
        dsimp [R]
        field_simp [ne_of_gt hs,show m ≠ 0 by linarith] <;> ring
  have hK4 : 4*K ≤ B := by
    have hM : 4 ≤ 12*(lineMarkQuota p+1) := by omega
    exact (Nat.mul_le_mul_right K hM).trans hloss
  have hK : K < B := by
    have hB₀ : 0 < B := (Nat.mul_pos (by decide : 0 < 24) (by dsimp [d]; omega)).trans_le hB
    omega
  have hface : (face : ℝ) = ((B:ℝ)-2*K)*(B:ℝ)^(n+1) := by
    have he : B^(n+3-1) = B * B^(n+1) := by
      rw [show n+3-1 = (n+1)+1 by omega,pow_succ']
    have hle : 2*(K*B^((n+3)-2)) ≤ B^((n+3)-1) := by
      rw [he,show n+3-2 = n+1 by omega,← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    dsimp only [face]
    rw [Nat.cast_sub hle,he, show n+3-2 = n+1 by omega]
    push_cast
    ring
  have hB₁ : 1 ≤ (B:ℝ) := hm₁.trans hmB
  have hmain : (B:ℝ)^2/2 ≤ face := by
    rw [hface]
    have h₁ : (B:ℝ)/2 ≤ B-2*K := by
      have hh : 4*(K:ℝ) ≤ B := by exact_mod_cast hK4
      linarith
    have h₂ : (B:ℝ) ≤ (B:ℝ)^(n+1) := by
      simpa using pow_le_pow_right₀ hB₁ (show 1 ≤ n+1 by omega)
    have h₃ := mul_le_mul h₁ h₂ (show 0 ≤ (B:ℝ) by positivity)
      (show 0 ≤ (B:ℝ)-2*K by linarith)
    nlinarith only [h₃]
  refine ⟨hK,hSlope,by exact_mod_cast (show 0 < (face:ℝ) from (by positivity : 0 < (B:ℝ)^2/2).trans_le hmain),?_⟩
  have hsize : 32*C*(10*R+20) ≤ (B:ℝ) := by
    have hle : 32*C*(10*R+20) ≤ H₀ := by
      dsimp [H₀]
      linarith only [show 0 ≤ 2*(d:ℝ)/s by positivity]
    exact hle.trans (hH.trans (hHm.trans hmB))
  have hR' := mul_le_mul_of_nonneg_left hmB hR
  have hlin : 10*Q+20 ≤ (10*R+20)*(B:ℝ) := by nlinarith only [hQ,hR',hB₁]
  change 16*C*(10*Q+20) ≤ _
  calc
    _ ≤ 16*C*((10*R+20)*(B:ℝ)) := mul_le_mul_of_nonneg_left hlin (by positivity)
    _ ≤ (B:ℝ)^2/2 := by nlinarith only [mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg (α := ℝ) B)]
    _ ≤ _ := hmain

end LorentzMirror.Moments
