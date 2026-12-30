import LorentzMirror.Moments.JumpReportScale
import LorentzMirror.Escape.Retention.ClippedProbeExpansionScale

namespace LorentzMirror.Moments

open Filter Asymptotics LorentzMirror.Retention.ClippedProbeScale
open scoped Topology ENNReal

private theorem source_spacing_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, logDensity p ^ 4 * spacingZeta p ≤ ε := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (4 : ℝ)
    (show -(1/20 : ℝ) < 0 by norm_num)).bound hε
  filter_upwards [self_mem_nhdsWithin,logDensity_tendsto.eventually (eventually_ge_atTop (0:ℝ)),h]
    with p hp hH hh
  change 0 < p at hp
  have hl : Real.log p ≤ 0 := by change 0 ≤ -Real.log p at hH; linarith
  have hpow : 0 ≤ p ^ ((20 : ℝ)⁻¹) := Real.rpow_nonneg hp.le _
  have h' : logDensity p ^ 4 ≤ ε * (spacingZeta p)⁻¹ := by
    simpa [Real.norm_eq_abs,Real.rpow_natCast,abs_of_nonpos hl,logDensity,spacingZeta,
      Real.rpow_neg hp.le, one_div, abs_of_nonneg hpow] using hh
  have hz : 0 < spacingZeta p := Real.rpow_pos_of_pos hp _
  exact (le_div_iff₀ hz).mp (by simpa [div_eq_mul_inv] using h')

/-- At the source's least odd cell scale, the actual line and slice quotas
leave enough sites per trimmed jump leaf for the fixed branching entropy. -/
theorem fullBoxJumpScale_of_cap_eventually (d b : ℕ) (hd : 0 < d)
    (a : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let B := box p
      let K := expansionSliceQuota p
      let M := ⌊a*p*(B:ℝ)⌋₊
      let N := B/(12*d)
      let c := (flagLowerMass d p).toReal * B/(48*d)
      24*d ≤ B ∧ 12*(M+1)*K ≤ B ∧ 2*d*N + 2*(M+1)*K ≤ B/3+1 ∧ 0 < c ∧
        c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal * N := by
  classical
  let J := Fintype.card (Matching d)
  let e := Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ)
  let H₀ : ℝ := 48*d*J*max e 0 + 24*d + 2
  have hJ : 0 < (J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let D := 12*(2*a+1)
  have hD : 0 < D := by dsimp [D]; positivity
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    logDensity_tendsto.eventually (eventually_ge_atTop H₀),source_spacing_small (inv_pos.mpr hD)]
    with p hp hp1 hH hζ
  change 0 < p at hp
  intro B K M N c
  let H := logDensity p
  let ζ := spacingZeta p
  have hζ₀ : 0 ≤ ζ := Real.rpow_nonneg hp.le _
  have hH₂ : 2 ≤ H := le_trans (show 2 ≤ H₀ from by
    dsimp [H₀]
    linarith only [show 0 ≤ 48*(d:ℝ)*J*max e 0 by positivity,
      show 0 ≤ 24*(d:ℝ) by positivity]) hH
  obtain ⟨_,_,hm₀,hm₁⟩ := room hp hp1.2.le hH₂
  have hH₄ : H ≤ H^4 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ H by linarith) (show 1 ≤ 4 by norm_num)
  have h24 : 24*d ≤ B := by
    have hB : p*(B:ℝ) ≤ B := by simpa using mul_le_mul_of_nonneg_right hp1.2.le (Nat.cast_nonneg B)
    have hh : 24*(d:ℝ) ≤ H₀ := by
      dsimp [H₀]
      linarith only [show 0 ≤ 48*(d:ℝ)*J*max e 0 by positivity]
    have : 24*(d:ℝ) ≤ B := hh.trans (hH.trans (hH₄.trans (hm₀.trans hB)))
    exact_mod_cast this
  have hM : (M:ℝ) ≤ a*(p*(B:ℝ)) := by
    rw [← mul_assoc]
    exact Nat.floor_le (by positivity)
  have hK : (K:ℝ) ≤ ζ*(B:ℝ) := Nat.floor_le (by positivity)
  have hM' : (M:ℝ)+1 ≤ (2*a+1)*H^4 := by
    have hh : 1 ≤ H^4 := one_le_pow₀ (by linarith)
    nlinarith only [hM,mul_le_mul_of_nonneg_left hm₁ ha,hh]
  have hloss : 12*(M+1)*K ≤ B := by
    have h₁ := mul_le_mul (show 12*((M:ℝ)+1) ≤ D*H^4 by dsimp [D]; linarith)
      hK (Nat.cast_nonneg K) (by positivity)
    have h₂ : D*(H^4*ζ) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hζ hD.le
      rwa [mul_inv_cancel₀ hD.ne'] at h
    have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) B)
    have h₄ : 12*((M:ℝ)+1)*K ≤ B := by nlinarith only [h₁,h₃]
    exact_mod_cast h₄
  have hflag : (flagLowerMass d p).toReal = p/J := by
    rw [flagLowerMass,density_of_mem ⟨hp.le,hp1.2.le⟩,ENNReal.toReal_mul,
      ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hp.le,div_eq_mul_inv]
  have hn : 48*(d:ℝ)*J*e ≤ H := by
    have he := mul_le_mul_of_nonneg_left (le_max_left e 0) (show 0 ≤ 48*(d:ℝ)*J by positivity)
    dsimp [H₀] at hH
    linarith
  have hcost : e ≤ (flagLowerMass d p).toReal * B / (48*d) := by
    rw [hflag,div_mul_eq_mul_div,div_div]
    apply (le_div_iff₀ (mul_pos hJ (by positivity))).mpr
    calc
      _ = 48*(d:ℝ)*J*e := by ring
      _ ≤ p*(B:ℝ) := hn.trans (hH₄.trans hm₀)
  exact ⟨h24,hloss,jumpReport_parameters hd h24 hloss p (by rw [hflag]; exact div_pos hp hJ) hcost⟩

/-- The line-count specialization of the general jump-scale budget. -/
theorem fullBoxJumpScale_eventually (d b : ℕ) (hd : 0 < d) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let B := box p
      let K := expansionSliceQuota p
      let M := lineMarkQuota p
      let N := B/(12*d)
      let c := (flagLowerMass d p).toReal * B/(48*d)
      24*d ≤ B ∧ 12*(M+1)*K ≤ B ∧ 2*d*N + 2*(M+1)*K ≤ B/3+1 ∧ 0 < c ∧
        c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal * N :=
  fullBoxJumpScale_of_cap_eventually d b hd 2 (by norm_num)

end LorentzMirror.Moments
