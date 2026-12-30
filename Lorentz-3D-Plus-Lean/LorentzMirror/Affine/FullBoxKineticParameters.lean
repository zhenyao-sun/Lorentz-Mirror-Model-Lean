import LorentzMirror.Affine.KineticLongJumpPower
import LorentzMirror.Moments.JumpReportScale

open Filter Set
open scoped Classical Topology ENNReal

namespace LorentzMirror.Affine

open Moments Retention.ClippedProbeScale

/-- The physical slice and mark caps leave enough room for the frozen
fixed-dart decoder at the same least-odd logarithmic kinetic scale. -/
theorem fullBox_decoder_parameters_eventually {d : ℕ} (hd : 0 < d) (b : ℕ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let B := box p
      let K := ⌊p^(1/20 : ℝ)*(B : ℝ)⌋₊
      let M := ⌊2*p*(B : ℝ)⌋₊
      let N := B/(12*d)
      let c := (flagLowerMass d p).toReal * B / (48*d)
      6 ≤ B ∧ 2*d*N + (2*(M+1))*K ≤ B/3+1 ∧ 0 < c ∧
        c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal*N ∧
        logDensity p ^ 4 / (48*d*Fintype.card (Matching d)) ≤ c := by
  let D := Fintype.card (Matching d)
  have hD : 0 < D := Fintype.card_pos
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  let a : ℝ := 48*d*D
  let entropy := Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ)
  let H₀ := max (max 6 (24*d : ℝ)) (max 1 (a*entropy))
  have hp1 : ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
  have powlim : Tendsto (fun p : ℝ => p^(1/40 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_rpow_const (show 0 ≤ (1/40 : ℝ) by norm_num)).continuousAt (x := 0)
    simpa only [Real.zero_rpow (by norm_num : (1/40 : ℝ) ≠ 0)] using h.mono_left nhdsWithin_le_nhds
  filter_upwards [hp1, self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    logDensity_tendsto.eventually_ge_atTop H₀,
    eventually_log_rpow_le 4 (by norm_num : (0 : ℝ) < 1/40),
    powlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/84))] with p hp1 hp hH hlog hp40
  have hp0 : 0 < p := hp
  let B := box p
  let K := ⌊p^(1/20 : ℝ)*(B : ℝ)⌋₊
  let M := ⌊2*p*(B : ℝ)⌋₊
  have hH1 : 1 ≤ logDensity p := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hH4 : logDensity p ≤ logDensity p ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hH1 (show 1 ≤ 4 by decide)
  have hmul := box_mul_bounds hp0
  have hB1 : (logDensity p)^4 ≤ (B : ℝ) := by
    exact hmul.1.trans (mul_le_of_le_one_left (by positivity) hp1)
  have hB6 : 6 ≤ B := by
    exact_mod_cast (le_max_left (6 : ℝ) (24*d)).trans
      ((le_max_left _ _).trans (hH.trans (hH4.trans hB1)))
  have hB24 : 24*d ≤ B := by
    exact_mod_cast (le_max_right (6 : ℝ) (24*d)).trans
      ((le_max_left _ _).trans (hH.trans (hH4.trans hB1)))
  have hmass : (flagLowerMass d p).toReal = p / D := by
    rw [flagLowerMass, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by unfold density; positivity),
      ENNReal.toReal_inv, ENNReal.toReal_natCast, density, max_eq_right hp0.le, min_eq_right hp1,
      div_eq_mul_inv]
  have hcrit : logDensity p^4 / a ≤ (flagLowerMass d p).toReal * B / (48*d) := by
    rw [hmass]
    have h := div_le_div_of_nonneg_right hmul.1 (show 0 ≤ a by dsimp [a]; positivity)
    refine h.trans_eq ?_
    dsimp [a,B]
    field_simp
  have hentropy : entropy ≤ (flagLowerMass d p).toReal * B / (48*d) := by
    refine ((le_div_iff₀ (show 0 < a by dsimp [a]; positivity)).mpr ?_).trans hcrit
    exact ((mul_comm _ _).le.trans ((le_max_right _ _).trans ((le_max_right _ _).trans hH))).trans hH4
  have hM : ((M+1 : ℕ) : ℝ) ≤ 7*logDensity p^4 := by
    have hf := Nat.floor_le (show 0 ≤ 2*p*(B : ℝ) by positivity)
    have h := one_le_pow₀ hH1 (n := 4)
    push_cast
    linarith only [hf,hmul.2,h,hp1]
  have hK : (K : ℝ) ≤ p^(1/20 : ℝ)*(B : ℝ) := Nat.floor_le (by positivity)
  have hlog' : logDensity p^4 ≤ p^(-1/40 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast] at hlog
    simpa only [logDensity,abs_of_nonpos (Real.log_nonpos hp0.le hp1), neg_div] using hlog
  have hproduct : 84 * logDensity p^4 * p^(1/20 : ℝ) ≤ 1 := by
    calc
      _ ≤ 84 * p^(-1/40 : ℝ) * p^(1/20 : ℝ) := by gcongr
      _ = 84 * p^(1/40 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hp0]
        norm_num
      _ ≤ 1 := by linarith
  have hloss : 12*(M+1)*K ≤ B := by
    have hh : (12 : ℝ)*(M+1)*K ≤ B := calc
      _ ≤ 12*(7*logDensity p^4)*(p^(1/20 : ℝ)*(B : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_add,Nat.cast_one] using hM) (by norm_num)) hK (by positivity) (by positivity)
      _ = (84*logDensity p^4*p^(1/20 : ℝ))*B := by ring
      _ ≤ B := mul_le_of_le_one_left (by positivity) hproduct
    exact_mod_cast hh
  have h := jumpReport_parameters (b := b) hd hB24 hloss p (by rw [hmass]; positivity) hentropy
  exact ⟨hB6,h.1,h.2.1,h.2.2,hcrit⟩

end LorentzMirror.Affine
