import LorentzMirror.Affine.FullBoxKineticParameters
import LorentzMirror.Affine.FullBoxReportMoments

open Filter Set
open scoped Classical Topology

namespace LorentzMirror.Affine

open Retention.ClippedProbeScale

noncomputable section

/-- Polynomial window volume and depth factors are absorbed by the
physical logarithmic exponential, even before the long branch sum. -/
theorem kinetic_polynomial_tail_power (a h : ℕ) (γ σ : ℝ) (hσ : 0 < σ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      (box p : ℝ)^a * (logDensity p)^h * Real.exp (-σ * logDensity p^4) ≤
        (3 : ℝ)^a * p^γ := by
  have hP : ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
  filter_upwards [hP, self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    logDensity_tendsto.eventually_ge_atTop (max 1 ((γ+a+1)/σ)),
    eventually_log_rpow_le ((4*a+h : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1)] with p hp1 hp hH hlog
  have hp0 : 0 < p := hp
  let H := logDensity p
  have hH1 : 1 ≤ H := (le_max_left _ _).trans hH
  have hn : 0 ≤ H := by linarith
  have hbox : p*(box p : ℝ) ≤ 3*H^4 := by
    have h := (box_mul_bounds hp0).2
    change p*(box p : ℝ) ≤ H^4+2*p at h
    linarith [one_le_pow₀ hH1 (n := 4)]
  have hba : (box p : ℝ)^a ≤ (3 : ℝ)^a * H^(4*a) * p^(-(a : ℝ)) := by
    have hb' := (le_div_iff₀ hp0).mpr (by simpa [mul_comm] using hbox)
    calc
      _ ≤ ((3*H^4)/p)^a := pow_le_pow_left₀ (by positivity) hb' _
      _ = _ := by
        rw [div_pow,mul_pow,← pow_mul,Real.rpow_neg hp0.le,Real.rpow_natCast,div_eq_mul_inv]
  have hl : H^(4*a+h) ≤ p^(-1 : ℝ) := by
    rw [abs_of_nonpos (Real.log_nonpos hp0.le hp1),Real.rpow_natCast] at hlog
    exact hlog
  have ht : Real.exp (-σ*H^4) ≤ p^(γ+a+1) := by
    have hh : γ+a+1 ≤ H*σ := (div_le_iff₀ hσ).mp ((le_max_right _ _).trans hH)
    have hh3 : H ≤ H^3 := by simpa only [pow_one] using pow_le_pow_right₀ hH1 (show 1 ≤ 3 by decide)
    rw [Real.rpow_def_of_pos hp0]
    apply Real.exp_le_exp.mpr
    rw [show Real.log p = -H by simp [H,logDensity]]
    nlinarith only [mul_le_mul_of_nonneg_right hh hn, mul_le_mul_of_nonneg_right hh3 (mul_nonneg hσ.le hn)]
  calc
    _ ≤ (((3 : ℝ)^a * H^(4*a) * p^(-(a : ℝ))) * H^h) * Real.exp (-σ*H^4) := by gcongr
    _ = (3 : ℝ)^a * p^(-(a : ℝ)) * H^(4*a+h) * Real.exp (-σ*H^4) := by rw [pow_add]; ring
    _ ≤ (3 : ℝ)^a * p^(-(a : ℝ)) * p^(-1 : ℝ) * p^(γ+a+1) := by gcongr
    _ = _ := by
      rw [mul_assoc, mul_assoc, ← Real.rpow_add hp0, ← Real.rpow_add hp0]
      ring_nf

/-- The actual branching tail is summable with the polynomial factor
used in the local face integration. It is enough that both decay
parameters are at least the stated logarithmic rate. -/
theorem kinetic_branching_series_eventually (b m : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ c κ : ℝ,
      σ*logDensity p^4 ≤ c → σ*logDensity p^4 ≤ κ →
      (b : ℝ)^m * Real.exp (-min c κ) ≤ 1/2 := by
  have hlim : Tendsto (fun p : ℝ => (b : ℝ)^m * p) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using h.const_mul ((b : ℝ)^m)
  filter_upwards [kinetic_polynomial_tail_power 0 0 1 σ hσ,
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with p hp hsmall c κ hc hκ
  simp only [pow_zero, one_mul, Real.rpow_one] at hp
  have ht := Real.exp_le_exp.mpr (neg_le_neg (le_min hc hκ))
  rw [neg_mul] at hp
  exact (mul_le_mul_of_nonneg_left (ht.trans hp) (by positivity)).trans hsmall.le

/-- At the kinetic scale the long-increment contribution has an
arbitrary power of slack, even divided by the bulk intensity p. -/
theorem kinetic_normalized_long_budget_eventually (d b r : ℕ) (γ σ : ℝ)
    (hσ : 0 < σ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let A : ℝ := 4 + (2*3^d : ℕ)*2
      let C := 2*b*box p
      let q := Real.exp (-σ * logDensity p^4)
      (2*p)^r * (4*(d : ℝ) * (((C*b : ℕ) : ℝ)^r * (2*A*(b : ℝ)^r*q^2))) / p ≤
        ((2 : ℝ)^r * (4*d) * (2*A*(b : ℝ)^r) * (3*(2*b*b : ℝ))^r) * p^γ := by
  filter_upwards [kinetic_long_moment_factor_eventually (2*b*b) r (γ+1) (2*σ) (by positivity),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with p h hp
  intro A C q
  have hp0 : 0 < p := hp
  have he : q^2 = Real.exp (-(2*σ)*logDensity p^4) := by
    dsimp [q]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hm : C*b = (2*b*b)*box p := by dsimp [C]; ring
  let F : ℝ := 2^r * (4*d) * (2*A*(b : ℝ)^r)
  have hF : 0 ≤ F := by dsimp [F,A]; positivity
  rw [he,hm]
  calc
    _ = F * ((p * (((2*b*b)*box p : ℕ) : ℝ))^r *
        Real.exp (-(2*σ)*logDensity p^4)) / p := by
      dsimp only [F]
      rw [mul_pow,mul_pow]
      ring
    _ ≤ F * ((3*((2*b*b : ℕ) : ℝ))^r*p^(γ+1)) / p :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hF) hp0.le
    _ = _ := by
      rw [Real.rpow_add hp0,Real.rpow_one]
      push_cast
      field_simp [ne_of_gt hp0]
      ring

/-- The same exponential absorbs the deterministic inspection-window
factor in a fourth face score. The prefactor with no rare jump stays
explicit at the kinetic length and logarithmic depth. -/
theorem kinetic_face_window_tail_eventually (d b r : ℕ) (c σ : ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hσ : 0 < σ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let A : ℝ := 4 + (2*3^d : ℕ)*2
      let C := 2*b*box p
      let K := depth c p
      let F := ((2*d : ℕ) : ℝ) * (7*((K+1 : ℕ) : ℝ)*(C : ℝ))^d
      let q := Real.exp (-σ * logDensity p^4)
      2*(F*A)*(b : ℝ)^r*((b : ℝ)^d*q)^2 ≤ 1 := by
  let A : ℝ := 4 + (2*3^d : ℕ)*2
  let J : ℝ := 2 * (((2*d : ℕ) : ℝ)*(28*(b : ℝ))^d*A) * (b : ℝ)^r * ((b : ℝ)^d)^2
  have hJ : 0 ≤ J := by dsimp [J,A]; positivity
  have hh : ∀ᶠ p : ℝ in 𝓝[>] 0, J*3^d*p ≤ 1 := by
    have h : Tendsto (fun p : ℝ => J*3^d*p) (𝓝[>] 0) (𝓝 (J*3^d*0)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (J*3^d)
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hp => hp.le
  filter_upwards [kinetic_polynomial_tail_power d d 1 (2*σ) (by positivity),
    logDensity_tendsto.eventually_ge_atTop 1, hh] with p hpow hH hsmall
  intro A' C K F q
  have hH0 : 0 ≤ logDensity p := by linarith
  have hK : (K : ℝ) ≤ logDensity p :=
    (Nat.floor_le (a := c*logDensity p) (mul_nonneg hc hH0)).trans (mul_le_of_le_one_left hH0 hc1)
  have hF : F ≤ ((2*d : ℕ) : ℝ) * (28*(b : ℝ))^d * (box p : ℝ)^d * (logDensity p)^d := by
    have hK' : ((K+1 : ℕ) : ℝ) ≤ 2*logDensity p := by push_cast; linarith
    calc
      _ ≤ ((2*d : ℕ) : ℝ) * (7*(2*logDensity p)*(C : ℝ))^d := by dsimp [F]; gcongr
      _ = _ := by
        dsimp only [C]
        push_cast
        rw [show 7*(2*logDensity p)*(2*(b : ℝ)*box p) = (28*(b : ℝ))*box p*logDensity p by ring,
          mul_pow,mul_pow]
        ring
  have he : q^2 = Real.exp (-(2*σ)*logDensity p^4) := by
    dsimp [q]
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ J*((box p : ℝ)^d * (logDensity p)^d * Real.exp (-(2*σ)*logDensity p^4)) := by
      rw [mul_pow,he]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF (by dsimp [A']; positivity))
          (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ (b : ℝ)^r)) (by positivity)).trans_eq ?_
      dsimp [J,A,A']
      ring
    _ ≤ J*((3 : ℝ)^d*p^1) := mul_le_mul_of_nonneg_left hpow hJ
    _ ≤ 1 := by rw [Real.rpow_one,← mul_assoc]; exact hsmall

end
end LorentzMirror.Affine
