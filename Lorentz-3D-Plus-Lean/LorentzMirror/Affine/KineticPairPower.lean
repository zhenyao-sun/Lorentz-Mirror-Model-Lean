import LorentzMirror.Affine.KineticRetainedPair

open Filter
open scoped Topology

namespace LorentzMirror.Affine.Raw

open Retention.ClippedProbeScale

/-- The deterministic face-size factor grows only polynomially in the
logarithmic exploration depth. The exponential multiplier is solely
the common-label multiplicity from the two physical windows. -/
theorem eventually_kineticPair_power (d : ℕ) {c cA cM γ : ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ cA) (hM : 0 ≤ cM)
    (hγ : γ < 2 - c * Real.log ((2*(d : ℝ)+1)^2)) :
    let Q := 2*(d : ℝ)^2*9^d
    let C := (16*Q+64*(2*d : ℕ)*cA*Q+32*cM*Q^2)*9^5
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let K := depth c p
      let ℓ := kineticFaceFactor d K
      (((2*d+1)^K : ℕ) : ℝ)^2 *
        ((16*ℓ+64*(2*d : ℕ)*cA*ℓ+32*cM*ℓ^2)*(3*(p*(box p : ℝ)))^5*p^2) ≤ C*p^γ := by
  intro Q C
  let D := (2*(d : ℝ)+1)^2
  have hD : 1 ≤ D := by
    dsimp [D]
    have hd : 0 ≤ (d : ℝ) := by positivity
    nlinarith
  have hP : ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
  filter_upwards [eventually_exploration_power (c := c) (C := D)
      (r := ((2*d+20 : ℕ) : ℝ)) hc hD hγ, logDensity_tendsto.eventually_ge_atTop 1,
      hP, self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with p hpow hH hp1 hp0
  intro K ℓ
  have hp : 0 < p := hp0
  let H := logDensity p
  have hH0 : 0 ≤ H := by linarith [hH]
  have hd : (K : ℝ) ≤ H := by
    have h := Nat.floor_le (a := c*H) (mul_nonneg hc hH0)
    exact h.trans (mul_le_of_le_one_left hH0 hc1)
  have hℓ : ℓ ≤ Q*H^d := by
    have hh : (2*((K : ℝ)+3)+1) ≤ 9*H := by linarith
    dsimp [ℓ,kineticFaceFactor,Q]
    push_cast
    calc
      _ ≤ 2*(d : ℝ)^2*(9*H)^d := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have hq : 3*(p*(box p : ℝ)) ≤ 9*H^4 := by
    have h := (box_mul_bounds hp).2
    have h₄ : 1 ≤ H^4 := one_le_pow₀ hH
    change p * (box p : ℝ) ≤ H^4 + 2*p at h
    linarith
  have hHH : H^d ≤ H^(2*d) := pow_le_pow_right₀ hH (by omega)
  have hbudget :
      (16*ℓ+64*(2*d : ℕ)*cA*ℓ+32*cM*ℓ^2)*(3*(p*(box p : ℝ)))^5 ≤
        C*H^(2*d+20) := by
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hℓ₀ : 0 ≤ ℓ := by dsimp [ℓ,kineticFaceFactor]; positivity
    have hlin := hℓ.trans (mul_le_mul_of_nonneg_left hHH hQ)
    have hs : ℓ^2 ≤ Q^2*H^(2*d) := by
      calc
        _ ≤ (Q*H^d)^2 := by gcongr
        _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm d 2]
    calc
      _ ≤ (16*(Q*H^(2*d))+64*(2*d : ℕ)*cA*(Q*H^(2*d))+
          32*cM*(Q^2*H^(2*d)))*(9*H^4)^5 := by gcongr
      _ = _ := by
        dsimp only [C]
        rw [pow_add, mul_pow, ← pow_mul]
        ring
  have he : (((2*d+1)^K : ℕ) : ℝ)^2 = D^K := by
    push_cast
    dsimp only [D]
    rw [← pow_mul, Nat.mul_comm K 2, pow_mul]
  have habs : |Real.log p| = H := abs_of_nonpos (Real.log_nonpos hp.le hp1)
  rw [habs, Real.rpow_natCast, Real.rpow_ofNat] at hpow
  rw [he]
  calc
    _ ≤ D^K*((C*H^(2*d+20))*p^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbudget (sq_nonneg _)) (by positivity)
    _ = C*(D^K*H^(2*d+20)*p^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by dsimp [C,Q]; positivity)

end LorentzMirror.Affine.Raw
