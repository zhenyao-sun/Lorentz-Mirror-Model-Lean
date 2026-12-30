import LorentzMirror.Affine.FullBoxKineticErrors
import LorentzMirror.Affine.FaceIdealMoments

open Filter Set
open scoped Classical Topology

namespace LorentzMirror.Affine.Raw

open Retention.ClippedProbeScale

/-- The witness with exponent (d+2) absorbs the physical inspection
volume in the per-face fourth moment, in every target dimension. -/
theorem strongFaceMomentScale_eventually (d b : ℕ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let A : ℝ := 4+(2*3^d : ℕ)*2
      let B := box p
      let K := Affine.depth c p
      let C := 2*b*B
      let F := ((2*d : ℕ) : ℝ)*(7*((K+1 : ℕ) : ℝ)*(C : ℝ))^d
      2*(F*A)*(b : ℝ)^4*((b : ℝ)^d*p^(d+2))^2 ≤ 1 := by
  let D : ℝ := ((2*d : ℕ) : ℝ)
  let A : ℝ := 4+(2*3^d : ℕ)*2
  let F₀ : ℝ := D*(84*(b : ℝ))^d
  let T : ℝ := 2*(F₀*A)*(b : ℝ)^4*((b : ℝ)^d)^2
  have hT : 0 ≤ T := by dsimp [T,F₀,D,A]; positivity
  have hsmall : ∀ᶠ p : ℝ in 𝓝[>] 0, T*p ≤ 1 := by
    have h := (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul T
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ hp => hp.le
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),logDensity_tendsto.eventually_ge_atTop 1,
    eventually_log_rpow_le ((5*d : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1),hsmall]
    with p hp hp1 hH hpow hs
  intro A' B K C F
  have hp0 : 0 < p := hp
  let H := logDensity p
  have hH4 : 1 ≤ H^4 := one_le_pow₀ hH
  have hH0 : 0 ≤ H := by linarith
  have hK : (K : ℝ) ≤ H := (Nat.floor_le (a := c*H) (mul_nonneg hc hH0)).trans
    (mul_le_of_le_one_left hH0 hc1)
  have hK' : ((K+1 : ℕ) : ℝ) ≤ 2*H := by push_cast; linarith
  have hB : (B : ℝ) ≤ 3*H^4/p := by
    apply (le_div_iff₀ hp0).mpr
    have hm := (box_mul_bounds hp0).2
    change p * (B : ℝ) ≤ H^4+2*p at hm
    linarith only [hm,hH4,hp1.2]
  have hF : F ≤ F₀*(H^(5*d)/p^d) := by
    push_cast at hK'
    have hpre : F ≤ D*(7*(2*H)*(2*(b : ℝ)*(3*H^4/p)))^d := by
      dsimp only [F,D,C]
      push_cast
      gcongr
    refine hpre.trans_eq ?_
    rw [show 7*(2*H)*(2*(b : ℝ)*(3*H^4/p)) = (84*(b : ℝ))*(H^5/p) by ring,
      mul_pow,div_pow,← pow_mul]
    dsimp [F₀]
    ring
  have hl : H^(5*d) ≤ p⁻¹ := by
    have habs : |Real.log p| = H := abs_of_nonpos (Real.log_nonpos hp0.le hp1.2.le)
    simpa only [habs,Real.rpow_natCast,Real.rpow_neg hp0.le,Real.rpow_one] using hpow
  calc
    _ ≤ 2*((F₀*(H^(5*d)/p^d))*A)*(b : ℝ)^4*((b : ℝ)^d*p^(d+2))^2 := by
      dsimp only [A']
      gcongr
    _ = T*(H^(5*d)*p^(d+4)) := by
      dsimp only [T]
      rw [mul_pow]
      field_simp
      ring
    _ ≤ T*(p⁻¹*p^(d+4)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hl (by positivity)) hT
    _ = T*p^(d+3) := by
      rw [show d+4 = d+3+1 by omega,pow_succ]
      field_simp
    _ ≤ T*p := mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_of_le_one hp0.le hp1.2.le (show 1 ≤ d+3 by omega)) hT
    _ ≤ 1 := hs

private theorem idealFaceMean_abs_le {d : ℕ} (hd : 2 ≤ d) (p : unitInterval)
    (axis a : Fin d) (k : ℕ) : |idealFaceMean p axis a k| ≤ 1+k := by
  unfold idealFaceMean
  split
  · have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    let u : ℝ := 1/(2*(d : ℝ)-1)
    have hu₀ : 0 ≤ u := by dsimp [u]; exact div_nonneg (by norm_num) (by linarith)
    have hu₁ : u ≤ 1 := by
      dsimp [u]
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hlow : 0 ≤ 1-(p : ℝ)/2 + ∑ j ∈ Finset.range k, u^(j+1) :=
      add_nonneg (by linarith [p.property.2]) (Finset.sum_nonneg fun _ _ => by positivity)
    rw [abs_of_nonneg hlow]
    have hsum : (∑ j ∈ Finset.range k, u^(j+1)) ≤ (k : ℝ) := by
      have h := Finset.sum_le_sum (s := Finset.range k)
        (fun j _ => pow_le_one₀ hu₀ hu₁ : ∀ j : ℕ, j ∈ Finset.range k → u^(j+1) ≤ (1 : ℝ))
      simpa using h
    linarith [p.property.1]
  · simp; positivity

/-- Uniform polynomial envelope for the centered fourth-moment
constant used in the physical weighted face comparison. -/
theorem strongFaceFourth_log_eventually (d b : ℕ) (hd : 2 ≤ d) (c : ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    let T := 8 * (2*(18*(b : ℝ)^2)^4 + 16*(d : ℝ))
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ (q : unitInterval) (axis : Fin d), (q : ℝ) = p →
      let A : ℝ := 4 + (2*3^d : ℕ)*2
      let C := 2*b*box p
      let K := Affine.depth c p
      let F := ((2*d : ℕ) : ℝ)*(7*((K+1 : ℕ) : ℝ)*(C : ℝ))^d
      let J := 8*(((2*(K : ℝ)+1)*p*(C*b : ℕ))^4 *
        (1+2*(F*A)*(b : ℝ)^4*((b : ℝ)^d*p^(d+2))^2) +
        ∑ a : Fin d, (idealFaceMean q axis a K)^4)
      J ≤ T*logDensity p^20 := by
  intro T
  filter_upwards [strongFaceMomentScale_eventually d b c hc hc1,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ)),Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    logDensity_tendsto.eventually_ge_atTop 1] with p hφ hp hp1 hH
  intro q axis hq A C K F J
  have hp0 : 0 < p := hp
  let H := logDensity p
  have hH4 : 1 ≤ H^4 := one_le_pow₀ hH
  have hK : (K : ℝ) ≤ H :=
    (Nat.floor_le (a := c*H) (show 0 ≤ c*H by positivity)).trans
      (mul_le_of_le_one_left (by linarith : 0 ≤ H) hc1)
  have hlen : p*(box p : ℝ) ≤ 3*H^4 := by linarith only [(box_mul_bounds hp0).2,hH4,hp1.2]
  have hn : (2*(K : ℝ)+1)*p*(C*b : ℕ) ≤ (18*(b : ℝ)^2)*H^5 := by
    have h := mul_le_mul (show 2*(K : ℝ)+1 ≤ 3*H by linarith) hlen
      (by positivity : 0 ≤ p*(box p : ℝ)) (by linarith : 0 ≤ 3*H)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, C] using
      (show (2*(K : ℝ)+1)*p*(2*(b : ℝ)*box p*b) ≤ _ from by
        calc
          _ = (2*(b : ℝ)^2)*((2*(K : ℝ)+1)*(p*(box p : ℝ))) := by ring
          _ ≤ (2*(b : ℝ)^2)*(3*H*(3*H^4)) := mul_le_mul_of_nonneg_left h (by positivity)
          _ = _ := by ring)
  have hsum : (∑ a : Fin d, (idealFaceMean q axis a K)^4) ≤ (16*(d : ℝ))*H^20 := by
    have hterm (a : Fin d) : (idealFaceMean q axis a K)^4 ≤ 16*H^20 := by
      have h₁ := pow_le_pow_left₀ (abs_nonneg _) ((idealFaceMean_abs_le hd q axis a K).trans
        (show 1+(K : ℝ) ≤ 2*H by linarith)) 4
      have h₂ : (2*H)^4 = 16*H^4 := by ring
      have ha : |idealFaceMean q axis a K|^(4 : ℕ) = (idealFaceMean q axis a K)^4 := by
        rw [show (4 : ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]
      rw [ha,h₂] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by decide)) (by norm_num))
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (16 : ℝ),mul_assoc] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun a _ => hterm a))
  have hrare : 1+2*(F*A)*(b : ℝ)^4*((b : ℝ)^d*p^(d+2))^2 ≤ 2 := by linarith only [hφ]
  have h₀ := mul_le_mul (pow_le_pow_left₀ (show 0 ≤ (2*(K : ℝ)+1)*p*(C*b : ℕ) by positivity) hn 4)
    hrare (by positivity) (by positivity)
  change 8*(_ + _) ≤ T*H^20
  refine (mul_le_mul_of_nonneg_left (add_le_add h₀ hsum) (by norm_num)).trans_eq ?_
  dsimp [T]
  rw [mul_pow,← pow_mul]
  ring

end LorentzMirror.Affine.Raw
