import LorentzMirror.Escape.RootLate.RetainedSeedSurvival

open Filter
open scoped Topology

namespace LorentzMirror.Escape.RootLate

open Retention

private theorem logTwo_gt_half : (1/2 : ℝ) < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
  rw [Real.log_inv] at h
  linarith

private theorem eventual_logPolynomial (k : ℕ) :
    Tendsto (fun p : ℝ => (-Real.log p)^k*p) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun p : ℝ => -Real.log p) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  apply ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hlog).congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  change 0 < p at hp
  change (-Real.log p)^k * Real.exp (- -Real.log p) = _
  rw [neg_neg,Real.exp_log hp]

/-- At the root scales, the entire retained-seed continuation coefficient
is uniformly at most one half, including all four fresh unsafe costs. -/
theorem longSeed_coefficient_eventually_half (d : ℕ) (S K : ℝ) (hS : 0 ≤ S) (hK : 0 ≤ K) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, let H := -Real.log p
    let n := ⌈H^14/p⌉₊
    let turns := ⌈2*p*n⌉₊
    ∀ B U repeatCap : ℕ, H^4 ≤ p*B → p*B ≤ 2*H^4 →
      (U:ℝ) ≤ K*H^16 → (repeatCap:ℝ) ≤ K*H^32 →
      (1/2:ℝ)^⌊H⌋₊ * (Real.sqrt (S*(2*d)) * 2^d * H^(4*d)) +
        ((n:ℝ)+1)*(1-p/2)^(B/4+1)+(1+p)^n/(2:ℝ)^(turns+1) +
        6*((turns:ℝ)+1)*(U:ℝ)*p+2*p*repeatCap+
        n*((2*d)*B^(d-1)*Fintype.card (Port d) : ℕ)*S*p^(d+1) ≤ 1/2 := by
  let b := 2*Real.log 2-1
  have hb : 0 < b := by dsimp [b]; linarith [logTwo_gt_half]
  have hlog : Tendsto (fun p : ℝ => -Real.log p) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hpow32 := (eventual_logPolynomial 32).const_mul (2*K)
  have hpow30 := (eventual_logPolynomial 30).const_mul (36*K)
  let A : ℝ := 2*((2*d : ℕ):ℝ)*2^(d-1)*Fintype.card (Port d)*S
  have hpowhit := (eventual_logPolynomial (14+4*(d-1))).const_mul A
  have hpow14 := (eventual_logPolynomial 14).const_mul 2
  have hpzero : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hhalf := (log_block_error_tends_zero (4*d)).const_mul (Real.sqrt (S*(2*d))*2^d)
  have hevt : ∀ᶠ p : ℝ in 𝓝[>] 0,
      (Real.sqrt (S*(2*d))*2^d)*((1/2:ℝ)^⌊-Real.log p⌋₊*(-Real.log p)^(4*d)) +
      2*((-Real.log p)^14*p)+p+p+36*K*((-Real.log p)^30*p)+
        2*K*((-Real.log p)^32*p)+A*((-Real.log p)^(14+4*(d-1))*p) < 1/2 := by
    have ht := (((((hhalf.add hpow14).add hpzero).add hpzero).add hpow30).add hpow32).add hpowhit
    simp only [mul_zero,add_zero] at ht
    exact ht.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    hlog.eventually (eventually_ge_atTop (16:ℝ)),
    hlog.eventually (eventually_ge_atTop b⁻¹),hevt] with p hp hp1 hH hHb hevt
  change 0 < p at hp
  intro H n turns B U repeatCap hB hB' hU hRep
  have hH1 : 1 ≤ H := by linarith
  have hone : 1 ≤ H^14 := one_le_pow₀ hH1
  have hp1' : p ≤ 1 := hp1.2.le
  have hnlo : H^14 ≤ p*n := by
    have h := mul_le_mul_of_nonneg_left (Nat.le_ceil (H^14/p)) hp.le
    rwa [mul_div_cancel₀ _ hp.ne'] at h
  have hnhi : p*n ≤ 2*H^14 := by
    have h := mul_le_mul_of_nonneg_left
      (Nat.ceil_lt_add_one (show 0 ≤ H^14/p by positivity)).le hp.le
    rw [mul_add,mul_div_cancel₀ _ hp.ne',mul_one] at h
    linarith
  have hn' : (n:ℝ) ≤ 2*H^14/p := (le_div_iff₀ hp).mpr (by simpa [mul_comm] using hnhi)
  have htw : (turns:ℝ)+1 ≤ 6*H^14 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2*p*(n:ℝ) by positivity)
    linarith
  have hlogp : Real.exp (-H) = p := by dsimp [H]; rw [neg_neg,Real.exp_log hp]
  have hlogp' : Real.exp H = 1/p := by
    dsimp [H]
    rw [Real.exp_neg,Real.exp_log hp,one_div]
  have hlong : ((n:ℝ)+1)*(1-p/2)^(B/4+1) ≤ 2*(H^14*p)+p := by
    have hc0 : (B:ℝ) ≤ 4*((B/4+1 : ℕ):ℝ) := by exact_mod_cast (show B ≤ 4*(B/4+1) by omega)
    have hc : H^4 ≤ 4*(p*((B/4+1 : ℕ):ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hc0 hp.le
      linarith
    have hh4 : 16*H ≤ H^4 := by
      have h := mul_le_mul_of_nonneg_left (show (16:ℝ) ≤ H^3 by
        exact (show (16:ℝ) ≤ 16^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hH 3))
        (show 0 ≤ H by positivity)
      simpa [pow_succ',mul_assoc,mul_comm,mul_left_comm] using h
    have he : (1-p/2)^(B/4+1) ≤ p^2 := calc
      _ ≤ Real.exp (-(p/2))^(B/4+1) :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg (p/2)) _
      _ ≤ Real.exp (-H)^2 := by
        rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        push_cast at hc ⊢
        nlinarith only [hc,hh4]
      _ = _ := by rw [hlogp]
    have h := mul_le_mul (add_le_add hn' (le_refl (1:ℝ))) he (pow_nonneg (by linarith) _) (by positivity)
    calc
      _ ≤ (2*H^14/p+1)*p^2 := h
      _ ≤ _ := by
        have hp2 : p^2 ≤ p := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hp1')]
        rw [add_mul,one_mul,div_mul_eq_mul_div]
        have heq : 2*H^14*p^2/p = 2*(H^14*p) := by field_simp
        rw [heq]
        linarith
  have hturn : (1+p)^n/(2:ℝ)^(turns+1) ≤ p := by
    have hpow : (1+p)^n ≤ Real.exp (p*n) := by
      rw [Real.exp_mul,Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp p) _
    have hcount := Nat.le_ceil (2*p*(n:ℝ))
    have hbH : 1 ≤ b*H := by
      simpa only [mul_comm] using (inv_le_iff_one_le_mul₀ hb).mp hHb
    have hh : H ≤ b*(p*n) := by
      have h14 : H ≤ H^14 := by
        calc
          H = H^1 := by simp
          _ ≤ H^14 := pow_le_pow_right₀ hH1 (by decide)
      have ha : H ≤ b*H^14 := by
        have h := mul_le_mul_of_nonneg_left (show 1 ≤ b*H from hbH)
          (pow_nonneg (by positivity : 0 ≤ H) 13)
        have he : H ≤ H^13 := by
          calc
            H = H^1 := by simp
            _ ≤ H^13 := pow_le_pow_right₀ hH1 (by decide)
        exact he.trans (by simpa only [mul_one] using h.trans_eq (show H^13 * (b*H) = b*H^14 by ring))
      exact ha.trans (mul_le_mul_of_nonneg_left hnlo hb.le)
    apply (div_le_iff₀ (by positivity)).mpr
    refine hpow.trans ?_
    rw [← hlogp,show (2:ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)],
      ← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    have hh' := mul_le_mul_of_nonneg_right hcount (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    dsimp [b] at hh
    nlinarith
  have hblocked : 6*((turns:ℝ)+1)*(U:ℝ)*p ≤ 36*K*(H^30*p) := by
    have he := mul_le_mul (mul_le_mul_of_nonneg_left htw (by norm_num : (0:ℝ) ≤ 6)) hU
      (Nat.cast_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_right he hp.le).trans_eq (by ring)
  have hrepeat : 2*p*repeatCap ≤ 2*K*(H^32*p) :=
    (mul_le_mul_of_nonneg_left hRep (by positivity)).trans_eq (by ring)
  have hhit : n*((2*d)*B^(d-1)*Fintype.card (Port d) : ℕ)*S*p^(d+1) ≤
      A*(H^(14+4*(d-1))*p) := by
    have hBpow := pow_le_pow_left₀ (show 0 ≤ p*(B:ℝ) by positivity) hB' (d-1)
    have hn'pow : (n:ℝ)*p ≤ 2*H^14 := by simpa [mul_comm] using hnhi
    have he : (n:ℝ)*p * (p*(B:ℝ))^(d-1) ≤ 2*H^14*(2*H^4)^(d-1) :=
      mul_le_mul hn'pow hBpow (by positivity) (by positivity)
    by_cases heD : d = 0
    · subst d
      simp [A]
    · have hexp : d+1 = (d-1)+2 := by omega
      rw [hexp,pow_add,pow_two]
      push_cast
      calc
        _ = ((n:ℝ)*p * (p*(B:ℝ))^(d-1))*((2*(d:ℝ))*Fintype.card (Port d)*S*p) := by rw [mul_pow]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (by
          dsimp [A]; push_cast; rw [mul_pow,pow_add,pow_mul]; ring)
  have hf : (1/2:ℝ)^⌊H⌋₊ * (Real.sqrt (S*(2*d)) * 2^d * H^(4*d)) =
      (Real.sqrt (S*(2*d))*2^d)*((1/2:ℝ)^⌊H⌋₊*H^(4*d)) := by ring
  change _ < 1/2 at hevt
  rw [hf]
  linarith only [hlong,hturn,hblocked,hrepeat,hhit,hevt]

end LorentzMirror.Escape.RootLate
