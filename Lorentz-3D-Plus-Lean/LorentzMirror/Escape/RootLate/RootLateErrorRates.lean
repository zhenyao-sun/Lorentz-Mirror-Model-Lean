import LorentzMirror.Escape.RootLate.ExactFixedExteriorLateRoot

open Filter
open scoped Topology ENNReal

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

private theorem rootLog_tendsto : Tendsto (fun p : ℝ => -Real.log p) (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

private theorem rootLog_pow_mul_tendsto (k : ℕ) :
    Tendsto (fun p : ℝ => (-Real.log p)^k*p) (𝓝[>] 0) (𝓝 0) := by
  apply ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp rootLog_tendsto).congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  change 0 < p at hp
  change _ * Real.exp (- -Real.log p) = _
  rw [neg_neg,Real.exp_log hp]

private theorem geometric_logSq_le_pow (q c : ℝ) (hq : q ∈ Set.Ioo 0 1) (hc : 0 < c) (m : ℕ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, q^⌊(-Real.log p)^2/c⌋₊ ≤ p^m := by
  let b := -Real.log q
  have hb : 0 < b := neg_pos.mpr (Real.log_neg hq.1 hq.2)
  filter_upwards [self_mem_nhdsWithin,rootLog_tendsto.eventually
    (eventually_ge_atTop (max 1 (c*((m:ℝ)+b)/b)))] with p hp hH
  let H := -Real.log p
  change 0 < p at hp
  have hH1 : 1 ≤ H := (le_max_left _ _).trans hH
  have hh : c*((m:ℝ)+b)/b ≤ H := (le_max_right _ _).trans hH
  have hh' := (div_le_iff₀ hb).mp hh
  have hh'' := mul_le_mul_of_nonneg_right hh' (show 0 ≤ H by linarith)
  have hex : ((m:ℝ)+b)*H ≤ b*(H^2/c) := by
    rw [show b*(H^2/c) = b*H^2/c by ring]
    apply (le_div_iff₀ hc).mpr
    nlinarith only [hh'']
  have hf := Nat.lt_floor_add_one (H^2/c)
  have hf' := mul_le_mul_of_nonneg_left hf.le hb.le
  have hmul := mul_le_mul_of_nonneg_left hH1 hb.le
  have hpow : (m:ℝ)*H ≤ b*(⌊H^2/c⌋₊:ℝ) := by linarith
  change q^⌊H^2/c⌋₊ ≤ p^m
  rw [← Real.exp_log hq.1,← Real.exp_log hp,← Real.exp_nat_mul,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [show Real.log q = -b by simp [b],show Real.log p = -H by simp [H]]
  linarith

private theorem rootMarkError_le_sq :
    ∀ᶠ p : ℝ in 𝓝[>] 0, (1+p)^rootLateHorizon p / (2:ℝ)^(rootLateMarkCap p+1) ≤ p^2 := by
  let b := 2*Real.log 2-1
  have hb : 0 < b := by
    have hh := Real.log_lt_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
    rw [Real.log_inv] at hh
    dsimp [b]
    linarith
  filter_upwards [self_mem_nhdsWithin,rootLog_tendsto.eventually (eventually_ge_atTop (max 1 (2/b)))]
    with p hp hH
  change 0 < p at hp
  let H := -Real.log p
  let M := rootLateHorizon p
  let V := rootLateMarkCap p
  have hH1 : 1 ≤ H := (le_max_left _ _).trans hH
  have hBH : 2 ≤ H*b := (div_le_iff₀ hb).mp ((le_max_right _ _).trans hH)
  have hH15 : H ≤ H^15 := by
    conv_lhs => rw [← pow_one H]
    exact pow_le_pow_right₀ hH1 (by decide)
  have hM : H^16 ≤ p*M := by
    have hh := mul_le_mul_of_nonneg_left (Nat.le_ceil (H^16/p)) hp.le
    rwa [mul_div_cancel₀ _ hp.ne'] at hh
  have hV : 2*p*(M:ℝ) ≤ V := Nat.le_ceil _
  have htarget : 2*H ≤ b*(p*M) := by
    have hh := mul_le_mul_of_nonneg_right hBH (show 0 ≤ H^15 by positivity)
    have hh' := mul_le_mul_of_nonneg_left hH15 (show (0:ℝ) ≤ 2 by norm_num)
    have he := mul_le_mul_of_nonneg_left hM hb.le
    rw [show H*b*H^15 = b*H^16 by ring] at hh
    linarith
  have hx : (1+p)^M ≤ Real.exp (p*M) := by
    rw [Real.exp_mul,Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp p) _
  change (1+p)^M/(2:ℝ)^(V+1) ≤ p^2
  apply (div_le_iff₀ (by positivity)).mpr
  refine hx.trans ?_
  rw [← Real.exp_log hp,← Real.exp_nat_mul,
    show (2:ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)],
    ← Real.exp_nat_mul,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_right hV (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  dsimp [b] at htarget
  rw [Real.exp_log hp,Nat.cast_add,Nat.cast_one]
  norm_num only [Nat.cast_ofNat]
  rw [show Real.log p = -H by simp [H]]
  nlinarith only [hh,htarget,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

private theorem rootHorizon_mul_and_rows (d : ℕ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ((rootLateHorizon p : ℝ)*p^2 ≤ 1) ∧
      ∀ B : ℕ, (-Real.log p)^4 ≤ p*B →
        (rootLateOpportunities d B p : ℝ) ≤
          ((5+25*(d:ℝ))*(5*d+1)*Fintype.card (Port d)+1)*(-Real.log p)^32 := by
  have htend := (rootLog_pow_mul_tendsto 16).const_mul (2:ℝ)
  simp only [mul_zero] at htend
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    rootLog_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    htend.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with p hp hp1 hH hsmall
  change 0 < p at hp
  let H := -Real.log p
  let M := rootLateHorizon p
  let V := rootLateMarkCap p
  have hH1 : 1 ≤ H := hH
  have hone : 1 ≤ H^16 := one_le_pow₀ hH1
  have hM : p*(M:ℝ) ≤ 2*H^16 := by
    have hh := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (show 0 ≤ H^16/p by positivity)).le hp.le
    rw [mul_add,mul_div_cancel₀ _ hp.ne',mul_one] at hh
    change p*(M:ℝ) ≤ H^16+p at hh
    linarith [hp1.2]
  have hV : (V:ℝ) ≤ 5*H^16 := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 2*p*(M:ℝ) by positivity)
    change (V:ℝ) < 2*p*(M:ℝ)+1 at hh
    linarith
  refine ⟨?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_right hM hp.le
    change 2*(H^16*p) < 1 at hsmall
    change (M:ℝ)*p^2 ≤ 1
    nlinarith only [hh,hsmall]
  intro B hB
  have hB1 : 1 ≤ p*B := (one_le_pow₀ hH1).trans hB
  have hrow0 : ((M/B:ℕ):ℝ) ≤ 2*H^16 := by
    have he : ((M/B:ℕ):ℝ)*(p*B) ≤ p*M := by
      have hc : (((M/B)*B:ℕ):ℝ) ≤ M := by exact_mod_cast Nat.div_mul_le_self M B
      push_cast at hc
      calc
        _ = p*(((M/B:ℕ):ℝ)*B) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hc hp.le
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hB1).trans (he.trans hM)
  have hU : (rootOpeningRows d B p : ℝ) ≤ (5+25*d)*H^16 := by
    unfold rootOpeningRows
    push_cast
    change ((M/B:ℕ):ℝ)+5*d*(V:ℝ)+3 ≤ _
    nlinarith only [hrow0,hone,mul_le_mul_of_nonneg_left hV (show 0 ≤ 5*(d:ℝ) by positivity)]
  have htag : (d:ℝ)*V+1 ≤ (5*d+1)*H^16 := by
    nlinarith only [hone,mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg d)]
  have hmul := mul_le_mul hU htag (by positivity : 0 ≤ (d:ℝ)*V+1)
    (by positivity : 0 ≤ (5+25*(d:ℝ))*H^16)
  have hmul' := mul_le_mul_of_nonneg_right hmul
    (show (0:ℝ) ≤ (Fintype.card (Port d):ℕ) by positivity)
  unfold rootLateOpportunities
  push_cast
  nlinarith only [hmul',one_le_pow₀ hH1 (n := 32)]

/-- At the exact cutoffs the mark cap and both geometric schedule
errors are each at most p². The two-hit contribution is bounded by a
dimension-dependent constant times p² times the 64th logarithmic power. -/
theorem rootLateFourErrors_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ B : ℕ, (-Real.log p)^4 ≤ p*B →
      rootLateFourErrors d B p ≤ ENNReal.ofReal (C*(-Real.log p)^64*p^2) := by
  let A : ℝ := (5+25*(d:ℝ))*(5*d+1)*Fintype.card (Port d)+1
  let q := 1-seedSuccessFloor d*(1-Real.exp (-1/2))
  let q' := 1-(seedSuccessFloor d/2)*(1-Real.exp (-1/2))
  have hC := seedSuccessFloor_bounds hd
  have hexp : Real.exp (-(1:ℝ)/2) ∈ Set.Ioo 0 1 :=
    ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hex : Real.exp (-1/2 : ℝ) ∈ Set.Ioo 0 1 := hexp
  have hq : q ∈ Set.Ioo 0 1 := by
    refine ⟨?_,sub_lt_self _ (mul_pos hC.1 (sub_pos.mpr hex.2))⟩
    dsimp [q]
    have he := mul_le_mul_of_nonneg_right hC.2 (sub_nonneg.mpr hex.2.le)
    linarith [hex.1]
  have hq' : q' ∈ Set.Ioo 0 1 := by
    refine ⟨?_,sub_lt_self _ (mul_pos (half_pos hC.1) (sub_pos.mpr hex.2))⟩
    dsimp [q']
    have he := mul_le_mul_of_nonneg_right (show seedSuccessFloor d/2 ≤ 1 by linarith [hC.2])
      (sub_nonneg.mpr hex.2.le)
    linarith [hex.1]
  refine ⟨3+A^2,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,rootLog_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    rootMarkError_le_sq, geometric_logSq_le_pow q (4*((2*d+4:ℕ):ℝ)) hq (by positivity) 4,
    geometric_logSq_le_pow q' 8 hq' (by norm_num) 2, rootHorizon_mul_and_rows d]
    with p hp hH hmark hshort hlong hcounts
  intro B hB
  change 0 < p at hp
  let H := -Real.log p
  let M := rootLateHorizon p
  let K := rootLateOpportunities d B p
  have hlog : Real.log (1/p) = H := by rw [one_div,Real.log_inv]
  have hS : q^rootLateShortBlocks d p ≤ p^4 := by
    simpa only [rootLateShortBlocks,hlog] using hshort
  have hD : q'^rootLateLongBlocks p ≤ p^2 := hlong
  have hM : (M:ℝ)*q^rootLateShortBlocks d p ≤ p^2 := by
    calc
      _ ≤ (M:ℝ)*p^4 := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = ((M:ℝ)*p^2)*p^2 := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hcounts.1 (sq_nonneg p)
  have hk : (K:ℝ) ≤ A*H^32 := hcounts.2 B hB
  have hk' : (K:ℝ)^2*p^2 ≤ A^2*H^64*p^2 := by
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ (K:ℝ)) hk 2) (sq_nonneg p)
    rwa [show (A*H^32)^2 = A^2*H^64 by ring] at hh
  have hR : (1+p)^M/(2:ℝ)^(rootLateMarkCap p+1) + q'^rootLateLongBlocks p +
      (M:ℝ)*q^rootLateShortBlocks d p + (K:ℝ)^2*p^2 ≤ (3+A^2)*H^64*p^2 := by
    have hsum := add_le_add (add_le_add (add_le_add hmark hD) hM) hk'
    have h1 : 1 ≤ H^64 := one_le_pow₀ hH
    have hmul := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 3*p^2 by positivity)
    exact hsum.trans (by nlinarith only [hmul])
  have hM' : 0 ≤ (M:ℝ) := by positivity
  have hK' : 0 ≤ (K:ℝ) := by positivity
  have hden : 0 < (2:ℝ)^(rootLateMarkCap p+1) := by positivity
  have hn : 0 ≤ (1+p)^M/(2:ℝ)^(rootLateMarkCap p+1) := by positivity
  have hd' : 0 ≤ q'^rootLateLongBlocks p := pow_nonneg hq'.1.le _
  have hs' : 0 ≤ (M:ℝ)*q^rootLateShortBlocks d p := mul_nonneg hM' (pow_nonneg hq.1.le _)
  have hk'' : 0 ≤ (K:ℝ)^2*p^2 := by positivity
  have hopen : 0 ≤ (1+p:ℝ) := by positivity
  have hTwo (n : ℕ) : ENNReal.ofReal ((2:ℝ)^n) = (2:ℝ≥0∞)^n := by
    rw [ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have ht := ENNReal.ofReal_le_ofReal hR
  rw [ENNReal.ofReal_add (add_nonneg (add_nonneg hn hd') hs') hk'',
    ENNReal.ofReal_add (add_nonneg hn hd') hs',ENNReal.ofReal_add hn hd',
    ENNReal.ofReal_div_of_pos hden,ENNReal.ofReal_pow hopen,
    ENNReal.ofReal_add zero_le_one hp.le,ENNReal.ofReal_one,hTwo,
    ENNReal.ofReal_pow hq'.1.le,ENNReal.ofReal_mul hM',
    ENNReal.ofReal_pow hq.1.le,ENNReal.ofReal_mul (sq_nonneg (K:ℝ)),
    ENNReal.ofReal_pow hK',ENNReal.ofReal_pow hp.le,
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast] at ht
  exact ht

/-- The dimension-polynomial fixed-exterior majorant is little-o of p. -/
theorem rootLate_majorant_div_tendsto (C : ℝ) :
    Tendsto (fun p : ℝ => C*(-Real.log p)^64*p^2/p) (𝓝[>] 0) (𝓝 0) := by
  have ht := (rootLog_pow_mul_tendsto 64).const_mul C
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  change 0 < p at hp
  field_simp [hp.ne']

end LorentzMirror.Escape.RootLate
