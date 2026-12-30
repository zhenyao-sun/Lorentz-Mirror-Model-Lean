import LorentzMirror.Escape.Retention.ClippedProbeLogErrors
import LorentzMirror.Escape.Retention.PlaneProbeLateCharges

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter
open scoped Topology

/-- The logarithmic schedule cutoff used to select the initial flights. -/
noncomputable def selectionCap (p : ℝ) : ℕ := ⌊logDensity p ^ 2/8⌋₊

theorem transverse_bounds {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 ≤ p) :
    p/2 ≤ freshTransverseProb d p ∧ freshTransverseProb d p ≤ p := by
  refine ⟨?_,ClippedUnionExterior.freshTransverseProb_le_density hd hp⟩
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold freshTransverseProb
  apply (le_div_iff₀ (show 0 < 2*(d:ℝ)-1 by linarith)).mpr
  nlinarith [mul_nonneg hp (show 0 ≤ (d:ℝ)-2 by linarith)]

theorem horizon_mul_density_sq :
    ∀ᶠ p : ℝ in 𝓝[>] 0, (horizon p : ℝ)*p^2 ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),
    logDensity_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    density_log_power_small 2 1 (by norm_num) 16] with p hp hp1 hH hs
  change 0 < p at hp
  have hM := (horizon_mul_bounds hp).2
  have h := mul_le_mul_of_nonneg_right hM hp.le
  have hsqrt : Real.sqrt p ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hp1.2.le
  have hpH : p ≤ logDensity p ^ 16 := hp1.2.le.trans (one_le_pow₀ hH)
  have hpp := mul_le_mul_of_nonneg_left hpH hp.le
  nlinarith only [h,hs,hsqrt,hpp]

private theorem log_two_between : (1/2 : ℝ) < Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have h1 := Real.log_lt_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
  have h2 := Real.log_lt_sub_one_of_pos (x := (2:ℝ)) (by norm_num) (by norm_num)
  rw [Real.log_inv] at h1
  constructor <;> linarith

theorem turn_clock_cost_le {d : ℕ} (hd : 2 ≤ d) (A : ℝ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      (alignedHorizon p A : ℝ) *
        (Real.exp (freshTransverseProb d p*(alignedHorizon p A : ℝ)) /
          (2:ℝ)^(turnCap p+1)) ≤ p^2 := by
  let b := 2*Real.log 2-1
  have hb : 0 < b := by dsimp [b]; linarith [log_two_between.1]
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    logDensity_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    horizon_mul_density_sq,exp_log_power_le_density_power hb (k := 16) (by decide) 4]
    with p hp hp1 hH hM hexp
  change 0 < p at hp
  let T := alignedHorizon p A
  let M := horizon p
  let F := turnCap p
  let t := freshTransverseProb d p
  have hTM : (T:ℝ) ≤ M := by exact_mod_cast alignedHorizon_le (A := A) hp hH
  have ht : t ≤ p := (transverse_bounds hd hp.le).2
  have hF : 2*p*(M:ℝ) ≤ (F:ℝ) := (turnCap_bounds hp hp1.2.le hH).1
  have hMH : logDensity p ^ 16 ≤ p*(M:ℝ) := (horizon_mul_bounds hp).1
  have hl2 : 0 ≤ Real.log 2 := by linarith [log_two_between.1]
  have hfrac : Real.exp (t*(T:ℝ))/(2:ℝ)^(F+1) ≤ p^4 := by
    refine le_trans ?_ hexp
    rw [show (2:ℝ)^(F+1) = Real.exp (Real.log 2*((F:ℝ)+1)) by
      rw [mul_comm,← Nat.cast_one (R := ℝ),← Nat.cast_add,Real.exp_nat_mul,Real.exp_log (by norm_num)],
      ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hF hl2
    have hht := mul_le_mul ht hTM (by positivity) hp.le
    have hhm := mul_le_mul_of_nonneg_left hMH hb.le
    dsimp only [b] at hhm
    nlinarith only [hh,hht,hhm,hl2]
  calc
    _ ≤ (M:ℝ)*p^4 := mul_le_mul hTM hfrac (by positivity) (by positivity)
    _ ≤ p^2 := by nlinarith only [mul_le_mul_of_nonneg_right hM (show 0 ≤ p^2 by positivity)]

theorem straight_clock_cost_le {d : ℕ} (hd : 2 ≤ d) (A : ℝ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, (alignedHorizon p A : ℝ)^2*
      (1-freshTransverseProb d p)^(box p/4) ≤ p^2 := by
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    logDensity_tendsto.eventually (eventually_ge_atTop (2:ℝ)),horizon_mul_density_sq,
    exp_log_power_le_density_power (c := 1/16) (by norm_num) (k := 4) (by decide) 6]
    with p hp hp1 hH hM he
  change 0 < p at hp
  let T := alignedHorizon p A
  let M := horizon p
  let C := box p/4
  let t := freshTransverseProb d p
  have hC : 0 < C := (room hp hp1.2.le hH).1
  have hC' : box p ≤ 8*C := by dsimp only [C] at hC ⊢; omega
  have ht := transverse_bounds hd hp.le
  have hTM : (T:ℝ) ≤ M := by exact_mod_cast alignedHorizon_le (A := A) hp (by linarith)
  have hpow : (1-t)^C ≤ p^6 := by
    refine (straight_pow_le_exp (ht.2.trans hp1.2.le) _).trans (le_trans ?_ he)
    apply Real.exp_le_exp.mpr
    have hc : (box p:ℝ) ≤ 8*(C:ℝ) := by exact_mod_cast hC'
    have hpc := mul_le_mul_of_nonneg_left hc hp.le
    have htc := mul_le_mul_of_nonneg_right ht.1 (Nat.cast_nonneg C)
    nlinarith only [hpc,htc,(box_mul_bounds hp).1]
  calc
    _ ≤ (M:ℝ)^2*p^6 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hTM _) hpow
        (pow_nonneg (sub_nonneg.mpr (ht.2.trans hp1.2.le)) _) (by positivity)
    _ ≤ p^2 := by
      have h := pow_le_pow_left₀ (show 0 ≤ (M:ℝ)*p^2 by positivity) hM 2
      have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ p^2 by positivity)
      nlinarith only [hh]

theorem early_selection_cost_le {d : ℕ} (hd : 2 ≤ d) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, (2:ℝ)^(selectionCap p+1) *
      Real.exp (-(freshTransverseProb d p*(selectionClock p:ℝ))/2) ≤ p^2 := by
  filter_upwards [self_mem_nhdsWithin,
    logDensity_tendsto.eventually (eventually_ge_atTop (4:ℝ)),
    exp_log_power_le_density_power (c := 1/16) (by norm_num) (k := 2) (by decide) 2]
    with p hp hH he
  change 0 < p at hp
  let H := logDensity p
  let N := selectionCap p
  let R := selectionClock p
  have hN : (N:ℝ) ≤ H^2/8 := Nat.floor_le (by positivity)
  have hR : H^2 ≤ p*(R:ℝ) := (selectionClock_mul_bounds hp).1
  have ht := mul_le_mul_of_nonneg_right (transverse_bounds hd hp.le).1 (Nat.cast_nonneg R)
  have hlog := mul_le_mul_of_nonneg_right log_two_between.2 (show 0 ≤ (N:ℝ)+1 by positivity)
  have hH2 : 16 ≤ H^2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hH 2
    norm_num at hh
    exact hh
  refine le_trans ?_ he
  rw [show (2:ℝ)^(N+1) = Real.exp (Real.log 2*((N:ℝ)+1)) by
    rw [mul_comm,← Nat.cast_one (R := ℝ),← Nat.cast_add,Real.exp_nat_mul,Real.exp_log (by norm_num)],
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [ht,hR,hN,hlog,hH2]

theorem axis_selection_cost_le {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, (1-1/((d:ℝ)-1))^(selectionCap p) ≤ p^2 := by
  let c : ℝ := 1/((d:ℝ)-1)
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 < c := one_div_pos.mpr (by linarith)
  have hc' : c ≤ 1 := by dsimp [c]; apply (div_le_iff₀ (by linarith)).mpr; linarith
  filter_upwards [logDensity_tendsto.eventually (eventually_ge_atTop (4:ℝ)),
    exp_log_power_le_density_power (c := c/16) (by positivity) (k := 2) (by decide) 2]
    with p hH he
  let H := logDensity p
  let N := selectionCap p
  have hN : H^2/8 < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have hH2 : 16 ≤ H^2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hH 2
    norm_num at hh
    exact hh
  have hh : H^2/16 ≤ (N:ℝ) := by linarith
  refine (straight_pow_le_exp hc' N).trans (le_trans ?_ he)
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hh hc.le]

theorem heat_cost_le (d : ℕ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, (1/2:ℝ)^(blocks p A) *
      Real.sqrt (2*p^d*((3*box p:ℕ):ℝ)^d*(2*d)) ≤ p^2 := by
  let K := 31680*A+1
  let c := Real.log 2/(4*K)
  let G : ℝ := 2*6^d*(2*d)+1
  have hK : 0 < K := by positivity
  have hl : 0 < Real.log 2 := by linarith [log_two_between.1]
  have hc : 0 < c := by dsimp [c]; positivity
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    logDensity_tendsto.eventually (eventually_ge_atTop (max 2 (8*K))),
    exp_log_power_le_density_power hc (k := 4) (by decide) 3,
    density_log_power_small G 1 (by norm_num) (4*d)] with p hp hp1 hH he hg
  change 0 < p at hp
  let H := logDensity p
  let B := box p
  let S := 2*p^d*((3*B:ℕ):ℝ)^d*(2*d)
  have hlower : H^4/(4*K) ≤ (blocks p A:ℝ) := blockLower_bound hp hp1.2.le hA hH
  have hH2 : 2 ≤ H := (le_max_left _ _).trans hH
  have hH1 : 1 ≤ H := by linarith
  have hhalf : (1/2:ℝ)^(blocks p A) ≤ p^3 := by
    rw [half_pow_le_exp]
    refine le_trans (Real.exp_le_exp.mpr ?_) he
    have hh := mul_le_mul_of_nonneg_left hlower hl.le
    change -(Real.log 2)*(blocks p A:ℝ) ≤ -c*H^4
    rw [show -c*H^4 = -(Real.log 2*(H^4/(4*K))) by dsimp [c]; ring]
    linarith
  have hB : 3*(B:ℝ)*p ≤ 6*H^4 := by
    have hh := (room hp hp1.2.le hH2).2.2.2
    change p*(B:ℝ) ≤ 2*H^4 at hh
    linarith only [show 3*(B:ℝ)*p = 3*(p*B) by ring,mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤3)]
  have hS : S+1 ≤ G*H^(4*d) := by
    have hh := pow_le_pow_left₀ (show 0 ≤ 3*(B:ℝ)*p by positivity) hB d
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(2*(d:ℝ)) by positivity)
    dsimp only [S,G]
    push_cast
    simp only [mul_pow,← pow_mul] at hh' ⊢
    nlinarith only [hh',one_le_pow₀ hH1 (n := 4*d)]
  have hs0 : 0 ≤ S := by positivity
  have hs : Real.sqrt S ≤ G*H^(4*d) := by
    have h := Real.sq_sqrt hs0
    have hh : Real.sqrt S ≤ S+1 := by nlinarith only [h,sq_nonneg (Real.sqrt S-1)]
    exact hh.trans hS
  have hg' : p*Real.sqrt S ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hs hp.le
    have hsq : Real.sqrt p ≤ 1 := by simpa using Real.sqrt_le_sqrt hp1.2.le
    nlinarith only [hh,hg,hsq]
  change (1/2:ℝ)^(blocks p A)*Real.sqrt S ≤ p^2
  calc
    _ ≤ p^3*Real.sqrt S := mul_le_mul_of_nonneg_right hhalf (Real.sqrt_nonneg _)
    _ ≤ p^2 := by nlinarith only [mul_le_mul_of_nonneg_right hg' (show 0 ≤ p^2 by positivity)]

end LorentzMirror.Retention.ClippedProbeScale
