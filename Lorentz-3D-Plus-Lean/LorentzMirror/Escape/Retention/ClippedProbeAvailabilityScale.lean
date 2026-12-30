import LorentzMirror.Escape.Retention.ClippedProbeScaleBound

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter
open scoped Topology

/-- A probe batch aborts at the first record with more than the
allowed number of distinct revealed marks. -/
noncomputable def abortThreshold (p : ℝ) (boxes : ℕ) : ℕ :=
  ⌈10*p*(trials p boxes:ℝ)*(horizon p:ℝ)⌉₊

theorem abortThreshold_lower {p : ℝ} (hp : 0 ≤ p) (boxes : ℕ) :
    6*p*((trials p boxes*horizon p:ℕ):ℝ) ≤ abortThreshold p boxes := by
  have h : 10*p*(trials p boxes:ℝ)*(horizon p:ℝ) ≤ abortThreshold p boxes := Nat.le_ceil _
  have hh : 0 ≤ p*(trials p boxes:ℝ)*(horizon p:ℝ) := by positivity
  push_cast
  nlinarith only [h,hh]

/-- Before marked abort, all successful prior probes together satisfy
the strengthened half-box budget for their true canonical rows. -/
theorem combined_record_budget_eventually (d : ℕ) :
    ∀ᶠ p in 𝓝[>] 0, ∀ boxes W runs marks spent : ℕ,
      0 < boxes → box p/4+1 ≤ W → runs ≤ trials p boxes →
      marks < abortThreshold p boxes → spent ≤ trials p boxes*horizon p →
      2*((marks*(2*d)+2*runs)*W+spent) ≤ rowCap p*boxes*W := by
  let D : ℝ := d
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    logDensity_tendsto.eventually (eventually_ge_atTop (max 4 (160*D+16)))]
    with p hp hp1 hH
  change 0 < p at hp
  let H := logDensity p
  have hH4 : 4 ≤ H := (le_max_left _ _).trans hH
  have hH1 : 1 ≤ H := by linarith
  have hHpow : H ≤ H^4 := by
    conv_lhs => rw [← pow_one H]
    exact pow_le_pow_right₀ hH1 (by decide)
  have hHbig : 160*D+16 ≤ H^4 := ((le_max_right _ _).trans hH).trans hHpow
  intro boxes W runs marks spent hboxes hW hr hm ht
  let M := horizon p
  let s := trials p boxes
  have hW' : box p ≤ 4*W := by omega
  have hW'' : (box p:ℝ) ≤ 4*(W:ℝ) := by exact_mod_cast hW'
  have hpW : 1 ≤ p*(W:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hW'' hp.le
    have h4 : 4 ≤ H^4 := hH4.trans (by
      conv_lhs => rw [← pow_one H]
      exact pow_le_pow_right₀ hH1 (by decide))
    nlinarith only [hh,h4,(box_mul_bounds hp).1]
  have hM : p*(M:ℝ) ≤ 2*H^16 := by
    linarith only [(horizon_mul_bounds hp).2,hp1.2,one_le_pow₀ hH1 (n := 16)]
  have hs : (s:ℝ) ≤ 2*(boxes:ℝ)*H^10 := (trialCount_bounds hboxes hH1).2
  have hsM : (s:ℝ)*(p*M) ≤ 4*(boxes:ℝ)*H^26 := by
    have hh := mul_le_mul hs hM (by positivity) (by positivity)
    nlinarith only [hh,show H^10*H^16 = H^26 by ring]
  have hmarks : (marks:ℝ) ≤ 40*(boxes:ℝ)*H^26 := by
    have hh := Nat.lt_ceil.mp hm
    change (marks:ℝ) < 10*p*(s:ℝ)*(M:ℝ) at hh
    nlinarith only [hh,hsM]
  have hrun : (runs:ℝ) ≤ 2*(boxes:ℝ)*H^26 := by
    have hr' : (runs:ℝ) ≤ s := by exact_mod_cast hr
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH1 (show 10 ≤ 26 by decide))
      (show 0 ≤ 2*(boxes:ℝ) by positivity)
    nlinarith only [hr',hs,hh]
  have hspent : (spent:ℝ) ≤ 4*(boxes:ℝ)*H^26*(W:ℝ) := by
    have ht' : (spent:ℝ) ≤ (s:ℝ)*M := by exact_mod_cast ht
    have hp' := mul_le_mul_of_nonneg_left ht' hp.le
    have hh := mul_le_mul_of_nonneg_right hpW (Nat.cast_nonneg spent)
    have he := mul_le_mul_of_nonneg_right hsM (Nat.cast_nonneg W)
    have he' := mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg W)
    nlinarith only [hh,he,he']
  have hL : (160*D+16)*H^26 ≤ rowCap p := by
    have hh := mul_le_mul_of_nonneg_right hHbig (show 0 ≤ H^26 by positivity)
    have he : H^30 ≤ rowCap p := (rowCap_bounds hH1).1
    nlinarith only [hh,he,show H^4*H^26 = H^30 by ring]
  have hcost :
      2*(((marks:ℝ)*(2*D)+2*(runs:ℝ))*(W:ℝ)+(spent:ℝ)) ≤
        (rowCap p:ℝ)*(boxes:ℝ)*(W:ℝ) := by
    have hm' := mul_le_mul_of_nonneg_right hmarks (show 0 ≤ 2*D by positivity)
    have hj := mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg W)
    have hr' := mul_le_mul_of_nonneg_right hrun (Nat.cast_nonneg W)
    have hL' := mul_le_mul_of_nonneg_right hL (show 0 ≤ (boxes:ℝ)*(W:ℝ) by positivity)
    nlinarith only [hj,hr',hspent,hL']
  dsimp only [D] at hcost
  exact_mod_cast hcost

end LorentzMirror.Retention.ClippedProbeScale
