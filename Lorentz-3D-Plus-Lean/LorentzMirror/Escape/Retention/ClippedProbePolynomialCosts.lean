import LorentzMirror.Escape.Retention.ClippedProbeExponentialCosts

namespace LorentzMirror.Retention.ClippedProbeScale

private theorem horizon_mul_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hH : 1 ≤ logDensity p) (A : ℝ) :
    p*(alignedHorizon p A:ℝ) ≤ 2*logDensity p ^ 16 := by
  have hc : (alignedHorizon p A:ℝ) ≤ horizon p := by exact_mod_cast alignedHorizon_le (A := A) hp hH
  have hh := mul_le_mul_of_nonneg_left hc hp.le
  linarith only [hh,(horizon_mul_bounds hp).2,hp1,one_le_pow₀ hH (n := 16)]

theorem initial_cost_le {p : ℝ} (hp : 0 < p) (hH : 1 ≤ logDensity p) :
    (rowCap p:ℝ)/box p ≤ 2*(p*logDensity p ^ 26) := by
  let H := logDensity p
  have hb : 0 < (box p:ℝ) := by
    have hh : 1 ≤ H^4 := one_le_pow₀ hH
    by_contra! h
    nlinarith only [hh,(box_mul_bounds hp).1,mul_nonpos_of_nonneg_of_nonpos hp.le h]
  apply (div_le_iff₀ hb).mpr
  have h := mul_le_mul_of_nonneg_right (box_mul_bounds hp).1 (show 0 ≤ 2*H^26 by positivity)
  have hL := (rowCap_bounds hH).2
  nlinarith only [h,hL,show H^4*H^26 = H^30 by ring]

theorem blocked_cost_le {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hH : 1 ≤ logDensity p) :
    2*((turnCap p:ℝ)*(6*((rowCap p+(turnCap p+1)*(d+2):ℕ):ℝ)*freshTransverseProb d p)) ≤
      (60*(2+6*((d:ℝ)+2)))*(p*logDensity p ^ 46) := by
  let H := logDensity p
  let L := rowCap p
  let F := turnCap p
  let t := freshTransverseProb d p
  have hF : (F:ℝ) ≤ 5*H^16 := (turnCap_bounds hp hp1 hH).2
  have hL : (L:ℝ) ≤ 2*H^30 := (rowCap_bounds hH).2
  have ht := transverse_bounds hd hp.le
  have hF' : (F:ℝ)+1 ≤ 6*H^30 := by
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hH (show 16 ≤ 30 by decide)) (show (0:ℝ) ≤ 5 by norm_num)
    linarith only [hF,hh,one_le_pow₀ hH (n := 30)]
  have hU : (L:ℝ)+((F:ℝ)+1)*((d:ℝ)+2) ≤ (2+6*((d:ℝ)+2))*H^30 := by
    have hh := mul_le_mul_of_nonneg_right hF' (show 0 ≤ (d:ℝ)+2 by positivity)
    nlinarith only [hh,hL]
  have hFU := mul_le_mul hF hU (by positivity) (by positivity)
  have hFUt := mul_le_mul hFU ht.2 (by linarith [ht.1]) (by positivity)
  change 2*((F:ℝ)*(6*((L+(F+1)*(d+2):ℕ):ℝ)*t)) ≤ _
  push_cast
  nlinarith only [hFUt,show H^16*H^30 = H^46 by ring]

theorem repeat_cost_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hH : 1 ≤ logDensity p) :
    p*((2*(turnCap p+1)*(rowCap p+2*(turnCap p+1))+1:ℕ):ℝ) ≤
      169*(p*logDensity p ^ 46) := by
  let H := logDensity p
  let L := rowCap p
  let F := turnCap p
  have hF : (F:ℝ) ≤ 5*H^16 := (turnCap_bounds hp hp1 hH).2
  have hL : (L:ℝ) ≤ 2*H^30 := (rowCap_bounds hH).2
  have hF' : (F:ℝ)+1 ≤ 6*H^16 := by linarith [one_le_pow₀ hH (n := 16)]
  have hF'' := hF'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hH (show 16 ≤ 30 by decide)) (show (0:ℝ) ≤ 6 by norm_num))
  have hU : (L:ℝ)+2*((F:ℝ)+1) ≤ 14*H^30 := by linarith only [hF'',hL]
  have hFU := mul_le_mul hF' hU (by positivity) (by positivity)
  have hsum : 2*((F:ℝ)+1)*((L:ℝ)+2*((F:ℝ)+1))+1 ≤ 169*H^46 := by
    nlinarith only [hFU,one_le_pow₀ hH (n := 46),show H^16*H^30 = H^46 by ring]
  change p*((2*(F+1)*(L+2*(F+1))+1:ℕ):ℝ) ≤ _
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hsum hp.le]

theorem old_site_cost_le {p : ℝ} {d boxes available old : ℕ}
    (hd : 3 ≤ d) (ha : 0 < available) (hhalf : boxes ≤ 2*available) (hboxes : 0 < boxes)
    (hp : 0 < p) (hp1 : p ≤ 1) (hH : 1 ≤ logDensity p)
    (hold : old ≤ trials p boxes*horizon p) (A : ℝ) :
    (alignedHorizon p A:ℝ)*(old:ℝ)*(2*d)*(p^d/(available:ℝ)) ≤
      (32*(d:ℝ))*(p*logDensity p ^ 42) := by
  let H := logDensity p
  let M := horizon p
  let T := alignedHorizon p A
  let s := trials p boxes
  have ha' : (0:ℝ) < available := by exact_mod_cast ha
  have hh' : (boxes:ℝ) ≤ 2*(available:ℝ) := by exact_mod_cast hhalf
  have hold' : (old:ℝ) ≤ (s:ℝ)*M := by exact_mod_cast hold
  have hM : p*(M:ℝ) ≤ 2*H^16 := by
    linarith only [(horizon_mul_bounds hp).2,hp1,one_le_pow₀ hH (n := 16)]
  have hs : (s:ℝ) ≤ 4*(available:ℝ)*H^10 := by
    have ht := (trialCount_bounds hboxes hH).2
    have hh := mul_le_mul_of_nonneg_right hh' (show 0 ≤ 2*H^10 by positivity)
    nlinarith only [ht,hh]
  have hO : p*(old:ℝ)/(available:ℝ) ≤ 8*H^26 := by
    apply (div_le_iff₀ ha').mpr
    have hh := mul_le_mul_of_nonneg_left hold' hp.le
    have h := mul_le_mul hs hM (by positivity) (by positivity)
    nlinarith only [hh,h,show H^10*H^16 = H^26 by ring]
  have hT : p*(T:ℝ) ≤ 2*H^16 := horizon_mul_le hp hp1 hH A
  have hpPow : p^(d-2) ≤ p := by
    simpa using pow_le_pow_of_le_one hp.le hp1 (show 1 ≤ d-2 by omega)
  have hprod := mul_le_mul hT hO (by positivity) (by positivity)
  have hlast := mul_le_mul hprod hpPow (pow_nonneg hp.le _) (by positivity)
  have hd2 : d-2+2 = d := by omega
  change (T:ℝ)*(old:ℝ)*(2*d)*(p^d/(available:ℝ)) ≤ _
  rw [show p^d = p^(d-2)*p^2 by rw [← pow_add,hd2]]
  calc
    _ = ((p*(T:ℝ))*(p*(old:ℝ)/(available:ℝ))*p^(d-2))*(2*d) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hlast (show 0 ≤ 2*(d:ℝ) by positivity)
      nlinarith only [h,show H^16*H^26 = H^42 by ring]

theorem pivot_cost_le {p : ℝ} {d boxes available : ℕ} (hd : 1 ≤ d)
    (ha : 0 < available) (hhalf : boxes ≤ 2*available)
    (hp : 0 < p) (hp1 : p ≤ 1) (hH : 2 ≤ logDensity p) (A : ℝ) :
    p*((alignedHorizon p A:ℝ)*((boxes*(2*d)*(3*box p)^(d-1):ℕ):ℝ)*(2*d)*
      (p^d/(available:ℝ))) ≤ (4*(2*(d:ℝ))^2*6^(d-1))*(p*logDensity p^(16+4*(d-1))) := by
  let H := logDensity p
  let B := box p
  let T := alignedHorizon p A
  have ha' : (0:ℝ) < available := by exact_mod_cast ha
  have hh' : (boxes:ℝ) ≤ 2*(available:ℝ) := by exact_mod_cast hhalf
  have hratio : (boxes:ℝ)/(available:ℝ) ≤ 2 := (div_le_iff₀ ha').mpr hh'
  have hT : p*(T:ℝ) ≤ 2*H^16 := horizon_mul_le hp hp1 (by linarith) A
  have hB : 3*(B:ℝ)*p ≤ 6*H^4 := by
    have hh := (room hp hp1 hH).2.2.2
    change p*(B:ℝ) ≤ 2*H^4 at hh
    nlinarith only [hh]
  have hpow := pow_le_pow_left₀ (show 0 ≤ 3*(B:ℝ)*p by positivity) hB (d-1)
  have hprod := mul_le_mul hT hratio (by positivity) (by positivity)
  have hlast := mul_le_mul hprod hpow (by positivity) (by positivity)
  have hd1 : d-1+1 = d := by omega
  change p*((T:ℝ)*((boxes*(2*d)*(3*B)^(d-1):ℕ):ℝ)*(2*d)*(p^d/(available:ℝ))) ≤ _
  push_cast
  have hs : p^d = p^(d-1)*p := by
    calc
      p^d = p^(d-1+1) := congrArg (fun n : ℕ => p^n) hd1.symm
      _ = _ := by rw [pow_add,pow_one]
  rw [hs]
  calc
    _ = ((p*(T:ℝ))*((boxes:ℝ)/(available:ℝ))*(3*(B:ℝ)*p)^(d-1))*((2*(d:ℝ))^2*p) := by
      rw [mul_pow]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hlast (show 0 ≤ (2*(d:ℝ))^2*p by positivity)
      rw [mul_pow (6 : ℝ) (H^4),← pow_mul] at h
      change _ ≤ (4*(2*(d:ℝ))^2*6^(d-1))*(p*H^(16+4*(d-1)))
      rw [pow_add]
      nlinarith only [h]

end LorentzMirror.Retention.ClippedProbeScale
