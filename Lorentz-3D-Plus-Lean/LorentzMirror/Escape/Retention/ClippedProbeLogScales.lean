import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter
open scoped Topology

noncomputable def logDensity (p : ℝ) : ℝ := -Real.log p

/-- The least odd integer at least the logarithmic box scale. -/
noncomputable def box (p : ℝ) : ℕ :=
  let b := ⌈logDensity p ^ 4 / p⌉₊
  b + if Odd b then 0 else 1

noncomputable def selectionClock (p : ℝ) : ℕ := ⌈logDensity p ^ 2 / p⌉₊

noncomputable def horizon (p : ℝ) : ℕ := ⌈logDensity p ^ 16 / p⌉₊

noncomputable def turnCap (p : ℝ) : ℕ := ⌈2*p*(horizon p : ℝ)⌉₊

noncomputable def rowCap (p : ℝ) : ℕ := ⌈logDensity p ^ 30⌉₊

noncomputable def trials (p : ℝ) (boxes : ℕ) : ℕ := ⌈(boxes : ℝ)*logDensity p ^ 10⌉₊

noncomputable def blockLength (p A : ℝ) : ℕ := ⌈3960*A*(box p : ℝ)^3*p^2⌉₊

noncomputable def blocks (p A : ℝ) : ℕ :=
  (horizon p - selectionClock p)/(2*blockLength p A)

noncomputable def alignedHorizon (p A : ℝ) : ℕ := selectionClock p + 2*blockLength p A*blocks p A

theorem logDensity_tendsto : Tendsto logDensity (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

theorem odd_box (p : ℝ) : Odd (box p) := by
  unfold box
  dsimp only
  split
  · simpa
  · exact Nat.odd_add_one.mpr ‹_›

theorem box_le_odd_of_le {p : ℝ} {b : ℕ} (hb : Odd b)
    (h : logDensity p ^ 4 / p ≤ b) : box p ≤ b := by
  have hc : ⌈logDensity p ^ 4 / p⌉₊ ≤ b := Nat.ceil_le.mpr h
  unfold box
  dsimp only
  split
  · simpa using hc
  · rename_i hnot
    have hne : ⌈logDensity p ^ 4 / p⌉₊ ≠ b := fun he => hnot (he.symm ▸ hb)
    omega

theorem mul_ceil_div_bounds {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    x ≤ p*(⌈x/p⌉₊ : ℝ) ∧ p*(⌈x/p⌉₊ : ℝ) ≤ x+p := by
  have hlo := mul_le_mul_of_nonneg_left (Nat.le_ceil (x/p)) hp.le
  have hhi := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (div_nonneg hx hp.le)).le hp.le
  rw [mul_div_cancel₀ _ hp.ne'] at hlo
  rw [mul_add,mul_div_cancel₀ _ hp.ne',mul_one] at hhi
  exact ⟨hlo,hhi⟩

theorem box_mul_bounds {p : ℝ} (hp : 0 < p) :
    logDensity p ^ 4 ≤ p*(box p : ℝ) ∧ p*(box p : ℝ) ≤ logDensity p ^ 4+2*p := by
  obtain ⟨hl,hu⟩ := mul_ceil_div_bounds hp (x := logDensity p ^ 4) (by positivity)
  by_cases h : Odd ⌈logDensity p ^ 4 / p⌉₊
  · simp only [box,ite_eq_left h,Nat.add_zero]
    exact ⟨hl,by linarith⟩
  · simp only [box,ite_eq_right h,Nat.cast_add,Nat.cast_one]
    constructor <;> nlinarith

theorem selectionClock_mul_bounds {p : ℝ} (hp : 0 < p) :
    logDensity p ^ 2 ≤ p*(selectionClock p : ℝ) ∧
      p*(selectionClock p : ℝ) ≤ logDensity p ^ 2+p :=
  mul_ceil_div_bounds hp (by positivity)

theorem horizon_mul_bounds {p : ℝ} (hp : 0 < p) :
    logDensity p ^ 16 ≤ p*(horizon p : ℝ) ∧ p*(horizon p : ℝ) ≤ logDensity p ^ 16+p :=
  mul_ceil_div_bounds hp (by positivity)

theorem turnCap_bounds {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hH : 1 ≤ logDensity p) :
    2*p*(horizon p : ℝ) ≤ turnCap p ∧ (turnCap p : ℝ) ≤ 5*logDensity p ^ 16 := by
  refine ⟨Nat.le_ceil _,?_⟩
  have h := Nat.ceil_lt_add_one (show 0 ≤ 2*p*(horizon p : ℝ) by positivity)
  change (turnCap p : ℝ) < _ at h
  linarith [(horizon_mul_bounds hp).2,one_le_pow₀ hH (n := 16)]

theorem rowCap_bounds {p : ℝ} (hH : 1 ≤ logDensity p) :
    logDensity p ^ 30 ≤ rowCap p ∧ (rowCap p : ℝ) ≤ 2*logDensity p ^ 30 := by
  refine ⟨Nat.le_ceil _,?_⟩
  have h := Nat.ceil_lt_add_one (show 0 ≤ logDensity p ^ 30 by positivity)
  change (rowCap p : ℝ) < _ at h
  linarith [one_le_pow₀ hH (n := 30)]

theorem trialCount_bounds {p : ℝ} {boxes : ℕ} (hboxes : 0 < boxes) (hH : 1 ≤ logDensity p) :
    (boxes : ℝ)*logDensity p ^ 10 ≤ trials p boxes ∧
      (trials p boxes : ℝ) ≤ 2*boxes*logDensity p ^ 10 := by
  refine ⟨Nat.le_ceil _,?_⟩
  have hn : (1 : ℝ) ≤ boxes := by exact_mod_cast hboxes
  have h := Nat.ceil_lt_add_one (show 0 ≤ (boxes : ℝ)*logDensity p ^ 10 by positivity)
  change (trials p boxes : ℝ) < _ at h
  linarith [mul_le_mul hn (one_le_pow₀ hH (n := 10)) (by norm_num) (by positivity)]

theorem selectionClock_le_horizon {p : ℝ} (hp : 0 < p) (hH : 1 ≤ logDensity p) :
    selectionClock p ≤ horizon p :=
  Nat.ceil_mono (div_le_div_of_nonneg_right (pow_le_pow_right₀ hH (by decide)) hp.le)

theorem blockLength_spec {p A : ℝ} :
    3960*A*(box p : ℝ)^3*p^2 ≤ blockLength p A :=
  Nat.le_ceil _

theorem alignedHorizon_le {p A : ℝ} (hp : 0 < p) (hH : 1 ≤ logDensity p) :
    alignedHorizon p A ≤ horizon p := by
  have h := Nat.mul_div_le (horizon p - selectionClock p) (2*blockLength p A)
  have hr := selectionClock_le_horizon hp hH
  unfold alignedHorizon blocks
  omega

theorem room {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hH : 2 ≤ logDensity p) :
    0 < box p/4 ∧ selectionClock p + box p/4 ≤ box p ∧
      logDensity p ^ 4 ≤ p*(box p : ℝ) ∧ p*(box p : ℝ) ≤ 2*logDensity p ^ 4 := by
  let H := logDensity p
  obtain ⟨hB,hB'⟩ := box_mul_bounds hp
  obtain ⟨_,hR⟩ := selectionClock_mul_bounds hp
  have hH2 : 4 ≤ H^2 := by nlinarith
  have hH4 : 4*H^2 ≤ H^4 := by nlinarith [mul_nonneg (show 0 ≤ H^2 by positivity) (show 0 ≤ H^2-4 by linarith)]
  have hbcast : (4 : ℝ) ≤ box p := by
    have hh : p*(box p : ℝ) ≤ box p := by simpa using mul_le_mul_of_nonneg_right hp1 (Nat.cast_nonneg _)
    nlinarith
  have hb : 4 ≤ box p := by exact_mod_cast hbcast
  have hR' : 2*(selectionClock p : ℝ) ≤ box p := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hR,hB,hH2,hH4,hp1]
  have hr : 2*selectionClock p ≤ box p := by exact_mod_cast hR'
  refine ⟨by omega,by omega,hB,?_⟩
  linarith only [hB',hH2,hH4,hp1]

theorem blockLower_bound {p A : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hA : 0 < A)
    (hH : max 2 (8*(31680*A+1)) ≤ logDensity p) :
    logDensity p ^ 4 / (4*(31680*A+1)) ≤ blocks p A := by
  let H := logDensity p
  let K := 31680*A+1
  let b := box p
  let R := selectionClock p
  let M := horizon p
  let q := blockLength p A
  let j := blocks p A
  have hK : 0 < K := by positivity
  have hH2 : 2 ≤ H := (le_max_left _ _).trans hH
  have hH1 : 1 ≤ H := by linarith
  have hH4 : H ≤ H^4 := by
    conv_lhs => rw [← pow_one H]
    exact pow_le_pow_right₀ hH1 (by decide)
  have hK4 : 8*K ≤ H^4 := ((le_max_right _ _).trans hH).trans hH4
  have hb := (room hp hp1 hH2).2.2.2
  have hBcube := pow_le_pow_left₀ (show 0 ≤ p*(b:ℝ) by positivity) hb 3
  rw [mul_pow,mul_pow,← pow_mul] at hBcube
  have hq : p*(q:ℝ) ≤ K*H^12 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 3960*A*(b:ℝ)^3*p^2 by positivity)
    change (q:ℝ) < _ at hc
    have hm := mul_le_mul_of_nonneg_left hc.le hp.le
    have he := mul_le_mul_of_nonneg_left hBcube (show 0 ≤ 3960*A by positivity)
    change 3960*A*(p^3*(b:ℝ)^3) ≤ 3960*A*(2^3*H^(4*3)) at he
    norm_num at he
    have h1 : 1 ≤ H^12 := one_le_pow₀ hH1
    dsimp only [K]
    nlinarith only [hm,he,h1,hp1]
  have hqpos : 0 < q := by
    have hge : 3960*A*(b:ℝ)^3*p^2 ≤ (q:ℝ) := blockLength_spec
    have hbpos : 0 < (b:ℝ) := by
      have he := (box_mul_bounds hp).1
      by_contra! hz
      have hh : 0 < H^4 := by positivity
      nlinarith only [he,hh,mul_nonpos_of_nonneg_of_nonpos hp.le hz]
    have hh : 0 < (q:ℝ) := lt_of_lt_of_le (by positivity) hge
    exact_mod_cast hh
  have hj : M-R < (j+1)*(2*q) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*q)).mp (show j < j+1 by omega)
  have hRle : R ≤ M := selectionClock_le_horizon hp hH1
  have hex : M < R+(j+1)*(2*q) := by omega
  have he : p*(M:ℝ) ≤ p*(R:ℝ)+2*(p*(q:ℝ))*((j:ℝ)+1) := by
    have hh : (M:ℝ) ≤ ((R+(j+1)*(2*q):ℕ):ℝ) := by exact_mod_cast hex.le
    push_cast at hh
    calc
      _ ≤ p*((R:ℝ)+((j:ℝ)+1)*(2*(q:ℝ))) := mul_le_mul_of_nonneg_left hh hp.le
      _ = _ := by ring
  have hR : p*(R:ℝ) ≤ 2*H^2 := by
    have hr := (selectionClock_mul_bounds hp).2
    change p*(R:ℝ) ≤ H^2+p at hr
    linarith [one_le_pow₀ hH1 (n := 2)]
  have hres : H^16 ≤ 2*H^2+2*(K*H^12)*((j:ℝ)+1) := by
    have hm : H^16 ≤ p*(M:ℝ) := (horizon_mul_bounds hp).1
    have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*((j:ℝ)+1) by positivity)
    linarith only [hm,he,hR,hh]
  have hrquarter : 2*H^2 ≤ H^16/4 := by
    have h8 : 8 ≤ H^4 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hH2 4
      norm_num at hh
      linarith
    have hmore : H^4 ≤ H^14 := pow_le_pow_right₀ hH1 (by decide)
    have hh := mul_le_mul_of_nonneg_right (h8.trans hmore) (show 0 ≤ H^2 by positivity)
    nlinarith only [hh,show H^14*H^2 = H^16 by ring]
  have hkquarter : 2*K*H^12 ≤ H^16/4 := by
    have hh := mul_le_mul_of_nonneg_right hK4 (show 0 ≤ H^12 by positivity)
    nlinarith only [hh,show H^4*H^12 = H^16 by ring]
  have hstrong : H^4*H^12 ≤ ((j:ℝ)*(4*K))*H^12 := by
    nlinarith only [hres,hrquarter,hkquarter,show H^4*H^12 = H^16 by ring]
  exact (div_le_iff₀ (show 0 < 4*K by positivity)).mpr
    (le_of_mul_le_mul_right hstrong (by positivity))

end LorentzMirror.Retention.ClippedProbeScale
