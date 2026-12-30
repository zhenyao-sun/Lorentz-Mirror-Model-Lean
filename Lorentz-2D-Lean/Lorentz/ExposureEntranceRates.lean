module

public import Lorentz.ExposureEntranceMoment
public import Lorentz.ExposureBandCells
import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace Lorentz.Exposure

/-- Rounding both witness counts down and the long-count cap up preserves
the inverse-to-forward ratio, with a constant independent of the packing mean. -/
theorem entrance_witness_coefficient_le
    {k a r C E : ℝ} (hk : 1 ≤ k) (ha : 2 ≤ a * k) (hr : 2 ≤ r * k)
    (hC : 0 ≤ C) (w : ℕ) (hw : 12 ≤ w) :
    let cap := ⌈C * k⌉₊
    let anchors := ⌊a * k⌋₊
    let routes := ⌊r * k⌋₊
    let A := (w * anchors * routes / 6 : ℕ)
    let B : ℝ := 124848 * (2 * ((cap : ℝ) + 4))^2 * E^2
    0 < A ∧ B / (A : ℝ) ≤ (124848 * (2 * (C + 5))^2 * E^2 * 48 / (a * r)) / w := by
  dsimp only
  let n := w * ⌊a * k⌋₊ * ⌊r * k⌋₊
  have hk' : 0 < k := by linarith
  have wa : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have ha' : 0 < a := pos_of_mul_pos_left (by linarith only [ha]) hk'.le
  have hr' : 0 < r := pos_of_mul_pos_left (by linarith only [hr]) hk'.le
  have ha₁ : a * k / 2 ≤ (⌊a * k⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (a * k)]
  have hr₁ : r * k / 2 ≤ (⌊r * k⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (r * k)]
  have han : 1 ≤ ⌊a * k⌋₊ := Nat.le_floor (by simpa using (show 1 ≤ a * k by linarith))
  have hrn : 1 ≤ ⌊r * k⌋₊ := Nat.le_floor (by simpa using (show 1 ≤ r * k by linarith))
  have hn : 12 ≤ n := hw.trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < ⌊a * k⌋₊)).trans
    (Nat.le_mul_of_pos_right _ (by omega : 0 < ⌊r * k⌋₊)))
  have hA : 0 < n / 6 := by omega
  have hdiv : (n : ℝ) / 12 ≤ (n / 6 : ℕ) := by
    have h := Nat.mod_add_div n 6
    have hm := Nat.mod_lt n (by decide : 0 < 6)
    have hcast : (n : ℝ) ≤ 6 * ((n / 6 : ℕ) : ℝ) + 5 := by exact_mod_cast (show n ≤ 6 * (n / 6) + 5 by omega)
    have hA' : (1 : ℝ) ≤ (n / 6 : ℕ) := by exact_mod_cast hA
    linarith only [hcast, hA']
  have hcount : (w : ℝ) * (a * k / 2) * (r * k / 2) ≤ n := by
    dsimp [n]
    push_cast
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha₁ wa.le) hr₁ (by positivity)
      (by positivity)
  have hlow : (w : ℝ) * (a * r) * k^2 / 48 ≤ (n / 6 : ℕ) := by
    nlinarith only [hcount, hdiv]
  have hcap : (⌈C * k⌉₊ : ℝ) + 4 ≤ (C + 5) * k := by
    have h := (Nat.ceil_lt_add_one (mul_nonneg hC hk'.le)).le
    nlinarith only [h, hk]
  have hcoef : 124848 * (2 * ((⌈C * k⌉₊ : ℝ) + 4))^2 * E^2 ≤
      124848 * (2 * (C + 5))^2 * E^2 * k^2 := by
    calc
      _ ≤ 124848 * (2 * ((C + 5) * k))^2 * E^2 := by
        gcongr
      _ = _ := by ring
  have hprod : 0 < a * r := mul_pos ha' hr'
  have hden : 0 < ((n / 6 : ℕ) : ℝ) := by exact_mod_cast hA
  refine ⟨hA, ?_⟩
  change _ / ((n / 6 : ℕ) : ℝ) ≤ _
  rw [div_le_iff₀ hden]
  calc
    _ ≤ 124848 * (2 * (C + 5))^2 * E^2 * k^2 := hcoef
    _ = ((124848 * (2 * (C + 5))^2 * E^2 * 48 / (a * r)) / (w : ℝ)) *
        ((w : ℝ) * (a * r) * k^2 / 48) := by field_simp [ha'.ne', hr'.ne', wa.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- With a square-root band width, both the number of whole iterations
and the size parameter for the bad-cell exception grow linearly in that
width. The square-root cutoff only uses integer comparisons. -/
theorem entrance_band_parameters (N : ℕ) (hN : 5298^2 ≤ N) :
    let w := Nat.sqrt N + 1
    let m := w / 6
    3 * (882 + m) ≤ w ∧ w / 8 ≤ (N / 2 - 10) / w ∧ w / 16 ≤ m / 2 := by
  dsimp only
  let k := Nat.sqrt N
  have hk : 5298 ≤ k := Nat.le_sqrt.mpr hN
  have hsq : k * k ≤ N := Nat.sqrt_le N
  refine ⟨by omega, ?_, by omega⟩
  change (k + 1) / 8 ≤ (N / 2 - 10) / (k + 1)
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have hh : (k + 1) / 8 * (k + 1) ≤ k / 4 * (k + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hp : 4 * (k / 4 * (k + 1)) ≤ k * (k + 1) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hq : 80 + k * (k + 1) ≤ 2 * (k * k) := by nlinarith only [hk]
  omega

/-- The square root of the connected bad-cell probability loses at most a
factor of two in its exponent. The cell-domain polynomial is explicit. -/
theorem entrance_exception_sqrt_le (N step : ℕ) (hstep : 0 < step)
    (hN : 5298^2 ≤ N) (p : ℝ)
    (hp : p ≤ ((entranceBandCellDomain (N * step) step).card : ℝ) *
      162^882 * (1/2 : ℝ)^((Nat.sqrt N + 1) / 6) * 2) :
    Real.sqrt p ≤
      (2 * (N : ℝ) + 3) * Real.sqrt (2 * 162^882) * (1/2 : ℝ)^((Nat.sqrt N + 1) / 16) := by
  let w := Nat.sqrt N + 1
  let m := w / 6
  let j := w / 16
  let U : ℝ := Real.sqrt (2 * 162^882)
  have hparams := entrance_band_parameters N hN
  have hj : 2 * j ≤ m := by dsimp [j, m, w] at *; omega
  have hdecay : (1/2 : ℝ)^m ≤ ((1/2 : ℝ)^j)^2 := by
    rw [← pow_mul, Nat.mul_comm]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have hcard : (entranceBandCellDomain (N * step) step).card = (2 * N + 3)^2 := by
    rw [card_entranceBandCellDomain, Nat.mul_div_cancel _ hstep]
    congr 1
  have hU := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * 162^882 by positivity)
  change U^2 = 2 * 162^882 at hU
  have hU₀ : 0 ≤ U := Real.sqrt_nonneg _
  have hP : 0 ≤ (2 * (N : ℝ) + 3) * U * (1/2 : ℝ)^j := by positivity
  refine (Real.sqrt_le_iff).mpr ⟨hP, hp.trans ?_⟩
  rw [hcard]
  push_cast
  calc
    _ ≤ (2 * (N : ℝ) + 3)^2 * 162^882 * ((1/2 : ℝ)^j)^2 * 2 := by gcongr
    _ = (2 * (N : ℝ) + 3)^2 * (U^2) * ((1/2 : ℝ)^j)^2 := by rw [hU]; ac_rfl
    _ = _ := by rw [mul_pow, mul_pow]

/-- A half-contraction with a uniform error inherits a square-root
exponent at the target depth. -/
theorem entrance_iteration_sqrt (A : ℕ → ℝ) (error : ℝ) (N : ℕ)
    (hN : 5298^2 ≤ N) (hmono : Antitone A) (hnonneg : ∀ l, 0 ≤ A l) (herror : 0 ≤ error)
    (hstep : ∀ l, 10 ≤ l → l + (Nat.sqrt N + 1) ≤ N / 2 →
      A (l + (Nat.sqrt N + 1)) ≤ (1/2 : ℝ) * A l + error) :
    A (N / 2) ≤ (1/2 : ℝ)^((Nat.sqrt N + 1) / 16) * A 10 + 2 * error := by
  have h := entrance_iteration_to_half A (1/2) error N (Nat.sqrt N + 1) (by omega)
    hmono hnonneg (by norm_num) le_rfl herror hstep
  refine h.trans ?_
  have hparams := (entrance_band_parameters N hN).2.1
  have hpow : (1/2 : ℝ)^((N / 2 - 10) / (Nat.sqrt N + 1)) ≤ (1/2 : ℝ)^((Nat.sqrt N + 1) / 16) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ((by omega : (Nat.sqrt N + 1) / 16 ≤
      (Nat.sqrt N + 1) / 8).trans hparams)
  exact add_le_add_left (mul_le_mul_of_nonneg_right hpow (hnonneg 10)) _

/-- Absorb the entrance polynomial while retaining a fixed positive
exponential rate in the square-root scale. -/
theorem entrance_polynomial_decay (N : ℕ) :
    let c := Real.log 2 / 32
    (N : ℝ)^3 * (1/2 : ℝ)^((Nat.sqrt N + 1) / 16) ≤
      (1440 / c^6) * Real.exp (-c * Real.sqrt N) := by
  let c := Real.log 2 / 32
  let w := Nat.sqrt N + 1
  let j := w / 16
  let x := Real.sqrt (N : ℝ)
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hj : x / 16 - 1 ≤ (j : ℝ) := by
    have hw : x ≤ (w : ℝ) := by simpa [w, x] using (Real.real_sqrt_le_nat_sqrt_succ (a := N))
    have hn : w ≤ 16 * (j + 1) := by dsimp [j]; omega
    have hk : (w : ℝ) ≤ 16 * ((j : ℝ) + 1) := by exact_mod_cast hn
    linarith only [hw, hk]
  have hgeom : (1/2 : ℝ)^j ≤ 2 * Real.exp (-2 * c * x) := by
    have hh := mul_le_mul_of_nonneg_left hj (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    calc
      _ = Real.exp (-(j : ℝ) * Real.log 2) := by
        rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          ← inv_pow, one_div]
      _ ≤ Real.exp (Real.log 2 - 2 * c * x) := by
        apply Real.exp_le_exp.mpr
        dsimp [c]
        nlinarith only [hh]
      _ = _ := by
        rw [show -2 * c * x = -(2 * c * x) by ring, Real.exp_sub, Real.exp_neg,
          Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
  have hpoly : (N : ℝ)^3 ≤ (720 / c^6) * Real.exp (c * x) := by
    have hh := Real.pow_div_factorial_le_exp (c * x) (mul_nonneg hc.le hx) 6
    norm_num [Nat.factorial] at hh
    have hpow : x^6 = (N : ℝ)^3 := calc
      _ = (x^2)^3 := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg N)]
    have hh' : c^6 * (N : ℝ)^3 / 720 ≤ Real.exp (c * x) := by
      simpa only [mul_pow, hpow] using hh
    calc
      _ ≤ 720 * Real.exp (c * x) / c^6 :=
        (le_div_iff₀ (pow_pos hc 6)).mpr (by nlinarith only [hh'])
      _ = _ := by ring
  change (N : ℝ)^3 * (1/2 : ℝ)^j ≤ (1440 / c^6) * Real.exp (-c * x)
  calc
    _ ≤ ((720 / c^6) * Real.exp (c * x)) * (2 * Real.exp (-2 * c * x)) :=
      mul_le_mul hpoly hgeom (by positivity) (by positivity)
    _ = (1440 / c^6) * (Real.exp (c * x) * Real.exp (-2 * c * x)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- A fourth-power lower bound on the wire-scale index gives a
quadratic exponential bound, even after summing over the endpoint cover. -/
theorem wire_cover_quadratic_decay (N : ℕ) {M β cover C k : ℝ}
    (hβ : 0 < β)
    (hN : β^2 * M^4 ≤ N) (hC : 0 ≤ C) (hk : 0 ≤ k) (hkM : k ≤ C * M^2)
    (hcount : cover ≤ Real.exp ((Real.log 2 / 32) * β * M^2 / 4)) :
    let c := Real.log 2 / 32
    cover * k * (N : ℝ)^3 * (1/2 : ℝ)^((Nat.sqrt N + 1) / 16) ≤
      (1440 / c^6) * (4 * C / (c * β)) * Real.exp (-(c * β / 2) * M^2) := by
  let c := Real.log 2 / 32
  let y := c * β * M^2 / 4
  let A : ℝ := 1440 / c^6
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hA : 0 ≤ A := by positivity
  have hroot : β * M^2 ≤ Real.sqrt (N : ℝ) := by
    apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg N)).mpr
    rw [mul_pow, ← pow_mul]
    exact hN
  have hexp : Real.exp (-c * Real.sqrt (N : ℝ)) ≤ Real.exp (-4 * y) := by
    apply Real.exp_le_exp.mpr
    dsimp [y]
    nlinarith only [mul_le_mul_of_nonneg_left hroot hc.le]
  have hk' : k ≤ (4 * C / (c * β)) * Real.exp y := by
    calc
      _ ≤ C * M^2 := hkM
      _ = (4 * C / (c * β)) * y := by dsimp [y]; field_simp [hc.ne', hβ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp y]) (by positivity)
  have hp := (entrance_polynomial_decay N).trans (mul_le_mul_of_nonneg_left hexp hA)
  change cover * k * (N : ℝ)^3 * (1/2 : ℝ)^((Nat.sqrt N + 1) / 16) ≤
    A * (4 * C / (c * β)) * Real.exp (-(c * β / 2) * M^2)
  calc
    _ = (cover * k) * ((N : ℝ)^3 * (1/2 : ℝ)^((Nat.sqrt N + 1) / 16)) := by ring
    _ ≤ (Real.exp y * ((4 * C / (c * β)) * Real.exp y)) * (A * Real.exp (-4 * y)) :=
      mul_le_mul (mul_le_mul hcount hk' hk (Real.exp_pos _).le) hp (by positivity) (by positivity)
    _ = A * (4 * C / (c * β)) * (Real.exp y * Real.exp y * Real.exp (-4 * y)) := by ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; dsimp [y]; ring_nf

end Lorentz.Exposure
