import LorentzMirror.Escape.RootLate.RootBlockSchedules
import LorentzMirror.Escape.RootLate.EligibleSeed
import LorentzMirror.Escape.Coefficient.CapAsymptotics

namespace LorentzMirror.Escape.RootLate

open Coefficient

/-- At the exact physical short-return cutoff, order H² complete
seed-search blocks fit strictly inside every final window. -/
theorem shortRoot_exact_blocks (d start : ℕ) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1/3))
    (hH : 8*((2*d+4 : ℕ) : ℝ) ≤ (Real.log (1/p))^2) :
    let width := (2*d+4)*seedScale p
    let count := ⌊(Real.log (1/p))^2/(4*((2*d+4 : ℕ) : ℝ))⌋₊
    let k := start/width+1
    start < k*width ∧ (k+count)*width < start+cutoff p := by
  intro width count k
  have hW : (0 : ℝ) < ((2*d+4 : ℕ) : ℝ) := by positivity
  have hw : 0 < width := by dsimp [width]; exact Nat.mul_pos (by omega) (by
    unfold seedScale
    have h := Nat.le_ceil (1/p)
    have hp0 := hp.1
    by_contra! h0
    have he : ⌈1/p⌉₊ = 0 := by omega
    rw [he,Nat.cast_zero] at h
    exact (not_le_of_gt (div_pos zero_lt_one hp0)) h)
  apply interior_aligned_blocks start (cutoff p) width count hw
  have hn : (count : ℝ)*((2*d+4 : ℕ) : ℝ) ≤ (Real.log (1/p))^2/4 := by
    have hh := Nat.floor_le (show 0 ≤ (Real.log (1/p))^2/(4*((2*d+4 : ℕ) : ℝ)) by positivity)
    calc
      _ ≤ ((Real.log (1/p))^2/(4*((2*d+4 : ℕ) : ℝ)))*((2*d+4 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hh hW.le
      _ = _ := by field_simp
  have hs := (seedScale_bounds hp).2.1
  have hmul : p*(((count+1)*width : ℕ) : ℝ) ≤
      2*((count : ℝ)+1)*((2*d+4 : ℕ) : ℝ) := by
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have he : (width : ℝ) = ((2*d+4 : ℕ) : ℝ)*seedScale p := by
      dsimp [width]
      simp
    rw [he]
    calc
      _ = (((count : ℝ)+1)*((2*d+4 : ℕ) : ℝ))*(p*seedScale p) := by ring
      _ ≤ (((count : ℝ)+1)*((2*d+4 : ℕ) : ℝ))*2 :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  have hsmall : p*(((count+1)*width : ℕ) : ℝ) < p*cutoff p := by
    have hh := (cutoff_mul_bounds hp.1).1
    linarith
  exact_mod_cast (lt_of_mul_lt_mul_left hsmall hp.1.le)

/-- The long block schedule uses width twice the exact continuation
cap and fits order H² blocks strictly before the all-time cap. -/
theorem longRoot_exact_blocks {p H : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hH : 4 ≤ H) :
    let width := 2*⌈H^14/p⌉₊
    let count := ⌊H^2/8⌋₊
    count*width < ⌈H^16/p⌉₊ := by
  intro width count
  have hp0 := hp.1
  have hH0 : 0 ≤ H := by linarith
  have h14 : 1 ≤ H^14 := one_le_pow₀ (by linarith : 1 ≤ H)
  have hC := Nat.ceil_lt_add_one (show 0 ≤ H^14/p by positivity)
  have hC' := mul_le_mul_of_nonneg_left hC.le hp0.le
  rw [mul_add,mul_div_cancel₀ _ hp0.ne',mul_one] at hC'
  have hW : p*(width : ℝ) ≤ 4*H^14 := by
    dsimp [width]
    push_cast
    linarith [hp.2]
  have hn : (count : ℝ) ≤ H^2/8 := Nat.floor_le (by positivity)
  have hprod := mul_le_mul hn hW (by positivity : 0 ≤ p*(width : ℝ)) (by positivity : 0 ≤ H^2/8)
  have hpow : H^2/8*(4*H^14) = H^16/2 := by ring
  rw [hpow] at hprod
  have hT := mul_le_mul_of_nonneg_left (Nat.le_ceil (H^16/p)) hp0.le
  rw [mul_div_cancel₀ _ hp0.ne'] at hT
  have h : p*(((count*width : ℕ)) : ℝ) < p*(⌈H^16/p⌉₊ : ℝ) := by
    push_cast
    have hpos : 0 < H^16 := by positivity
    nlinarith
  exact_mod_cast (lt_of_mul_lt_mul_left h hp0.le)

end LorentzMirror.Escape.RootLate
