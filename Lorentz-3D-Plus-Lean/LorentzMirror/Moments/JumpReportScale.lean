import LorentzMirror.Moments.ActualJumpTail

namespace LorentzMirror.Moments

open CutVolume
open scoped ENNReal

/-- A concrete number of qualifying sites per leaf and an explicit
entropy margin. The mark/slice loss uses at most one sixth of the
physical base window, leaving the stated deterministic site budget. -/
theorem jumpReport_parameters {d B b M K : ℕ} (hd : 0 < d)
    (hB : 24 * d ≤ B) (hloss : 12 * (M + 1) * K ≤ B)
    (p : ℝ) (hq : 0 < (flagLowerMass d p).toReal)
    (hentropy : Real.log ((((3 * b) ^ d + 1) ^ (3 ^ d) : ℕ) : ℝ) ≤
      (flagLowerMass d p).toReal * B / (48 * d)) :
    let N := B / (12*d)
    let c := (flagLowerMass d p).toReal * B / (48 * d)
    2*d*N + (2*(M+1))*K ≤ B/3+1 ∧ 0 < c ∧
      c + Real.log ((((3*b)^d + 1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal * N := by
  intro N c
  let q := (flagLowerMass d p).toReal
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hB' : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hk : 0 < 12*d := by positivity
  have hN : 12*d*N ≤ B := by
    dsimp [N]
    rw [mul_comm (12*d)]
    exact Nat.div_mul_le_self _ _
  have hupper : B < 12*d*N + 12*d := by
    have hmod := Nat.mod_lt B hk
    have he := Nat.mod_add_div B (12*d)
    change B % (12*d) + 12*d*N = B at he
    omega
  have hmin : (B : ℝ) ≤ 24 * d * N := by
    have h₁ : (B : ℝ) < 12 * d * N + 12*d := by exact_mod_cast hupper
    have h₂ : 24 * (d : ℝ) ≤ B := by exact_mod_cast hB
    nlinarith only [h₁,h₂]
  have hwindow : 2*d*N + (2*(M+1))*K ≤ B/3+1 := by
    have h₁ : 6 * (2*d*N) ≤ B := by simpa only [← Nat.mul_assoc] using hN
    have h₂ : 6 * ((2*(M+1))*K) ≤ B := by simpa only [← Nat.mul_assoc] using hloss
    omega
  refine ⟨hwindow, by dsimp [c]; positivity, ?_⟩
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hdouble : 2*c ≤ q * N := by
    dsimp only [c,q]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 48*d)).mpr
    have hmul := mul_le_mul_of_nonneg_left hmin hq.le
    nlinarith only [hmul]
  change _ ≤ q * N
  linarith only [hdouble, hentropy]

end LorentzMirror.Moments
