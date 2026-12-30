import LorentzMirror.Moments.FrozenJumpCandidates
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LorentzMirror.Moments

/-- Largest physical grid width at most half the requested diameter. -/
noncomputable def jumpScale (B b top : ℕ) (u : ℝ) : ℕ :=
  Nat.findGreatest (fun j => ((B * b ^ j : ℕ) : ℝ) ≤ u * B / 2) top

/-- The base half-cell diameter and its higher-scale versions are
chosen by rounding down in physical lattice coordinates. -/
def jumpTrimDiameter (B b j : ℕ) : ℤ := ((B * b ^ j) / 2 : ℕ)

/-- Maximality of the selected physical scale pays at most a factor of
one branching width, even when the trim diameter is rounded down. -/
theorem jumpScale_bounds (B b top : ℕ) (hB : 0 < B) (u : ℝ) (hu : 4 ≤ u)
    (htop : u * B / 2 < ((B * b ^ top : ℕ) : ℝ)) :
    let j := jumpScale B b top u
    j < top ∧ (jumpTrimDiameter B b j : ℝ) ≤ u * B / 4 ∧
      u < 2 * (b : ℝ) * (b : ℝ) ^ j := by
  classical
  intro j
  let fits (k : ℕ) : Prop := ((B * b ^ k : ℕ) : ℝ) ≤ u * B / 2
  have hj : j = Nat.findGreatest fits top := rfl
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  have h0 : fits 0 := by
    simp only [fits, pow_zero, mul_one]
    nlinarith only [mul_le_mul_of_nonneg_right hu hB'.le, hB']
  have hjle : j ≤ top := by rw [hj]; exact Nat.findGreatest_le _
  have hfit : fits j := by rw [hj]; exact Nat.findGreatest_spec (Nat.zero_le _) h0
  have hjlt : j < top := by
    apply lt_of_le_of_ne hjle
    intro he
    exact (not_le_of_gt htop) (he ▸ hfit)
  have hnext : ¬ fits (j + 1) := by
    intro h
    have hn := Nat.le_findGreatest (P := fits) (Nat.succ_le_of_lt hjlt) h
    rw [← hj] at hn
    omega
  have hnext' : u * B / 2 < (B : ℝ) * (b : ℝ) ^ (j + 1) := by
    simpa [fits] using lt_of_not_ge hnext
  have htrim : 2 * (jumpTrimDiameter B b j : ℝ) ≤ ((B * b ^ j : ℕ) : ℝ) := by
    exact_mod_cast (show (2 : ℤ) * jumpTrimDiameter B b j ≤ ((B * b ^ j : ℕ) : ℤ) from by
      unfold jumpTrimDiameter
      omega)
  refine ⟨hjlt, by dsimp [fits] at hfit; linarith, ?_⟩
  apply (mul_lt_mul_iff_left₀ hB').mp
  rw [pow_succ] at hnext'
  nlinarith only [hnext']

/-- The binary witness count selected by the physical scale is at least
the stretched power of the requested diameter after the one-scale loss. -/
theorem jumpScale_power (B b top : ℕ) (hB : 0 < B) (hb : 1 < b) (u : ℝ)
    (hu : 4 ≤ u) (htop : u * B / 2 < ((B * b ^ top : ℕ) : ℝ)) :
    (u / (2 * b)) ^ (Real.log 2 / Real.log b) ≤ (2 : ℝ) ^ (jumpScale B b top u) := by
  have hb' : 1 < (b : ℝ) := by exact_mod_cast hb
  have hpos : 0 < (b : ℝ) := zero_lt_one.trans hb'
  have hlog := Real.log_pos hb'
  let a := Real.log 2 / Real.log b
  have ha : 0 < a := div_pos (Real.log_pos (by norm_num)) hlog
  have hbase : (b : ℝ) ^ a = 2 := by
    rw [Real.rpow_def_of_pos hpos]
    have he : Real.log b * a = Real.log 2 := by
      dsimp [a]
      field_simp
    rw [he, Real.exp_log (by norm_num)]
  have hu' : u / (2 * b) < (b : ℝ) ^ (jumpScale B b top u) := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * (b : ℝ))).mpr
    simpa only [mul_comm ((b : ℝ) ^ _)] using (jumpScale_bounds B b top hB u hu htop).2.2
  change (u / (2 * b)) ^ a ≤ _
  calc
    _ ≤ ((b : ℝ) ^ jumpScale B b top u) ^ a :=
      Real.rpow_le_rpow (by positivity) hu'.le ha.le
    _ = ((b : ℝ) ^ a) ^ jumpScale B b top u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, mul_comm,
        Real.rpow_mul hpos.le, Real.rpow_natCast]
    _ = _ := by rw [hbase]

/-- The floor in the actual trim diameter leaves enough lattice width
for the two slab crossings, after deleting the projected holes. -/
theorem jumpTrimDiameter_scale (B b d : ℕ) (hB : 6 ≤ B) (hb : 16 * (3 ^ d + 2) ≤ b)
    (j : ℕ) :
    let w : ℤ := (B : ℤ) * (b : ℤ) ^ j
    0 < jumpTrimDiameter B b j ∧ jumpTrimDiameter B b j ≤ w ∧
      (((3 ^ d : ℕ) : ℤ) + 1) * (4 * w + 1) + 3 * w ≤ jumpTrimDiameter B b (j + 1) := by
  intro w
  have hb₀ : 0 < b := by
    have hn : 32 ≤ 16 * (3 ^ d + 2) := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 _)
    omega
  have hw : 6 ≤ B * b ^ j := by
    have h := Nat.one_le_pow j b hb₀
    simpa using (Nat.mul_le_mul hB h)
  have hw' : 6 ≤ w := by dsimp [w]; exact_mod_cast hw
  have hb' : 16 * ((3 ^ d : ℕ) : ℤ) + 32 ≤ (b : ℤ) := by
    have he : 16 * (3 ^ d + 2) = 16 * 3 ^ d + 32 := by ring
    rw [he] at hb
    exact_mod_cast hb
  have hR : (1 : ℤ) ≤ ((3 ^ d : ℕ) : ℤ) := by
    exact_mod_cast (Nat.one_le_pow d 3 (by norm_num))
  have h₁ : (jumpTrimDiameter B b j : ℤ) = w / 2 := by
    simp [jumpTrimDiameter, w]
  have h₂ : jumpTrimDiameter B b (j + 1) = w * b / 2 := by
    simp [jumpTrimDiameter, w, pow_succ, mul_assoc]
  rw [h₁, h₂]
  refine ⟨by omega, by omega, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hb' (by omega : 0 ≤ w)
  have hn := mul_nonneg (show 0 ≤ ((3 ^ d : ℕ) : ℤ) by positivity)
    (show 0 ≤ w - 1 by omega)
  have hp : w * (b : ℤ) % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
  have he := Int.emod_add_mul_ediv (w * (b : ℤ)) 2
  nlinarith only [hmul, hn, hp, he, hw', hR]

end LorentzMirror.Moments
