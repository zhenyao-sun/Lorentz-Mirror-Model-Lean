import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Ring

open Filter Set
open scoped Topology

namespace LorentzMirror.Affine

/-- The logarithmic exploration depth at fixed dilute density. -/
noncomputable def depth (c p : ℝ) : ℕ := ⌊c * (-Real.log p)⌋₊

/-- A geometric-in-depth cost reduces the available power by exactly
`c * log C`. -/
theorem depth_growth_bound {p c C : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hc : 0 ≤ c) (hC : 1 ≤ C) :
    C ^ depth c p ≤ p ^ (-(c * Real.log C)) := by
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hn : 0 ≤ c * (-Real.log p) :=
    mul_nonneg hc (neg_nonneg.mpr (Real.log_nonpos hp.le hp1))
  have hf : (depth c p : ℝ) ≤ c * (-Real.log p) := Nat.floor_le hn
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hC0, Real.rpow_def_of_pos hp]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ Real.log C * (c * (-Real.log p)) :=
      mul_le_mul_of_nonneg_left hf (Real.log_nonneg hC)
    _ = _ := by ring

/-- The single lost unit from rounding the exploration depth costs a fixed
factor in the geometric decay term. -/
theorem depth_decay_bound {p c D : ℝ} (hp : 0 < p) (hD : 1 ≤ D) :
    D ^ (-(depth c p : ℝ) / 2) ≤
      D ^ (1 / 2 : ℝ) * p ^ (c * Real.log D / 2) := by
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hf : c * (-Real.log p) < (depth c p : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [Real.rpow_def_of_pos hD0, Real.rpow_def_of_pos hD0,
    Real.rpow_def_of_pos hp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ Real.log D * ((1 + c * Real.log p) / 2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg hD)
      linarith
    _ = _ := by ring

/-- At small positive density a fixed logarithmic factor can be absorbed in
any positive power of slack. -/
theorem eventually_log_rpow_le {δ : ℝ} (r : ℝ) (hδ : 0 < δ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, |Real.log p| ^ r ≤ p ^ (-δ) := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero r (neg_neg_of_pos hδ)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with p hp hp0
  simpa only [Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (Real.log p)) _),
    abs_of_nonneg (Real.rpow_nonneg (mem_Ioi.mp hp0).le _)] using hp

/-- The cost of a logarithmic-depth exploration times a fixed log moment
factor still has a positive power bound if `beta > c * log C`. -/
theorem eventually_exploration_power {c C beta gamma : ℝ} (r : ℝ)
    (hc : 0 ≤ c) (hC : 1 ≤ C) (hgap : gamma < beta - c * Real.log C) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, C ^ depth c p * |Real.log p| ^ r * p ^ beta ≤ p ^ gamma := by
  let δ := beta - c * Real.log C - gamma
  have hδ : 0 < δ := sub_pos.mpr hgap
  have hp1 : ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
  filter_upwards [eventually_log_rpow_le r hδ, self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    hp1] with p hlog hp hp1
  have hp0 : 0 < p := mem_Ioi.mp hp
  calc
    _ ≤ (p ^ (-(c * Real.log C)) * p ^ (-δ)) * p ^ beta :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (depth_growth_bound hp0 hp1 hc hC) hlog
          (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hp0.le _))
        (Real.rpow_nonneg hp0.le _)
    _ = _ := by
      rw [← Real.rpow_add hp0, ← Real.rpow_add hp0]
      congr 1
      dsimp [δ]
      ring

end LorentzMirror.Affine
