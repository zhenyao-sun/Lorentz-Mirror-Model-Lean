import LorentzMirror.Affine.SourceEnergyBudgets
import LorentzMirror.Affine.SourceRouteScale

open Filter Set
open scoped Topology

namespace LorentzMirror.Affine.Raw

open Retention.ClippedProbeScale

noncomputable section

/-- The weighted residual pays at most a quadratic factor in the
mean number of marks in one kinetic block. -/
theorem sourceResidualMultiplier_le (n B L : ℕ) (s p : ℝ) (hs : 0 < s)
    (hm : 1 ≤ p*(B : ℝ)) (hL : (L : ℝ) ≤ 2*(p*(B : ℝ))) :
    (projectedCellCosts (n+3) L (s*p*(B : ℝ))).1 ≤
      (48+6912*((n+3 : ℕ) : ℝ)^2/s^2)*(p*(B : ℝ))^2 := by
  let m := p*(B : ℝ)
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hL' : (L : ℝ)+1 ≤ 3*m := by linarith
  calc
    _ ≤ 8*(2*m)*(3*m) + 128*((n+3 : ℕ) : ℝ)^2*(2*m)*(3*m)^3/(s*m)^2 := by
      dsimp only [projectedCellCosts]
      rw [mul_assoc s p]
      gcongr
    _ = _ := by
      field_simp [hs.ne',hm0.ne']
      ring

/-- In the source boxes every fixed power of the mean mark density is
absorbed by an arbitrarily small inverse power of p. -/
theorem eventually_source_mark_poly (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, (p*(box p : ℝ)+1)^j ≤ 4^j*p^(-ε) := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    logDensity_tendsto.eventually_ge_atTop 1, Affine.eventually_log_rpow_le (4*j : ℕ) hε]
    with p hp hH hlog
  let H := logDensity p
  have hm := (box_mul_bounds hp.1).2
  have h4 : 1 ≤ H^4 := one_le_pow₀ hH
  have hm0 : 0 ≤ p*(box p : ℝ)+1 := add_nonneg (mul_nonneg hp.1.le (Nat.cast_nonneg _)) (by norm_num)
  change p*(box p : ℝ) ≤ H^4+2*p at hm
  have hlog' : H^(4*j) ≤ p^(-ε) := by
    rwa [Real.rpow_natCast,abs_of_nonpos (Real.log_nonpos hp.1.le hp.2.le)] at hlog
  calc
    _ ≤ (4*H^4)^j := pow_le_pow_left₀ hm0 (by linarith only [hm,h4,hp.2]) _
    _ = 4^j*H^(4*j) := by rw [mul_pow,pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog' (by positivity)

/-- The rounded exploration depth still gives polynomial decay for the
ideal energy cutoff and the ideal residual contribution. -/
theorem sourceIdealCutoff_le {d : ℕ} (hd : 3 ≤ d) {p c : ℝ} (hp : 0 < p) :
    ((√(d : ℝ))⁻¹)^Affine.depth c p ≤
      (d : ℝ)^(1/2 : ℝ)*p^(c*Real.log (d : ℝ)/2) := by
  have hD : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast ((by decide : 1 ≤ 3).trans hd)
  calc
    _ = (d : ℝ)^(-(Affine.depth c p : ℝ)/2) := by
      rw [inv_pow,Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (by positivity),
        ← Real.rpow_neg (by positivity)]
      congr 1
      ring
    _ ≤ _ := Affine.depth_decay_bound hp hD

end
end LorentzMirror.Affine.Raw
