import LorentzMirror.Affine.FullBoxKineticErrors
import LorentzMirror.Affine.PhysicalFaceFourth

open Filter Set
open scoped Classical Topology

namespace LorentzMirror.Affine

/-- Taking a square root of the physical coupling-failure bound
preserves the exact (1/40) exponent in the variance comparison. -/
theorem sqrt_physical_failure_power {p δ A : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A)
    (h : δ ≤ A * p^(1/20 : ℝ)) :
    √δ ≤ √A * p^(1/40 : ℝ) := by
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul hA,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp]
  norm_num

/-- The second root from weighted face Hölder gives exactly the
(1/80) power, with no independence assumption on the route weight. -/
theorem weighted_face_failure_power {p δ A T J Q : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A)
    (h : δ ≤ A * p^(1/20 : ℝ)) :
    √(√T * √J) * √(√δ * √Q) ≤
      (√(√T * √J) * √(√A * √Q)) * p^(1/80 : ℝ) := by
  calc
    _ ≤ √(√T * √J) * √((√A * p^(1/40 : ℝ)) * √Q) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (sqrt_physical_failure_power hp hA h)
        (Real.sqrt_nonneg _))
    _ = _ := by
      rw [show √A * p^(1/40 : ℝ) * √Q = (√A*√Q)*p^(1/40 : ℝ) by ring,
        Real.sqrt_mul (by positivity : 0 ≤ √A * √Q), ← mul_assoc]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp]
      norm_num

/-- The depth choice in the affine error budget leaves positive
slack against both the geometric mixing term and the routed-face cost. -/
theorem eventual_affine_error_envelope {c C D a : ℝ} (hc : 0 ≤ c) (hC : 1 ≤ C)
    (hD : 1 ≤ D) (hsmall : c*Real.log C < 1/160)
    (ha : a < min (1/160 : ℝ) (c*Real.log D/2)) (r : ℝ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      D^(-(depth c p : ℝ)/2) + p +
        C^depth c p * |Real.log p|^r * p^(1/80 : ℝ) ≤
          (D^(1/2 : ℝ) + 2) * p^a := by
  have ha1 := ha.trans_le (min_le_left _ _)
  have haD := ha.trans_le (min_le_right _ _)
  have hg : a < 1/80 - c*Real.log C := by linarith
  have hp1 : ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
  filter_upwards [eventually_exploration_power r hc hC hg, hp1,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with p hex hp1 hp
  have hp0 : 0 < p := hp
  have hdecay := (depth_decay_bound hp0 hD).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp0 hp1 haD.le) (by positivity))
  have hp' : p ≤ p^a := by
    have hh := Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (show a ≤ 1 by linarith)
    simpa only [Real.rpow_one] using hh
  linarith [hdecay,hp',hex]

end LorentzMirror.Affine
