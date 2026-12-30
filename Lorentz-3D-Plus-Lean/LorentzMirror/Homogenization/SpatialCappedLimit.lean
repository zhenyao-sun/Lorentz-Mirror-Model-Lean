import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic

open Filter
open scoped Topology

namespace LorentzMirror.Homogenization

/-- A uniform discarded-height error allows the fixed-height
physical weak limit to be taken before the cap is removed. -/
theorem spatial_tendsto_of_cappedLimits {X : Type*} [SeminormedAddCommGroup X]
    (F : ℕ → X) (G : ℕ → ℕ → X) (g : ℕ → X) (a : X)
    (tail cost ε : ℕ → ℝ)
    (htail : Tendsto tail atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (herr : ∀ J, ∀ᶠ n in atTop, ‖F n - G J n‖ ≤ tail J + cost J * ε n)
    (hG : ∀ J, Tendsto (G J) atTop (𝓝 (g J))) (hg : Tendsto g atTop (𝓝 a)) :
    Tendsto F atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hδ' : 0 < δ/4 := div_pos hδ (by norm_num)
  have ht := htail.eventually_lt_const hδ'
  have hh := (Metric.tendsto_nhds.mp hg) (δ/4) hδ'
  obtain ⟨J,hJ,hgJ⟩ := (ht.and hh).exists
  have hεJ : Tendsto (fun n => cost J * ε n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε.const_mul (cost J)
  filter_upwards [herr J,hεJ.eventually_lt_const hδ',(Metric.tendsto_nhds.mp (hG J)) (δ/4) hδ']
    with n hF he hG'
  rw [dist_eq_norm] at hgJ hG' ⊢
  calc
    ‖F n - a‖ = ‖(F n - G J n) + (G J n - g J) + (g J - a)‖ := by
      congr 1
      abel
    _ ≤ ‖F n - G J n‖ + ‖G J n - g J‖ + ‖g J - a‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < δ := by linarith

end LorentzMirror.Homogenization
