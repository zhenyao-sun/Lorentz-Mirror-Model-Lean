import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

open Filter MeasureTheory
open scoped BigOperators Topology

namespace LorentzMirror.Homogenization

/-- Iterate the conditional one-increment limit with earlier increment
phases as the test. The initial factor may be the indicator of the
prescribed initial velocity, so it is carried through every replacement. -/
theorem increment_product_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (initial : ℕ → Ω → ℂ) (phase : ℕ → ℕ → Ω → ℂ) (gaussian : ℕ → ℂ)
    (mass : ℂ) (hbase : Tendsto (fun n => ∫ ω, initial n ω ∂μ) atTop (𝓝 mass))
    (hi : ∀ n k, Integrable (fun ω => initial n ω * ∏ j ∈ Finset.range k, phase n j ω) μ)
    (hstep : ∀ k, Tendsto (fun n => ∫ ω,
      (initial n ω * ∏ j ∈ Finset.range k, phase n j ω) *
        (phase n k ω - gaussian k) ∂μ) atTop (𝓝 0)) :
    ∀ k, Tendsto (fun n => ∫ ω, initial n ω * ∏ j ∈ Finset.range k, phase n j ω ∂μ)
      atTop (𝓝 (mass * ∏ j ∈ Finset.range k, gaussian j)) := by
  intro k
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    let earlier (n : ℕ) (ω : Ω) := initial n ω * ∏ j ∈ Finset.range k, phase n j ω
    let error (n : ℕ) (ω : Ω) := earlier n ω * (phase n k ω - gaussian k)
    have hprev (n : ℕ) (ω : Ω) :
        initial n ω * ∏ j ∈ Finset.range (k + 1), phase n j ω =
          error n ω + earlier n ω * gaussian k := by
      rw [Finset.prod_range_succ]
      dsimp [error, earlier]
      ring
    have herror (n : ℕ) : Integrable (error n) μ := by
      have h := (hi n (k + 1)).sub ((hi n k).mul_const (gaussian k))
      refine h.congr ?_
      filter_upwards with ω
      change initial n ω * (∏ j ∈ Finset.range (k + 1), phase n j ω) -
        earlier n ω * gaussian k = _
      rw [hprev, add_sub_cancel_right]
    have hs (n : ℕ) :
        (∫ ω, initial n ω * ∏ j ∈ Finset.range (k + 1), phase n j ω ∂μ) =
        (∫ ω, error n ω ∂μ) + (∫ ω, earlier n ω ∂μ) * gaussian k := by
      simp_rw [hprev]
      rw [integral_add (herror n) ((hi n k).mul_const (gaussian k)), integral_mul_const]
    rw [Finset.prod_range_succ, ← mul_assoc]
    have h := ((hstep k).add (ih.mul_const (gaussian k))).congr (fun n => (hs n).symm)
    simpa only [zero_add] using h

end LorentzMirror.Homogenization
