import LorentzMirror.Affine.CubeTerminalDensity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine

open Moments DirectedNetwork

/-- Cauchy–Schwarz for two nonnegative functions under a finite law. -/
theorem integral_sqrt_product_le {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (a b : Ω → ℝ) (ha : ∀ o, 0 ≤ a o) (hb : ∀ o, 0 ≤ b o) :
    (∫ o, √(a o) * √(b o) ∂μ) ≤ √(∫ o, a o ∂μ) * √(∫ o, b o ∂μ) := by
  let f (o : Ω) := √(μ.real {o}) * √(a o)
  let g (o : Ω) := √(μ.real {o}) * √(b o)
  have hm (o : Ω) : 0 ≤ μ.real {o} := ENNReal.toReal_nonneg
  have hfg (o : Ω) : f o * g o = μ.real {o} * (√(a o) * √(b o)) := by
    calc
      _ = (√(μ.real {o}))^2 * (√(a o) * √(b o)) := by dsimp [f,g]; ring
      _ = _ := by rw [Real.sq_sqrt (hm o)]
  have hf (o : Ω) : (f o)^2 = μ.real {o} * a o := by
    simp [f,mul_pow,Real.sq_sqrt (hm o),Real.sq_sqrt (ha o)]
  have hg (o : Ω) : (g o)^2 = μ.real {o} * b o := by
    simp [g,mul_pow,Real.sq_sqrt (hm o),Real.sq_sqrt (hb o)]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simp only [hfg,hf,hg] at h
  have hh := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (Finset.sum_nonneg (fun o _ => mul_nonneg (hm o) (ha o)))] at hh
  have hint (v : Ω → ℝ) : Integrable v μ := (SimpleFunc.ofFinite _).integrable_of_isFiniteMeasure
  simp only [integral_fintype (hint a),integral_fintype (hint b),
    integral_fintype (hint (fun o => √(a o) * √(b o))),smul_eq_mul]
  exact (le_abs_self _).trans hh

/-- Normalized boundary contribution on actual cube samples. The cut
marginal may be shared with marks, matchings, path signs, or auxiliary
randomness. The upper bound factors into the terminal density and a
global fourth moment of the actual edge weights. -/
theorem normalized_boundaryWeights_le {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (d s : ℕ) (p : ℝ) (hp : 0 < p) (rate : I)
    (cut : Ω → CutSample (cube d s)) (hcut : μ.map cut = cutLaw (cube d s) rate)
    (ω : Ω → Environment d) (core : Ω → Finset (Site d))
    (O : ∀ o, (sampleVolume (cube d s) (cut o)).Orientation (ω o) (core o))
    (w : ∀ o, (sampleVolume (cube d s) (cut o)).Arrow (ω o) (core o) (O o) → ℝ) :
    let sites := cube d s
    let G (o : Ω) := (sampleVolume sites (cut o)).directed (ω o) (core o) (O o)
    (∫ o, ∑ e ∈ (G o).boundaryEdges, (w o e)^2 ∂μ) / (p * sites.card) ≤
      (√((exteriorPortCount sites : ℝ) / sites.card + (2*d : ℕ) * (rate : ℝ)) *
        √((∫ o, ∑ e, (w o e)^4 ∂μ) / (sites.card : ℝ))) / p := by
  let sites := cube d s
  let G (o : Ω) := (sampleVolume sites (cut o)).directed (ω o) (core o) (O o)
  let count (o : Ω) : ℝ := Fintype.card (sampleVolume sites (cut o)).Terminal
  let fourth (o : Ω) : ℝ := ∑ e, (w o e)^4
  let boundary (o : Ω) := ∑ e ∈ (G o).boundaryEdges, (w o e)^2
  let n : ℝ := sites.card
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hcount (o : Ω) : 0 ≤ count o := Nat.cast_nonneg _
  have hfourth (o : Ω) : 0 ≤ fourth o := by
    dsimp [fourth]
    exact Finset.sum_nonneg fun e _ => by
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul]
      exact sq_nonneg _
  have hbound (o : Ω) : boundary o ≤ √(count o) * √(fourth o) := by
    have h := CutVolume.boundaryWeight_sq_le_terminalCount (sampleVolume sites (cut o)) (ω o)
      (core o) (O o) (w o)
    have ht : 0 ≤ boundary o := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq ht,Real.sqrt_mul (hcount o)] at hs
    exact hs
  have hi (v : Ω → ℝ) : Integrable v μ := (SimpleFunc.ofFinite _).integrable_of_isFiniteMeasure
  have hterm : (∫ o, count o ∂μ) =
      ∫ c : CutSample sites, (Fintype.card (sampleVolume sites c).Terminal : ℝ) ∂cutLaw sites rate := by
    let v (c : CutSample sites) : ℝ := Fintype.card (sampleVolume sites c).Terminal
    have hv : StronglyMeasurable v := (SimpleFunc.ofFinite v).stronglyMeasurable
    have hf : Measurable cut := measurable_of_countable cut
    rw [← hcut, integral_map hf.aemeasurable hv.aestronglyMeasurable]
  have hdensity := (congrArg (fun x : ℝ => x / n) hterm).le.trans
    (cube_expected_terminal_density_le d s rate)
  change (∫ o, boundary o ∂μ) / (p*n) ≤ _
  have hpv : 0 ≤ p*n := mul_nonneg hp.le hn
  calc
    _ ≤ (∫ o, √(count o) * √(fourth o) ∂μ) / (p*n) :=
      div_le_div_of_nonneg_right (integral_mono (hi _) (hi _) hbound) hpv
    _ ≤ (√(∫ o, count o ∂μ) * √(∫ o, fourth o ∂μ)) / (p*n) :=
      div_le_div_of_nonneg_right (integral_sqrt_product_le μ count fourth hcount hfourth) hpv
    _ = (√((∫ o, count o ∂μ) / n) * √((∫ o, fourth o ∂μ) / n)) / p := by
      rw [Real.sqrt_div (integral_nonneg hcount),Real.sqrt_div (integral_nonneg hfourth),
        div_mul_div_comm, ← sq, Real.sq_sqrt hn,div_div,mul_comm n p]
    _ ≤ _ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdensity)
        (Real.sqrt_nonneg _)) hp.le

end LorentzMirror.Affine
