import LorentzMirror.Affine.OriginalMidpointScore
import LorentzMirror.Affine.FacePairComparison
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

open MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem nonneg_L2_pair {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[μ] g) :
    (∫ x, f x * g x ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have hh : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hh hf0 hg0
    (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h

/-- Compare the quadratic payoffs of a physical and an ideal score on
their joint measure, assuming equality on the certified successful
event. The bound uses the failure mass and the actual squared
payoff discrepancy. It also applies to centered two-root products. -/
theorem affine_score_coupling_error [IsFiniteMeasure μ]
    (X Y : Ω → ℝ) (bad : Set Ω) (hbad : MeasurableSet bad)
    (hX : Integrable X μ) (hY : Integrable Y μ)
    (hm : MemLp (fun x => X x - Y x) 2 μ)
    (hs : ∀ᵐ x ∂μ, x ∉ bad → X x = Y x) :
    |(∫ x, X x ∂μ) - ∫ x, Y x ∂μ| ≤
      √(μ.real bad) * √(∫ x, (X x - Y x)^2 ∂μ) := by
  let I := bad.indicator (fun _ : Ω => (1 : ℝ))
  have hi : MemLp I 2 μ := (memLp_const 1).indicator hbad.nullMeasurableSet
  have hi0 : 0 ≤ᵐ[μ] I := ae_of_all _ fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hm0 : 0 ≤ᵐ[μ] (fun x => |X x - Y x|) := ae_of_all _ fun _ => abs_nonneg _
  have h := nonneg_L2_pair hi hm.norm hi0 hm0
  have he : (∫ x, I x ^ 2 ∂μ) = μ.real bad := by
    have hp : (fun x => I x^2) = I := by
      funext x
      by_cases hx : x ∈ bad <;> simp [I,hx]
    rw [hp, integral_indicator hbad, setIntegral_const, smul_eq_mul, mul_one]
  have hdiff : (fun x => |X x - Y x|) =ᵐ[μ] fun x => I x * |X x - Y x| := by
    filter_upwards [hs] with x hx
    by_cases hxb : x ∈ bad
    · simp [I,hxb]
    · simp [I,hxb,hx hxb]
  rw [he] at h
  simp only [Real.norm_eq_abs,sq_abs] at h
  rw [← integral_sub hX hY]
  exact (abs_integral_le_integral_abs).trans ((le_of_eq (integral_congr_ae hdiff)).trans h)

/-- The weighted face term uses the fourth moments of the actual
routing weight and the physical centered flux, together with its
second moment from the two-root comparison. -/
theorem annealed_weighted_face_error (W U : Ω → ℝ)
    (hW : 0 ≤ᵐ[μ] W) (hW2 : MemLp (fun x => W x^2) 2 μ)
    (hU : MemLp U 2 μ) (hU2 : MemLp (fun x => U x^2) 2 μ)
    (hWU : MemLp (fun x => W x * |U x|) 2 μ) :
    (∫ x, W x * U x^2 ∂μ) ≤
      √(√(∫ x, W x^4 ∂μ) * √(∫ x, U x^4 ∂μ)) * √(∫ x, U x^2 ∂μ) := by
  have h₁ := nonneg_L2_pair hWU hU.norm
    (hW.mono fun x hx => mul_nonneg hx (abs_nonneg _))
    (ae_of_all _ fun x => abs_nonneg (U x))
  have h₂ := nonneg_L2_pair hW2 hU2
    (ae_of_all _ fun x => sq_nonneg (W x)) (ae_of_all _ fun x => sq_nonneg (U x))
  simp only [← pow_mul] at h₂
  norm_num at h₂
  simp only [Real.norm_eq_abs,mul_pow,sq_abs] at h₁
  simp only [mul_assoc, ← pow_two, sq_abs] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _))

theorem holder_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  constructor
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem integrable_four {f : Ω → ℝ} (h : MemLp f 4 μ) :
    Integrable (fun x => f x^4) μ := by
  have hh := h.integrable_norm_pow (p := 4) (by decide)
  have he (x : Ω) : ‖f x‖^4 = f x^4 := by
    rw [Real.norm_eq_abs]
    calc
      _ = (|f x|^2)^2 := by rw [← pow_mul]
      _ = _ := by rw [sq_abs, ← pow_mul]
  simpa only [he] using hh

/-- The variance and energy summands in the bulk are actual squared
scores. Their bad-event comparison requires fourth moments of the
two unsquared scores on the very same joint measure. -/
theorem annealed_bulk_squared_score_error [IsFiniteMeasure μ]
    (X Y : Ω → ℝ) (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ)
    (bad : Set Ω) (hb : MeasurableSet bad) (hs : ∀ᵐ x ∂μ, x ∉ bad → X x = Y x) :
    |(∫ x, X x^2 ∂μ) - ∫ x, Y x^2 ∂μ| ≤
      √(μ.real bad) * √(2*((∫ x, X x^4 ∂μ) + ∫ x, Y x^4 ∂μ)) := by
  letI : ENNReal.HolderTriple 4 4 2 := holder_four_four_two
  have hx : MemLp (fun x => X x^2) 2 μ := by
    simpa only [pow_two] using hX.fun_mul hX
  have hy : MemLp (fun x => Y x^2) 2 μ := by
    simpa only [pow_two] using hY.fun_mul hY
  have hisq (f : Ω → ℝ) (hf : MemLp f 2 μ) : Integrable (fun x => f x^2) μ := by
    simpa only [Nat.cast_ofNat, Real.norm_eq_abs, sq_abs] using hf.integrable_norm_pow (p := 2) (by decide)
  have hdiff : MemLp (fun x => X x^2 - Y x^2) 2 μ := hx.sub hy
  have h := affine_score_coupling_error (fun x => X x^2) (fun x => Y x^2)
    bad hb (hx.integrable (by norm_num)) (hy.integrable (by norm_num)) hdiff
    (hs.mono (fun x hh hx => by rw [hh hx]))
  apply h.trans
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (Real.sqrt_nonneg _)
  have hX4 := integrable_four hX
  have hY4 := integrable_four hY
  rw [← integral_add hX4 hY4, ← integral_const_mul]
  apply integral_mono (hisq _ hdiff) ((hX4.add hY4).const_mul 2)
  intro x
  dsimp
  nlinarith only [sq_nonneg (X x^2 + Y x^2)]

/-- Two sampled centered face scores have a square-integrable product
as soon as each has a fourth moment, even though the scores use the
same environment and padded coupling. -/
theorem annealed_face_product_L2 {X₁ X₂ Y₁ Y₂ : Ω → ℝ}
    (hX₁ : MemLp X₁ 4 μ) (hX₂ : MemLp X₂ 4 μ)
    (hY₁ : MemLp Y₁ 4 μ) (hY₂ : MemLp Y₂ 4 μ) :
    MemLp (fun x => X₁ x * X₂ x - Y₁ x * Y₂ x) 2 μ := by
  letI : ENNReal.HolderTriple 4 4 2 := holder_four_four_two
  exact (hX₁.fun_mul hX₂).sub (hY₁.fun_mul hY₂)


/-- Bound the squared discrepancy of the actual and ideal pair products
by the four marginal fourth moments under the very same joint law. -/
theorem annealed_face_product_discrepancy_le {X₁ X₂ Y₁ Y₂ : Ω → ℝ}
    (hX₁ : MemLp X₁ 4 μ) (hX₂ : MemLp X₂ 4 μ) (hY₁ : MemLp Y₁ 4 μ) (hY₂ : MemLp Y₂ 4 μ) :
    (∫ z, (X₁ z * X₂ z - Y₁ z * Y₂ z)^2 ∂μ) ≤
      (∫ z, X₁ z ^ 4 ∂μ) + (∫ z, X₂ z ^ 4 ∂μ) +
        (∫ z, Y₁ z ^ 4 ∂μ) + (∫ z, Y₂ z ^ 4 ∂μ) := by
  have hL2 := annealed_face_product_L2 hX₁ hX₂ hY₁ hY₂
  have hI : Integrable (fun z => (X₁ z * X₂ z - Y₁ z * Y₂ z)^2) μ := by
    simpa only [Nat.cast_ofNat, Real.norm_eq_abs, sq_abs] using
      hL2.integrable_norm_pow (p := 2) (by decide)
  have h1 := integrable_four hX₁
  have h2 := integrable_four hX₂
  have h3 := integrable_four hY₁
  have h4 := integrable_four hY₂
  let f := (((fun z => X₁ z^4) + (fun z => X₂ z^4)) + (fun z => Y₁ z^4)) + (fun z => Y₂ z^4)
  calc
    _ ≤ ∫ z, f z ∂μ := by
      refine integral_mono hI (((h1.add h2).add h3).add h4) fun z => ?_
      change (X₁ z*X₂ z-Y₁ z*Y₂ z)^2 ≤ X₁ z^4+X₂ z^4+Y₁ z^4+Y₂ z^4
      nlinarith only [sq_nonneg (X₁ z*X₂ z+Y₁ z*Y₂ z),
        sq_nonneg ((X₁ z)^2-(X₂ z)^2), sq_nonneg ((Y₁ z)^2-(Y₂ z)^2)]
    _ = (∫ z, X₁ z^4 + X₂ z^4 + Y₁ z^4 ∂μ) + ∫ z, Y₂ z^4 ∂μ :=
      integral_add ((h1.add h2).add h3) h4
    _ = ((∫ z, X₁ z^4 + X₂ z^4 ∂μ) + ∫ z, Y₁ z^4 ∂μ) + ∫ z, Y₂ z^4 ∂μ :=
      congrArg (fun t => t + ∫ z, Y₂ z^4 ∂μ) (integral_add (h1.add h2) h3)
    _ = _ := by rw [integral_add h1 h2]

end LorentzMirror.Affine
