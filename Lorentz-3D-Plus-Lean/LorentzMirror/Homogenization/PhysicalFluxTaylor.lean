import LorentzMirror.Homogenization.PhysicalFluxRemainder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule

open Set MeasureTheory
open scoped Classical BigOperators Interval

namespace LorentzMirror.Homogenization

/-- On the unit parametrization of a physical jump segment, the
endpoint derivative trapezoid has the third-derivative error, while
the difference of the two endpoint directions has the
second-derivative error. -/
theorem jumpSegment_test_bounds (g dg : ℝ → ℝ) (M₂ M₃ : ℝ)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (dg t) t)
    (hdg : ContDiffOn ℝ 2 dg (Icc (0 : ℝ) 1))
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, |derivWithin dg (Icc (0 : ℝ) 1) t| ≤ M₂)
    (h₃ : ∀ t, |iteratedDerivWithin 2 dg (Icc (0 : ℝ) 1) t| ≤ M₃) :
    |g 1 - g 0 - (dg 0 + dg 1)/2| ≤ M₃/12 ∧ |dg 1 - dg 0| ≤ M₂ := by
  have hI : uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := uIcc_of_le zero_le_one
  have hIint : IntervalIntegrable dg volume 0 1 :=
    hdg.continuousOn.intervalIntegrable_of_Icc zero_le_one
  have hftc : (∫ t in (0 : ℝ)..1, dg t) = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by simpa only [hI] using hg) hIint
  constructor
  · have hh := trapezoidal_error_le_of_c2 (a := (0 : ℝ)) (b := 1)
      (by rwa [hI]) (fun t => by simpa only [hI] using h₃ t) (N := 1) (by decide)
    unfold trapezoidal_error at hh
    rw [trapezoidal_integral_one,hftc] at hh
    rw [abs_sub_comm]
    convert hh using 1 <;> ring
  · simpa only [Real.norm_eq_abs] using
      (norm_image_sub_le_of_norm_deriv_le_segment_01
        (hdg.differentiableOn (by decide : (2 : WithTop ℕ∞) ≠ 0))
        (fun t ht => by simpa only [Real.norm_eq_abs] using h₂ t (Ico_subset_Icc_self ht)))


open LorentzMirror.Moments

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (K : Finset (Site d)) (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω K s
local notation "G" => V.directed ω K O
local notation "Vertex" => V.Interior ω K ⊕ V.Terminal

/-- Apply the real smooth test along the unit parametrization of
one physical jump. The derivative inputs are the evaluations
along that segment, including its two directional endpoint tests.
The terminal cost is separated in the resulting bound. -/
theorem physicalHarmonicWalk_weakFlux_taylor_error (f : State d → ℂ)
    (hf : ∀ a, ‖f a‖ ≤ 1) (φ : Vertex → ℂ) (ψ : Fin d → Vertex → ℂ) (e : V.Arrow ω K O)
    (g dg : ℝ → ℝ) (M₂ M₃ : ℝ)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (dg t) t)
    (hdg : ContDiffOn ℝ 2 dg (Icc (0 : ℝ) 1))
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, |derivWithin dg (Icc (0 : ℝ) 1) t| ≤ M₂)
    (h₃ : ∀ t, |iteratedDerivWithin 2 dg (Icc (0 : ℝ) 1) t| ≤ M₃)
    (hφx : φ ((G).tail e) = (g 0 : ℂ)) (hφy : φ ((G).head e) = (g 1 : ℂ))
    (hψx : physicalDirectionalTest V ω K s ψ e ((G).tail e) = (dg 0 : ℂ))
    (hψy : physicalDirectionalTest V ω K s ψ e ((G).head e) = (dg 1 : ℂ)) :
    let u := physicalHarmonicWalk V ω K s f
    let u₀ : Vertex → ℂ := Sum.elim (fun x => u (.inl x)) (fun _ => 0)
    let x := (G).tail e
    let y := (G).head e
    ‖(φ y - φ x) * (u y + u x) -
      (∑ i, ((G).gradient (V.coordinate ω K i) e : ℂ) *
        (ψ i y * u₀ y + ψ i x * u₀ x))‖ ≤
      M₃/6 + (M₂/2) * ‖u x-u y‖ +
        |dg 0| * x.elim (fun _ => 0) (fun _ => 1) +
        |dg 1| * y.elim (fun _ => 0) (fun _ => 1) := by
  intro u u₀ x y
  have h := physicalHarmonicWalk_weakFlux_endpoint_error V ω K s f hf φ ψ e
  dsimp only at h
  rw [hφx,hφy,hψx,hψy] at h
  rw [hφx,hφy]
  refine h.trans ?_
  obtain ⟨hg₁,hg₂⟩ := jumpSegment_test_bounds g dg M₂ M₃ hg hdg h₂ h₃
  have hp : ‖(g 1 : ℂ) - (g 0 : ℂ) - ((dg 0 : ℂ) + (dg 1 : ℂ))/2‖ =
      |g 1 - g 0 - (dg 0 + dg 1)/2| := by
    rw [← Complex.ofReal_sub,← Complex.ofReal_add,← Complex.ofReal_ofNat,← Complex.ofReal_div,
      ← Complex.ofReal_sub,Complex.norm_real]
    rfl
  have hq : ‖((dg 1 : ℂ) - (dg 0 : ℂ))/2‖ ≤ M₂/2 := by
    rw [← Complex.ofReal_sub,← Complex.ofReal_ofNat,← Complex.ofReal_div,Complex.norm_real,
      Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right hg₂ (by norm_num)
  rw [hp,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (add_le_add (add_le_add (by linarith) (mul_le_mul_of_nonneg_right hq (norm_nonneg _)))
    le_rfl) le_rfl

end LorentzMirror.Homogenization
