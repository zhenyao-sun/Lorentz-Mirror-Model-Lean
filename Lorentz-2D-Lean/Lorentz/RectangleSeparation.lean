module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.Geometry

open Complex

private theorem no_continuous_circle_lift (f : C(Circle, ℝ))
    (hf : ∀ z, Circle.exp (f z) = z) : False := by
  let g : C(ℝ, ℝ) := ⟨fun t ↦ f (Circle.exp t) - f 1, by fun_prop⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hg : Circle.exp ∘ g = Circle.exp := by
    funext t
    simp [g, Circle.exp_sub, hf]
  obtain ⟨G, _, hu⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    Circle.exp (0 : ℝ) 0 (by rfl)
  have hEq := (hu g ⟨hg0, hg⟩).trans (hu (ContinuousMap.id ℝ) ⟨rfl, rfl⟩).symm
  have hperiod : Circle.exp (2 * Real.pi) = 1 := by
    have h := Circle.periodic_exp 0
    rw [zero_add, Circle.exp_zero] at h
    exact h
  have h := DFunLike.congr_fun hEq (2 * Real.pi)
  change f (Circle.exp (2 * Real.pi)) - f 1 = 2 * Real.pi at h
  rw [hperiod, sub_self] at h
  linarith [Real.pi_pos]

/-- The closed complex square with real and imaginary coordinates in `[-1,1]`. -/
def rectangleSquare : Set ℂ := {z | |z.re| ≤ 1 ∧ |z.im| ≤ 1}

private theorem rectangleSquare_convex : Convex ℝ rectangleSquare := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  change |(a • x + b • y).re| ≤ 1 ∧ |(a • x + b • y).im| ≤ 1
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have hbound (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |a * u + b * v| ≤ 1 := by
    calc
      _ ≤ |a * u| + |b * v| := abs_add_le _ _
      _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = 1 := by simpa using hab
  exact ⟨hbound _ _ hx₁ hy₁, hbound _ _ hx₂ hy₂⟩

private noncomputable def squareRadius (z : ℂ) : ℝ := max |z.re| |z.im|

private theorem continuous_squareRadius : Continuous squareRadius := by
  unfold squareRadius
  exact Complex.continuous_re.abs.max Complex.continuous_im.abs

private theorem squareRadius_le_one (z : rectangleSquare) : squareRadius z ≤ 1 :=
  max_le z.property.1 z.property.2

private theorem squareRadius_pos {z : ℂ} (hz : z ≠ 0) : 0 < squareRadius z := by
  by_contra! h
  have h₁ := (le_max_left |z.re| |z.im|).trans h
  have h₂ := (le_max_right |z.re| |z.im|).trans h
  apply hz
  apply Complex.ext <;> simp_all [abs_nonpos_iff]

private theorem scaled_mem_square (z : ℂ) {r : ℝ} (hr : 0 < r) (h : squareRadius z ≤ r) :
    r⁻¹ • z ∈ rectangleSquare := by
  change |(r⁻¹ • z).re| ≤ 1 ∧ |(r⁻¹ • z).im| ≤ 1
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, inv_mul_eq_div, abs_div, abs_of_pos hr]
  exact ⟨(div_le_one hr).mpr ((le_max_left _ _).trans h),
     (div_le_one hr).mpr ((le_max_right _ _).trans h)⟩

private noncomputable def normalizeCircle (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨‖z‖⁻¹ • z, by
    change ‖z‖⁻¹ • z ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

private theorem normalizeCircle_scale (z : Circle) {a : ℝ} (ha : 0 < a) (hn : a • (z : ℂ) ≠ 0) :
    normalizeCircle (a • (z : ℂ)) hn = z := by
  apply Subtype.ext
  change ‖a • (z : ℂ)‖⁻¹ • (a • (z : ℂ)) = (z : ℂ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, Circle.norm_coe, mul_one,
    smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

/-- The two-dimensional signed intermediate value theorem for perpendicular
strips, including non-strict inequalities on all four sides. -/
theorem rectangle_signed_zero (F : C(rectangleSquare, ℂ))
    (left : ∀ z : rectangleSquare, (z : ℂ).re = -1 → (F z).re ≤ 0)
    (right : ∀ z : rectangleSquare, (z : ℂ).re = 1 → 0 ≤ (F z).re)
    (bottom : ∀ z : rectangleSquare, (z : ℂ).im = -1 → (F z).im ≤ 0)
    (top : ∀ z : rectangleSquare, (z : ℂ).im = 1 → 0 ≤ (F z).im) : ∃ z, F z = 0 := by
  by_contra! hF
  have hcenter : (0 : ℂ) ∈ rectangleSquare := by norm_num [rectangleSquare]
  let : ContractibleSpace rectangleSquare := rectangleSquare_convex.contractibleSpace ⟨0, hcenter⟩
  let : LocallyPathConnectedSpace rectangleSquare := rectangleSquare_convex.locallyPathConnectedSpace
  let r (z : rectangleSquare) := squareRadius z
  let m (z : rectangleSquare) := max (r z) (1/2 : ℝ)
  have hm (z) : 0 < m z := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let w (z : rectangleSquare) : rectangleSquare :=
    ⟨(m z)⁻¹ • (z : ℂ), scaled_mem_square z (hm z) (le_max_left _ _)⟩
  let l (z : rectangleSquare) := max (2 * r z - 1) 0
  have hl₁ (z) : l z ≤ 1 := max_le (by linarith [squareRadius_le_one z]) (by norm_num)
  let H (z : rectangleSquare) : ℂ := (1 - l z) • F (w z) + l z • (w z : ℂ)
  have hH (z) : H z ≠ 0 := by
    intro hz
    by_cases hr : r z ≤ 1/2
    · have hl : l z = 0 := max_eq_right (by linarith)
      exact hF (w z) (by simpa [H, hl] using hz)
    · have hr' : 1/2 < r z := lt_of_not_ge hr
      have hl : 0 < l z := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hw : squareRadius (w z) = 1 := by
        have he : m z = r z := max_eq_left hr'.le
        change max |((m z)⁻¹ • (z : ℂ)).re| |((m z)⁻¹ • (z : ℂ)).im| = 1
        simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr (hm z))]
        rw [← mul_max_of_nonneg _ _ (inv_nonneg.mpr (hm z).le)]
        change (m z)⁻¹ * r z = 1
        rw [← he, inv_mul_cancel₀ (hm z).ne']
      have hx := congrArg Complex.re hz
      have hy := congrArg Complex.im hz
      simp only [H, Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.zero_re] at hx
      simp only [H, Complex.add_im, Complex.smul_im, smul_eq_mul, Complex.zero_im] at hy
      rcases max_cases |(w z : ℂ).re| |(w z : ℂ).im| with h | h
      · have habs : |(w z : ℂ).re| = 1 := h.1.symm.trans hw
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with ht | ht
        · have hp := mul_nonneg (sub_nonneg.mpr (hl₁ z)) (right (w z) ht)
          rw [ht, mul_one] at hx
          linarith
        · have hp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hl₁ z)) (left (w z) ht)
          rw [ht, mul_neg_one] at hx
          linarith
      · have habs : |(w z : ℂ).im| = 1 := h.1.symm.trans hw
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with ht | ht
        · have hp := mul_nonneg (sub_nonneg.mpr (hl₁ z)) (top (w z) ht)
          rw [ht, mul_one] at hy
          linarith
        · have hp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hl₁ z)) (bottom (w z) ht)
          rw [ht, mul_neg_one] at hy
          linarith
  have hcᵣ : Continuous r := continuous_squareRadius.comp continuous_subtype_val
  have hcₘ : Continuous m := hcᵣ.max continuous_const
  have hcw : Continuous w := (Continuous.smul (hcₘ.inv₀ (fun z ↦ (hm z).ne')) continuous_subtype_val).subtype_mk _
  have hcₗ : Continuous l := by dsimp [l]; fun_prop
  have hcH : Continuous H := by dsimp [H]; fun_prop
  let G : C(rectangleSquare, Circle) := ⟨fun z ↦ normalizeCircle (H z) (hH z), by
    change Continuous (fun z ↦ (⟨‖H z‖⁻¹ • H z, _⟩ : Circle))
    exact ((hcH.norm.inv₀ (fun z ↦ norm_ne_zero_iff.mpr (hH z))).smul hcH).subtype_mk _⟩
  let boundary (z : Circle) : rectangleSquare :=
    ⟨(squareRadius z)⁻¹ • (z : ℂ), scaled_mem_square z (squareRadius_pos z.coe_ne_zero) le_rfl⟩
  have hcb : Continuous boundary := by
    have hc : Continuous (fun z : Circle ↦ (z : ℂ)) := continuous_subtype_val
    exact (((continuous_squareRadius.comp hc).inv₀ (fun z ↦ (squareRadius_pos z.coe_ne_zero).ne')).smul hc).subtype_mk _
  have hrb (z : Circle) : r (boundary z) = 1 := by
    change max |(((squareRadius z)⁻¹) • (z : ℂ)).re| |(((squareRadius z)⁻¹) • (z : ℂ)).im| = 1
    have hp := squareRadius_pos z.coe_ne_zero
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp)]
    rw [← mul_max_of_nonneg _ _ (inv_nonneg.mpr hp.le)]
    exact inv_mul_cancel₀ hp.ne'
  have hGb (z : Circle) : G (boundary z) = z := by
    have hwb : w (boundary z) = boundary z := by
      apply Subtype.ext
      change (max (r (boundary z)) (1/2 : ℝ))⁻¹ • ((boundary z : rectangleSquare) : ℂ) = _
      rw [hrb]
      norm_num
    have hlb : l (boundary z) = 1 := by dsimp only [l]; rw [hrb]; norm_num
    have hHb : H (boundary z) = (squareRadius z)⁻¹ • (z : ℂ) := by
      change (1 - l (boundary z)) • F (w (boundary z)) + l (boundary z) • (w (boundary z) : ℂ) = _
      rw [hlb, hwb, sub_self, zero_smul, zero_add, one_smul]
    have hn : (squareRadius z)⁻¹ • (z : ℂ) ≠ 0 := hHb ▸ hH (boundary z)
    have hnorm := congrArg (fun c : Circle ↦ (c : ℂ))
      (normalizeCircle_scale z (inv_pos.mpr (squareRadius_pos z.coe_ne_zero)) hn)
    apply Circle.ext
    change ‖H (boundary z)‖⁻¹ • H (boundary z) = (z : ℂ)
    rw [hHb]
    exact hnorm
  let base : rectangleSquare := ⟨0,hcenter⟩
  obtain ⟨lift, hlift, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    G base ((G base : ℂ).arg) (Circle.exp_arg (G base))
  apply no_continuous_circle_lift (lift.comp ⟨boundary, hcb⟩)
  intro z
  exact (congrFun hlift.2 (boundary z)).trans (hGb z)

private noncomputable def timeOfCoordinate (x : ℝ) (hx : |x| ≤ 1) : unitInterval :=
  ⟨(1+x)/2, by
    obtain ⟨ha, hb⟩ := abs_le.mp hx
    exact ⟨by linarith, by linarith⟩⟩

/-- Two continuous curves meet if the second stays between the first's
endpoint abscissae and the first stays between the second's endpoint ordinates.
The curves need not be injective or confined to the intersection of the strips. -/
theorem continuous_strip_crossings_meet (P Q : C(unitInterval, ℂ))
    (hX : ∀ t, (P 0).re ≤ (Q t).re ∧ (Q t).re ≤ (P 1).re)
    (hY : ∀ t, (Q 0).im ≤ (P t).im ∧ (P t).im ≤ (Q 1).im) :
    ∃ s t, P s = Q t := by
  let a (z : rectangleSquare) := timeOfCoordinate (z : ℂ).re z.property.1
  let b (z : rectangleSquare) := timeOfCoordinate (z : ℂ).im z.property.2
  have ha : Continuous a := by
    apply Continuous.subtype_mk
    change Continuous (fun z : rectangleSquare ↦ (1 + (z : ℂ).re)/2)
    fun_prop
  have hb : Continuous b := by
    apply Continuous.subtype_mk
    change Continuous (fun z : rectangleSquare ↦ (1 + (z : ℂ).im)/2)
    fun_prop
  let emb : C(ℝ × ℝ, ℂ) := ⟨Complex.equivRealProdCLM.symm, Complex.equivRealProdCLM.symm.continuous⟩
  let F : C(rectangleSquare, ℂ) := emb.comp
    ⟨fun z ↦ ((P (a z)).re - (Q (b z)).re, (Q (b z)).im - (P (a z)).im),
      ((Complex.continuous_re.comp (P.continuous.comp ha)).sub
        (Complex.continuous_re.comp (Q.continuous.comp hb))).prodMk
        ((Complex.continuous_im.comp (Q.continuous.comp hb)).sub
          (Complex.continuous_im.comp (P.continuous.comp ha)))⟩
  have haL (z : rectangleSquare) (hz : (z : ℂ).re = -1) : a z = 0 := by
    apply Subtype.ext
    change (1 + (z : ℂ).re)/2 = 0
    rw [hz]
    norm_num
  have haR (z : rectangleSquare) (hz : (z : ℂ).re = 1) : a z = 1 := by
    apply Subtype.ext
    change (1 + (z : ℂ).re)/2 = 1
    rw [hz]
    norm_num
  have hbL (z : rectangleSquare) (hz : (z : ℂ).im = -1) : b z = 0 := by
    apply Subtype.ext
    change (1 + (z : ℂ).im)/2 = 0
    rw [hz]
    norm_num
  have hbR (z : rectangleSquare) (hz : (z : ℂ).im = 1) : b z = 1 := by
    apply Subtype.ext
    change (1 + (z : ℂ).im)/2 = 1
    rw [hz]
    norm_num
  obtain ⟨z, hz⟩ := rectangle_signed_zero F
    (fun p hp ↦ by
      change (P (a p)).re - (Q (b p)).re ≤ 0
      rw [haL p hp]
      exact sub_nonpos.mpr (hX (b p)).1)
    (fun p hp ↦ by
      change 0 ≤ (P (a p)).re - (Q (b p)).re
      rw [haR p hp]
      exact sub_nonneg.mpr (hX (b p)).2)
    (fun p hp ↦ by
      change (Q (b p)).im - (P (a p)).im ≤ 0
      rw [hbL p hp]
      exact sub_nonpos.mpr (hY (a p)).1)
    (fun p hp ↦ by
      change 0 ≤ (Q (b p)).im - (P (a p)).im
      rw [hbR p hp]
      exact sub_nonneg.mpr (hY (a p)).2)
  refine ⟨a z, b z, Complex.ext ?_ ?_⟩
  · exact sub_eq_zero.mp (congrArg Complex.re hz)
  · exact (sub_eq_zero.mp (congrArg Complex.im hz)).symm

end Lorentz.Geometry
