module

public import Lorentz.Adaptive.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Lorentz.Adaptive

/-- The contribution of one atom to relative entropy after centering by its mass
difference. The reference mass must be positive whenever the first mass is positive. -/
noncomputable def atomEntropy (u v : ℝ) : ℝ :=
  u * (Real.log u - Real.log v) - u + v

/-- The relative entropy function of a density. -/
noncomputable def densityEntropy (u : ℝ) : ℝ :=
  atomEntropy u 1

theorem atomEntropy_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsupp : 0 < u → 0 < v) : 0 ≤ atomEntropy u v := by
  rcases hu.eq_or_lt with h | h
  · simpa [atomEntropy, ← h] using hv
  have hv' := hsupp h
  have hlog := Real.log_le_sub_one_of_pos (div_pos hv' h)
  rw [Real.log_div hv'.ne' h.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_right hlog h.le
  simp only [sub_mul, div_mul_cancel₀ _ h.ne', one_mul] at hmul
  unfold atomEntropy
  linarith

theorem densityEntropy_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ densityEntropy u :=
  atomEntropy_nonneg hu zero_le_one fun _ => zero_lt_one

private theorem densityEntropy_quadratic {v : ℝ} (hv : 0 < v) :
    (v - 1) ^ 2 / (2 * max v 1) ≤ densityEntropy v := by
  let B := max v 1
  have hB : 1 ≤ B := le_max_right _ _
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  let g (x : ℝ) := densityEntropy x - (x - 1) ^ 2 / (2 * B)
  have hg (x : ℝ) (hx : 0 < x) : HasDerivAt g (Real.log x - (x - 1) / B) x := by
    have hdiv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
    have hraw := (((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')).sub
      (hasDerivAt_id x)).add_const (1 : ℝ)
    have hquad := (((hasDerivAt_id x).sub_const (1 : ℝ)).pow 2).div_const (2 * B)
    convert hraw.sub hquad using 1
    · ext y
      simp [g, densityEntropy, atomEntropy]
    · simp [hdiv]
      field_simp
  have hcont (a b : ℝ) (ha : 0 < a) : ContinuousOn g (Set.Icc a b) :=
    fun x hx => (hg x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have hdiff (a b : ℝ) (ha : 0 < a) : DifferentiableOn ℝ g (interior (Set.Icc a b)) :=
    fun x hx => (hg x (ha.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt
  have hmin : g 1 ≤ g v := by
    rcases le_total v 1 with hv' | hv'
    · have hm : AntitoneOn g (Set.Icc v 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hcont _ _ hv) (hdiff _ _ hv)
        intro x hx
        rw [interior_Icc] at hx
        have hx₀ := hv.trans hx.1
        have hx₁ : x ≤ 1 := hx.2.le
        rw [(hg x hx₀).deriv]
        have hlog := Real.log_le_sub_one_of_pos hx₀
        have hdiv : x - 1 ≤ (x - 1) / B := by
          apply (le_div_iff₀ hB₀).mpr
          nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx₁) (sub_nonneg.mpr hB)]
        linarith
      exact hm ⟨le_rfl, hv'⟩ ⟨hv', le_rfl⟩ hv'
    · have hm : MonotoneOn g (Set.Icc 1 v) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hcont _ _ zero_lt_one)
          (hdiff _ _ zero_lt_one)
        intro x hx
        rw [interior_Icc] at hx
        have hx₀ := zero_lt_one.trans hx.1
        rw [(hg x hx₀).deriv]
        have hlog := Real.one_sub_inv_le_log_of_pos hx₀
        have hdiv : (x - 1) / B ≤ 1 - x⁻¹ := by
          rw [show 1 - x⁻¹ = (x - 1) / x by field_simp]
          exact div_le_div_of_nonneg_left (sub_nonneg.mpr hx.1.le) hx₀
            (hx.2.le.trans (le_max_left _ _))
        linarith
      exact hm ⟨le_rfl, hv'⟩ ⟨hv', le_rfl⟩ hv'
  have hzero : g 1 = 0 := by simp [g, densityEntropy, atomEntropy]
  rw [hzero] at hmin
  exact sub_nonneg.mp hmin

private theorem neg_mul_log_le_half {v : ℝ} (hv : 0 < v) :
    -(v * Real.log v) ≤ 1 / 2 := by
  let r := Real.sqrt v
  have hr : 0 < r := Real.sqrt_pos.2 hv
  have hsq : r ^ 2 = v := Real.sq_sqrt hv.le
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_right hlog (sq_nonneg r)
  have hcancel : r⁻¹ * r ^ 2 = r := by field_simp
  rw [sub_mul, hcancel, one_mul] at hmul
  have hpow : Real.log v = 2 * Real.log r := by rw [← hsq, Real.log_pow]; norm_num
  rw [hpow, ← hsq]
  nlinarith [sq_nonneg (r - 1 / 2)]

/-- Pointwise form of the finite entropy mixture estimate, including zero-density atoms. -/
theorem weighted_atomEntropy_le {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (hmix : w * u ≤ v) :
    w * atomEntropy u v ≤ 2 * w * densityEntropy u + 4 * densityEntropy v := by
  rcases hv.eq_or_lt with h | hv
  · have hwu : w * u = 0 := (hmix.trans_eq h.symm).antisymm (mul_nonneg hw₀ hu)
    rcases mul_eq_zero.mp hwu with hw | hu
    · simp [hw, ← h, densityEntropy, atomEntropy]
    · simp [hu, ← h, densityEntropy, atomEntropy]
      linarith
  have hquad := densityEntropy_quadratic hv
  by_cases hhalf : 1 / 2 ≤ v
  · have hYoung : -(u * Real.log v) ≤ densityEntropy u + 1 / v - 1 := by
      have hpos : 0 < (1 : ℝ) / v := one_div_pos.mpr hv
      have h := atomEntropy_nonneg hu hpos.le (fun _ => hpos)
      rw [atomEntropy, Real.log_div one_ne_zero hv.ne', Real.log_one] at h
      simp only [densityEntropy, atomEntropy, Real.log_one, sub_zero]
      linarith only [h]
    have hrewrite : 1 / v - 2 + v = (v - 1) ^ 2 / v := by
      field_simp
      ring
    have hterm : atomEntropy u v ≤ 2 * densityEntropy u + (v - 1) ^ 2 / v := by
      rw [← hrewrite]
      simp only [densityEntropy, atomEntropy, Real.log_one, sub_zero] at hYoung ⊢
      linarith only [hYoung]
    have hmax : max v 1 ≤ 2 * v := max_le (by linarith [hv.le]) (by linarith)
    have hchi : (v - 1) ^ 2 / v ≤ 4 * densityEntropy v := by
      calc
        _ = 4 * ((v - 1) ^ 2 / (4 * v)) := by ring
        _ ≤ 4 * ((v - 1) ^ 2 / (2 * max v 1)) := by
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)) (by norm_num)
        _ ≤ _ := by linarith
    have hscale := mul_le_mul_of_nonneg_left (hterm.trans (add_le_add_right hchi _)) hw₀
    have hnonneg := densityEntropy_nonneg hv.le
    nlinarith only [hscale, mul_nonneg (sub_nonneg.mpr hw₁) hnonneg]
  · have hv' : v ≤ 1 := by linarith
    have hlog := Real.log_nonpos hv.le hv'
    have hsmall : 1 / 2 ≤ 4 * densityEntropy v := by
      rw [max_eq_right hv'] at hquad
      nlinarith [sq_nonneg (v - 1 / 2)]
    have hcost := mul_le_mul_of_nonneg_right hmix (neg_nonneg.mpr hlog)
    have hdrop := mul_nonpos_of_nonneg_of_nonpos hw₀ (sub_nonpos.mpr hv')
    have hlogbound := neg_mul_log_le_half hv
    have hnonneg := mul_nonneg hw₀ (densityEntropy_nonneg hu)
    simp only [densityEntropy, atomEntropy, Real.log_one, sub_zero] at *
    nlinarith only [hsmall, hcost, hdrop, hlogbound, hnonneg]

private theorem atomEntropy_mul {u v k : ℝ} (hu : 0 ≤ u) (hk : 0 < k)
    (hsupp : 0 < u → 0 < v) :
    atomEntropy (k * u) (k * v) = k * atomEntropy u v := by
  rcases hu.eq_or_lt with h | h
  · simp [atomEntropy, ← h]
  simp only [atomEntropy, Real.log_mul hk.ne' h.ne', Real.log_mul hk.ne' (hsupp h).ne']
  ring

namespace FiniteLaw

variable {Ω : Type*} [Fintype Ω]

theorem entropy_eq_sum_atomEntropy (p q : FiniteLaw Ω) :
    p.entropy q = ∑ x, atomEntropy (p.mass x) (q.mass x) := by
  simp only [entropy, mean, atomEntropy, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    p.sum_mass, q.sum_mass]
  ring

/-- If the reference distribution is a mixture containing a fraction `w` of `p`,
the conditional relative entropy of that branch is controlled by the two entropies
against an arbitrary common reference `q`. -/
theorem weighted_entropy_le {p r q : FiniteLaw Ω} (hpq : p.Dominated q) (hrq : r.Dominated q)
    {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (hmix : ∀ x, w * p.mass x ≤ r.mass x) :
    w * p.entropy r ≤ 2 * w * p.entropy q + 4 * r.entropy q := by
  rcases hw₀.eq_or_lt with hw | hw
  · simpa [← hw] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (entropy_nonneg hrq)
  have hpr : p.Dominated r := fun {x} hx => (mul_pos hw hx).trans_le (hmix x)
  simp only [entropy_eq_sum_atomEntropy, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  let k := q.mass x
  rcases (q.nonneg x).eq_or_lt with hk | hk
  · have hp : p.mass x = 0 := by
      by_contra hp
      exact (hpq (lt_of_le_of_ne (p.nonneg x) (Ne.symm hp))).ne' hk.symm
    have hr : r.mass x = 0 := by
      by_contra hr
      exact (hrq (lt_of_le_of_ne (r.nonneg x) (Ne.symm hr))).ne' hk.symm
    simp [hp, hr, ← hk, atomEntropy]
  change 0 < k at hk
  let u := p.mass x / k
  let v := r.mass x / k
  have hu : 0 ≤ u := div_nonneg (p.nonneg x) hk.le
  have hv : 0 ≤ v := div_nonneg (r.nonneg x) hk.le
  have hu' : k * u = p.mass x := by dsimp [u]; field_simp
  have hv' : k * v = r.mass x := by dsimp [v]; field_simp
  have huv : 0 < u → 0 < v := by
    intro h
    apply (div_pos_iff_of_pos_right hk).mpr
    apply hpr
    rw [← hu']
    exact mul_pos hk h
  have hmix' : w * u ≤ v := by dsimp [u, v]; rw [← mul_div_assoc]; gcongr; exact hmix x
  have h := mul_le_mul_of_nonneg_left (weighted_atomEntropy_le hu hv hw.le hw₁ hmix') hk.le
  have hp' : atomEntropy (p.mass x) (q.mass x) = k * densityEntropy u := by
    change atomEntropy (p.mass x) k = _
    rw [densityEntropy, ← atomEntropy_mul hu hk (fun _ => zero_lt_one), hu', mul_one]
  have hr' : atomEntropy (r.mass x) (q.mass x) = k * densityEntropy v := by
    change atomEntropy (r.mass x) k = _
    rw [densityEntropy, ← atomEntropy_mul hv hk (fun _ => zero_lt_one), hv', mul_one]
  rw [hp', hr', ← hu', ← hv', atomEntropy_mul hu hk huv]
  linarith only [h, mul_comm k w]

end FiniteLaw

end Lorentz.Adaptive
