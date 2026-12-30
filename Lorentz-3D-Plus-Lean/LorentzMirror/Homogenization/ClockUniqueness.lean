import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

open Filter MeasureTheory Set
open scoped Polynomial Topology

namespace LorentzMirror.Homogenization

local notation "K" => Set.Icc (0 : ℝ) 1

/-- The compact moment argument behind clock uniqueness. Vanishing integrals
against powers, after the substitution `x = exp (-t)`, give vanishing
integrals against every continuous test on the compactified time interval. -/
theorem integral_continuous_mul_eq_zero_of_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ℝ}
    (X : Ω → K) (hX : Measurable X) (hg : Integrable g μ)
    (hm : ∀ n : ℕ, ∫ x, (X x : ℝ) ^ n * g x ∂μ = 0)
    (f : C(K, ℝ)) : ∫ x, f (X x) * g x ∂μ = 0 := by
  have hi (a : C(K, ℝ)) : Integrable (fun x => a (X x) * g x) μ :=
    hg.bdd_mul (a.continuous.measurable.comp hX).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => a.norm_coe_le_norm (X x))
  have hiPoly (p : ℝ[X]) : Integrable (fun x => p.eval (X x : ℝ) * g x) μ :=
    hi (p.toContinuousMapOn K)
  have hp (p : ℝ[X]) : ∫ x, p.eval (X x : ℝ) * g x ∂μ = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [Polynomial.eval_add, add_mul]
      rw [integral_add (hiPoly p) (hiPoly q), ihp, ihq,
        add_zero]
    | monomial n c =>
      simp only [Polynomial.eval_monomial, mul_assoc]
      rw [integral_const_mul, hm, mul_zero]
  let M := ∫ x, ‖g x‖ ∂μ
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hclose (ε : ℝ) (hε : 0 < ε) : ‖∫ x, f (X x) * g x ∂μ‖ ≤ ε * M := by
    obtain ⟨p, hpε⟩ := exists_polynomial_near_continuousMap 0 1 f ε hε
    let a : C(K, ℝ) := p.toContinuousMapOn K - f
    have ha (x : K) : ‖a x‖ ≤ ε := (a.norm_coe_le_norm x).trans hpε.le
    have hdiff : (∫ x, a (X x) * g x ∂μ) = -(∫ x, f (X x) * g x ∂μ) := by
      change (∫ x, (p.eval (X x : ℝ) - f (X x)) * g x ∂μ) = _
      simp only [sub_mul]
      rw [integral_sub (hiPoly p) (hi f), hp, zero_sub]
    calc
      _ = ‖∫ x, a (X x) * g x ∂μ‖ := by rw [hdiff, norm_neg]
      _ ≤ ∫ x, ‖a (X x) * g x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ε * ‖g x‖ ∂μ :=
        integral_mono (hi a).norm (hg.norm.const_mul ε) fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (ha (X x)) (norm_nonneg _)
      _ = _ := integral_const_mul _ _
  have hzero : ‖∫ x, f (X x) * g x ∂μ‖ ≤ 0 := by
    by_contra! h
    let ε := ‖∫ x, f (X x) * g x ∂μ‖ / (M + 1)
    have hε : 0 < ε := div_pos h (by linarith)
    have hle := hclose ε hε
    have heq : ε * (M + 1) = ‖∫ x, f (X x) * g x ∂μ‖ :=
      div_mul_cancel₀ _ (by linarith)
    linarith
  exact norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _))


/-- A bounded continuous function on nonnegative time is determined by
its Laplace integrals even when only positive integer rates are used. -/
theorem clockLaplace_unique {g : ℝ → ℝ} (hg : Continuous g)
    {M : ℝ} (hM : ∀ t, ‖g t‖ ≤ M)
    (hzero : ∀ n : ℕ, ∫ t : ℝ in Ioi 0,
      Real.exp (-((n : ℝ) + 1) * t) * g t = 0) :
    ∀ t ≥ 0, g t = 0 := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let X (t : ℝ) : K := Set.projIcc 0 1 zero_le_one (Real.exp (-t))
  have hX : Measurable X :=
    (continuous_projIcc.comp (Real.continuous_exp.comp continuous_neg)).measurable
  have hXeq (t : ℝ) (ht : 0 < t) : (X t : ℝ) = Real.exp (-t) := by
    change ((Set.projIcc (0 : ℝ) 1 zero_le_one (Real.exp (-t))) : ℝ) = _
    rw [Set.projIcc_of_mem zero_le_one
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)⟩]
  have hw : Integrable (fun t => Real.exp (-t) * g t) μ := by
    simpa only [mul_comm] using (integrableOn_exp_neg_Ioi 0).bdd_mul
      hg.measurable.aestronglyMeasurable (ae_of_all μ hM)
  have hmoment (n : ℕ) :
      ∫ t, (X t : ℝ) ^ n * (Real.exp (-t) * g t) ∂μ = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (hzero n)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [hXeq t ht, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  let a (x : ℝ) := if x = 0 then 0 else x * g (-Real.log x)
  have ha : Continuous a := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst x
      have hbound (x : ℝ) : ‖a x‖ ≤ ‖x‖ * M := by
        by_cases hz : x = 0
        · simp [a, hz]
        · dsimp only [a]
          rw [ite_eq_right hz, norm_mul]
          exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
      have hlimit : Tendsto (fun x : ℝ => ‖x‖ * M) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_norm.continuousAt (x := (0 : ℝ))).tendsto.mul_const M
      simpa only [ContinuousAt, a, ite_eq_left rfl] using squeeze_zero_norm hbound hlimit
    · have hcont : ContinuousAt (fun y : ℝ => y * g (-Real.log y)) x :=
        continuousAt_id.mul (hg.continuousAt.comp (Real.continuousAt_log hx).neg)
      exact hcont.congr ((eventually_ne_nhds hx).mono fun y hy => by simp [a, hy])
  let f : C(K, ℝ) := ⟨a ∘ Subtype.val, ha.comp continuous_subtype_val⟩
  have hfa (t : ℝ) (ht : 0 < t) : f (X t) = Real.exp (-t) * g t := by
    change a (X t : ℝ) = _
    rw [hXeq t ht]
    simp [a, (Real.exp_pos _).ne', Real.log_exp]
  have hsq : (∫ t, (Real.exp (-t) * g t) ^ 2 ∂μ) = 0 := by
    rw [← integral_continuous_mul_eq_zero_of_moments X hX hw hmoment f]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [hfa t ht, pow_two]
  have hsi : Integrable (fun t => (Real.exp (-t) * g t) ^ 2) μ := by
    have hb := hw.bdd_mul (f.continuous.measurable.comp hX).aestronglyMeasurable
      (ae_of_all μ fun t => f.norm_coe_le_norm (X t))
    refine hb.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [Function.comp_apply, hfa t ht, pow_two]
  have hz := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg (Real.exp (-t) * g t)) hsi).mp hsq
  have haez : g =ᵐ[μ] fun _ => 0 := hz.mono fun t ht => by
    have hh : (Real.exp (-t) * g t) ^ 2 = 0 := ht
    rw [pow_two, mul_eq_zero] at hh
    exact (mul_eq_zero.mp (hh.elim id id)).resolve_left (Real.exp_pos _).ne'
  have ho : EqOn g (fun _ => 0) (Ioi 0) :=
    Measure.eqOn_open_of_ae_eq (μ := volume) haez isOpen_Ioi hg.continuousOn continuousOn_const
  have hc := ho.closure hg continuous_const
  rw [closure_Ioi] at hc
  exact fun t ht => hc ht

end LorentzMirror.Homogenization
