import LorentzMirror.Homogenization.ExitScoreSampling
import LorentzMirror.Homogenization.ObservedExitVariance
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
open scoped InnerProductSpace

namespace LorentzMirror.Homogenization

/-- Two independent stopped walk payoffs give the same scalar score as
the two walk means under the original probability law. -/
theorem exitScore_integral_independent {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a : Ω₁ → ℂ} {b : Ω₂ → ℂ} (ha : Integrable a μ) (hb : Integrable b ν)
    (x y g : ℂ) :
    (∫ w, exitScore x y g (a w.1) (b w.2) ∂μ.prod ν) =
      exitScore x y g (∫ u, a u ∂μ) (∫ v, b v ∂ν) := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ
  have hB (u v : ℂ) : B u v = payoffPair v u := by
    change ⟪u,v⟫_ℝ = _
    rw [real_inner_complex_eq_payoffPair]
    unfold payoffPair
    ring
  let L := B g
  let c := 2 * payoffPair y g - payoffPair g g + payoffPair y x
  have hscore (u v : ℂ) : exitScore x y g u v = c - 2 * L v - B u v := by
    unfold c L exitScore payoffPair
    rw [hB,hB]
    simp only [payoffPair, Complex.sub_re, Complex.sub_im]
    ring
  have hpair : Integrable (fun w : Ω₁ × Ω₂ => B (a w.1) (b w.2)) (μ.prod ν) :=
    ha.op_fst_snd (by fun_prop) ⟨‖B‖, B.le_opNorm₂⟩ hb
  have hlinear : Integrable (fun w : Ω₁ × Ω₂ => L (b w.2)) (μ.prod ν) :=
    L.integrable_comp (hb.comp_snd μ)
  simp_rw [hscore]
  have hc : Integrable (fun _ : Ω₁ × Ω₂ => c) (μ.prod ν) := integrable_const _
  have hs := integral_sub (hc.sub (hlinear.const_mul 2)) hpair
  have ht := integral_sub hc (hlinear.const_mul 2)
  simp only [Pi.sub_apply] at hs
  rw [hs, ht, integral_const, integral_const_mul, integral_fun_snd (μ := μ) (ν := ν) (fun v => L (b v)),
    ← L.integral_comp_comm hb, integral_prod_bilin B ha hb]
  simp

end LorentzMirror.Homogenization
