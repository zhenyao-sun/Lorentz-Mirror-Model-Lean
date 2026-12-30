import LorentzMirror.Homogenization.ZeroWalkPathStationarity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

theorem integral_zeroWalkPortKernel (L M K slope : ℝ) (forward : Bool)
    (v : ZeroWalkView b d B) (f : Option (Port d) → ℝ) :
    (∫ q, f q ∂zeroWalkPortKernel L M K slope forward v) =
      ∑ q, (zeroWalkPortWeight L M K slope forward v q).toReal * f q := by
  rw [zeroWalkPortKernel, Kernel.withDensity_apply _
    (measurable_zeroWalkPortWeight L M K slope forward),Kernel.const_apply]
  have hfin q : zeroWalkPortWeight L M K slope forward v q < ∞ := by
    have hl := Finset.single_le_sum (f := zeroWalkPortWeight L M K slope forward v)
      (fun _ _ => zero_le) (Finset.mem_univ q)
    rw [sum_zeroWalkPortWeight] at hl
    exact hl.trans_lt ENNReal.one_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_of_countable _)
    (Eventually.of_forall hfin),integral_count]
  rfl

/-- The arithmetic conditional mean in the actual outgoing or
incoming port experiment. -/
noncomputable def zeroWalkPortMean (L M K slope : ℝ) (forward : Bool)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (v : ZeroWalkView b d B) : ℝ :=
  ∫ q, f v q ∂zeroWalkPortKernel L M K slope forward v

theorem measurable_zeroWalkPortMean (L M K slope : ℝ) (forward : Bool)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (zeroWalkPortMean L M K slope forward f) := by
  unfold zeroWalkPortMean
  simp_rw [integral_zeroWalkPortKernel]
  exact Finset.measurable_sum _ fun q _ =>
    ((measurable_zeroWalkPortWeight L M K slope forward).comp
      (measurable_id.prodMk measurable_const)).ennreal_toReal.mul
      (hf.comp (measurable_id.prodMk measurable_const))

theorem zeroWalkPortMean_centered (L M K slope : ℝ) (forward : Bool)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (v : ZeroWalkView b d B) :
    (∫ q, f v q - zeroWalkPortMean L M K slope forward f v
      ∂zeroWalkPortKernel L M K slope forward v) = 0 := by
  have hi : Integrable (f v) (zeroWalkPortKernel L M K slope forward v) :=
    Integrable.of_finite
  rw [integral_sub hi (integrable_const _)]
  simp [zeroWalkPortMean]

/-- The newest centered increment is orthogonal to every integrable
product with an observable of the prior labelled history. This
holds for each of the two actual direction-specific path laws. -/
theorem zeroWalkFinitePath_centered_orthogonal (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (forward : Bool)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank) (n : ℕ)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (past : ZeroWalkHistory b d B n → ℝ)
    (hint : Integrable (fun h : ZeroWalkHistory b d B (n+1) =>
      past h.1 * (f (zeroWalkHistoryView L M K slope n h.1) h.2 -
        zeroWalkPortMean L M K slope forward f (zeroWalkHistoryView L M K slope n h.1)))
        (zeroWalkFinitePathLaw L M K slope p rank hr forward (n+1))) :
    (∫ h : ZeroWalkHistory b d B (n+1), past h.1 *
      (f (zeroWalkHistoryView L M K slope n h.1) h.2 -
        zeroWalkPortMean L M K slope forward f (zeroWalkHistoryView L M K slope n h.1))
      ∂zeroWalkFinitePathLaw L M K slope p rank hr forward (n+1)) = 0 := by
  letI := zeroWalkFinitePathLaw_isProbability L M K slope p rank hr forward hpos n
  rw [zeroWalkFinitePathLaw]
  change (∫ h : ZeroWalkHistory b d B n × Option (Port d), past h.1 *
    (f (zeroWalkHistoryView L M K slope n h.1) h.2 -
      zeroWalkPortMean L M K slope forward f (zeroWalkHistoryView L M K slope n h.1))
    ∂(zeroWalkFinitePathLaw L M K slope p rank hr forward n ⊗ₘ
      zeroWalkHistoryKernel L M K slope p rank hr forward n)) = 0
  rw [Measure.integral_compProd hint]
  simp only [zeroWalkHistoryKernel, Kernel.comap_apply, integral_const_mul,
    zeroWalkPortMean_centered, mul_zero, integral_zero]

/-- At every step the pair of the previous view and the sampled port
has the same stationary degree-weighted one-step law. -/
theorem zeroWalkFinitePathLaw_step (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (forward : Bool) (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank) (n : ℕ) :
    MeasurePreserving (fun h : ZeroWalkHistory b d B (n+1) => (zeroWalkHistoryView L M K slope n h.1,h.2))
      (zeroWalkFinitePathLaw L M K slope p rank hr forward (n+1))
      ((zeroWalkPalmLaw L M K slope p rank) ⊗ₘ (zeroWalkPortKernel L M K slope forward)) := by
  let μ := zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank
  let κ := zeroWalkPortKernel (B := B) (b := b) (d := d) L M K slope forward
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_zeroWalkPalmLaw L M K slope p rank hpos
    (zeroWalkRootMass_ne_top L M K slope p rank hr)
  let view := zeroWalkHistoryView (b := b) (d := d) (B := B) L M K slope n
  have hv := zeroWalkFinitePathLaw_view L M K slope p rank hr hb hmiss forward hpos n
  have hm : Measurable (fun h : ZeroWalkHistory b d B n × Option (Port d) => (view h.1,h.2)) :=
    (hv.measurable.comp measurable_fst).prodMk measurable_snd
  refine ⟨hm,?_⟩
  apply Measure.ext_of_lintegral
  intro test htest
  change (∫⁻ e, test e ∂Measure.map (fun h : ZeroWalkHistory b d B (n+1) => (view h.1,h.2))
    (zeroWalkFinitePathLaw L M K slope p rank hr forward (n+1))) = ∫⁻ e, test e ∂μ ⊗ₘ κ
  calc
    _ = ∫⁻ h : ZeroWalkHistory b d B (n+1), test (view h.1,h.2)
          ∂zeroWalkFinitePathLaw L M K slope p rank hr forward (n+1) :=
      lintegral_map htest hm
    _ = ∫⁻ h, ∑ q, zeroWalkPortWeight L M K slope forward (view h) q * test (view h,q)
          ∂zeroWalkFinitePathLaw L M K slope p rank hr forward n :=
      lintegral_zeroWalkFinitePathLaw_succ L M K slope p rank hr forward hpos n
        (fun h => test (view h.1,h.2)) (htest.comp hm)
    _ = _ := by
      rw [Measure.lintegral_compProd htest]
      simp_rw [← lintegral_zeroWalkPortKernel]
      exact hv.lintegral_comp htest.lintegral_kernel_prod_right'

noncomputable def zeroWalkCenteredSum (L M K slope : ℝ) (forward : Bool)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) : (n : ℕ) → ZeroWalkHistory b d B n → ℝ
  | 0, _ => 0
  | n+1, hist =>
    let v := zeroWalkHistoryView L M K slope n hist.1
    zeroWalkCenteredSum L M K slope forward f n hist.1 +
      (f v hist.2 - zeroWalkPortMean L M K slope forward f v)

theorem measurable_zeroWalkCenteredSum (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (forward : Bool)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (hf : Measurable (Function.uncurry f))
    (n : ℕ) : Measurable (zeroWalkCenteredSum L M K slope forward f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hview : Measurable (fun h : ZeroWalkHistory b d B n × Option (Port d) =>
        zeroWalkHistoryView L M K slope n h.1) :=
      (measurable_zeroWalkHistoryView (B := B) (b := b) L M K slope p rank hr n).comp
      (measurable_fst (β := Option (Port d)))
    exact (ih.comp measurable_fst).add ((hf.comp (hview.prodMk measurable_snd)).sub
      ((measurable_zeroWalkPortMean L M K slope forward f hf).comp hview))

/-- Exact second moment of the sum of the centered increments in a
finite physical-port history. Both directions have the same
stationary marginal at each step. -/
theorem zeroWalkCenteredSum_secondMoment (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (forward : Bool) (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (hf : Measurable (Function.uncurry f))
    (hsecond : Integrable (fun e => (f e.1 e.2 - zeroWalkPortMean L M K slope forward f e.1)^2)
      ((zeroWalkPalmLaw L M K slope p rank) ⊗ₘ (zeroWalkPortKernel L M K slope forward))) (n : ℕ) :
    let ν := zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr forward n
    let τ := (zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank) ⊗ₘ (zeroWalkPortKernel L M K slope forward)
    let g := zeroWalkCenteredSum L M K slope forward f n
    Integrable (fun h => (g h)^2) ν ∧
      (∫ h, (g h)^2 ∂ν) = (n : ℝ) * ∫ e, (f e.1 e.2 - zeroWalkPortMean L M K slope forward f e.1)^2 ∂τ := by
  induction n with
  | zero => simp [zeroWalkCenteredSum]
  | succ n ih =>
    let ν := zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr forward n
    let η := zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr forward (n+1)
    let τ := (zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank) ⊗ₘ (zeroWalkPortKernel L M K slope forward)
    let G := zeroWalkCenteredSum L M K slope forward f n
    let v := zeroWalkHistoryView (b := b) (d := d) (B := B) L M K slope n
    let D (e : ZeroWalkView b d B × Option (Port d)) :=
      f e.1 e.2 - zeroWalkPortMean L M K slope forward f e.1
    let P (h : ZeroWalkHistory b d B (n+1)) := (v h.1,h.2)
    let A (h : ZeroWalkHistory b d B (n+1)) := G h.1
    let H (h : ZeroWalkHistory b d B (n+1)) := D (P h)
    have hG : Measurable G := measurable_zeroWalkCenteredSum L M K slope p rank hr forward f hf n
    have hD : Measurable D := hf.sub ((measurable_zeroWalkPortMean L M K slope forward f hf).comp measurable_fst)
    have hP : MeasurePreserving P η τ := zeroWalkFinitePathLaw_step L M K slope p rank hr hb hmiss forward hpos n
    have hfst : MeasurePreserving (Prod.fst : ZeroWalkHistory b d B (n+1) → ZeroWalkHistory b d B n) η ν := by
      letI := zeroWalkFinitePathLaw_isProbability L M K slope p rank hr forward hpos n
      exact ⟨measurable_fst,Measure.fst_compProd _ _⟩
    have ha : Integrable (fun h => (A h)^2) η := hfst.integrable_comp_of_integrable ih.1
    have hh : Integrable (fun h => (H h)^2) η := hP.integrable_comp_of_integrable hsecond
    have haLp := (memLp_two_iff_integrable_sq
      ((hG.comp hfst.measurable).aestronglyMeasurable (μ := η))).mpr ha
    have hhLp := (memLp_two_iff_integrable_sq
      ((hD.comp hP.measurable).aestronglyMeasurable (μ := η))).mpr hh
    have hab : Integrable (fun h => A h * H h) η := haLp.integrable_mul hhLp
    have hzero : (∫ h, A h * H h ∂η) = 0 :=
      zeroWalkFinitePath_centered_orthogonal L M K slope p rank hr forward hpos n f G hab
    have hA : (∫ h, (A h)^2 ∂η) = ∫ h, (G h)^2 ∂ν := by
      calc
        _ = ∫ h, (G h)^2 ∂η.map (Prod.fst : ZeroWalkHistory b d B (n+1) → ZeroWalkHistory b d B n) :=
          (integral_map hfst.measurable.aemeasurable (hG.pow_const 2).aestronglyMeasurable).symm
        _ = _ := by rw [hfst.map_eq]
    have hH : (∫ h, (H h)^2 ∂η) = ∫ e, (D e)^2 ∂τ := by
      calc
        _ = ∫ e, (D e)^2 ∂η.map P :=
          (integral_map hP.measurable.aemeasurable (hD.pow_const 2).aestronglyMeasurable).symm
        _ = _ := by rw [hP.map_eq]
    change Integrable (fun h => (A h + H h)^2) η ∧
      (∫ h, (A h + H h)^2 ∂η) = (↑(n+1) : ℝ) * ∫ e, (D e)^2 ∂τ
    constructor
    · exact (haLp.add hhLp).integrable_sq
    · simp_rw [show ∀ h, (A h + H h)^2 = (A h)^2 + 2*(A h*H h) + (H h)^2 by intro; ring]
      have hsplit :
          (∫ h, (A h)^2 + 2*(A h*H h) + (H h)^2 ∂η) =
            (∫ h, (A h)^2 ∂η) + (∫ h, 2*(A h*H h) ∂η) + (∫ h, (H h)^2 ∂η) := by
        calc
          _ = (∫ h, (A h)^2 + 2*(A h*H h) ∂η) + (∫ h, (H h)^2 ∂η) :=
            integral_add (ha.add (hab.const_mul 2)) hh
          _ = _ := congrArg (· + _) (integral_add ha (hab.const_mul 2))
      rw [hsplit,integral_const_mul,hzero,hA,hH,ih.2]
      push_cast
      ring

theorem zeroWalkPortMean_variance (L M K slope : ℝ) (forward : Bool)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (v : ZeroWalkView b d B) :
    (∫ q, (f v q - zeroWalkPortMean L M K slope forward f v)^2
      ∂zeroWalkPortKernel L M K slope forward v) =
    (∫ q, (f v q)^2 ∂zeroWalkPortKernel L M K slope forward v) -
      (zeroWalkPortMean L M K slope forward f v)^2 := by
  let μ := zeroWalkPortKernel L M K slope forward v
  let a := zeroWalkPortMean L M K slope forward f v
  have h : ∀ q, (f v q - a)^2 = (f v q)^2 - 2*a*f v q + a^2 := fun q => by ring
  calc
    _ = ∫ q, (f v q)^2 - 2*a*f v q + a^2 ∂μ := integral_congr_ae (Eventually.of_forall h)
    _ = (∫ q, (f v q)^2 - 2*a*f v q ∂μ) + ∫ _, a^2 ∂μ :=
      integral_add Integrable.of_finite Integrable.of_finite
    _ = _ := by
      have hsub : (∫ q, (f v q)^2 - 2*a*f v q ∂μ) =
          (∫ q, (f v q)^2 ∂μ) - ∫ q, 2*a*f v q ∂μ :=
        integral_sub Integrable.of_finite Integrable.of_finite
      rw [hsub,integral_const_mul]
      have hconst : (∫ _ : Option (Port d), a^2 ∂μ) = a^2 := by simp [μ]
      rw [hconst]
      change _ - 2*a*a + a^2 = _ - a^2
      ring

theorem zeroWalkCenteredStep_integrable (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (forward : Bool)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (hf : Measurable (Function.uncurry f))
    (hsecond : Integrable (fun e => (f e.1 e.2)^2)
      ((zeroWalkPalmLaw L M K slope p rank) ⊗ₘ (zeroWalkPortKernel L M K slope forward))) :
    Integrable (fun e => (f e.1 e.2 - zeroWalkPortMean L M K slope forward f e.1)^2)
      ((zeroWalkPalmLaw L M K slope p rank) ⊗ₘ (zeroWalkPortKernel L M K slope forward)) := by
  let μ := zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank
  let κ := zeroWalkPortKernel (B := B) (b := b) (d := d) L M K slope forward
  let f2 (e : ZeroWalkView b d B × Option (Port d)) := (f e.1 e.2)^2
  let g (e : ZeroWalkView b d B × Option (Port d)) :=
    (f e.1 e.2 - zeroWalkPortMean L M K slope forward f e.1)^2
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_zeroWalkPalmLaw L M K slope p rank hpos
    (zeroWalkRootMass_ne_top L M K slope p rank hr)
  have hg : Measurable g :=
    (hf.sub ((measurable_zeroWalkPortMean L M K slope forward f hf).comp measurable_fst)).pow_const 2
  have hg' : Measurable (fun v => ∫ q, g (v,q) ∂κ v) :=
    hg.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hs := ((Measure.integrable_compProd_iff (f := f2) (μ := μ) (κ := κ)
    (hf.pow_const 2).aestronglyMeasurable).mp hsecond).2
  change Integrable g (μ ⊗ₘ κ)
  refine (Measure.integrable_compProd_iff hg.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact Eventually.of_forall fun _ => Integrable.of_finite
  · have hg_eq v : (∫ q, ‖g (v,q)‖ ∂κ v) = ∫ q, g (v,q) ∂κ v := by
      apply integral_congr_ae
      exact Eventually.of_forall fun q => Real.norm_of_nonneg (sq_nonneg
        (f v q - zeroWalkPortMean L M K slope forward f v))
    simp_rw [hg_eq]
    apply hs.mono' hg'.aestronglyMeasurable
    filter_upwards [] with v
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    have hnorm : (∫ q, ‖f2 (v,q)‖ ∂κ v) = ∫ q, (f v q)^2 ∂κ v := by
      apply integral_congr_ae
      exact Eventually.of_forall fun q => Real.norm_of_nonneg (sq_nonneg (f v q))
    rw [hnorm]
    rw [show (∫ q, g (v,q) ∂κ v) = _ from zeroWalkPortMean_variance L M K slope forward f v]
    exact sub_le_self _ (sq_nonneg (zeroWalkPortMean L M K slope forward f v))

/-- The endpoint drift costs at most the one-step second moment
under the stationary Palm law. -/
theorem zeroWalkPortMean_square_integrable (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (forward : Bool)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (hf : Measurable (Function.uncurry f))
    (hsecond : Integrable (fun e => (f e.1 e.2)^2)
      ((zeroWalkPalmLaw L M K slope p rank) ⊗ₘ (zeroWalkPortKernel L M K slope forward))) :
    Integrable (fun v => (zeroWalkPortMean L M K slope forward f v)^2)
      (zeroWalkPalmLaw L M K slope p rank) := by
  let μ := zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank
  let κ := zeroWalkPortKernel (B := B) (b := b) (d := d) L M K slope forward
  let f2 (e : ZeroWalkView b d B × Option (Port d)) := (f e.1 e.2)^2
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_zeroWalkPalmLaw L M K slope p rank hpos
    (zeroWalkRootMass_ne_top L M K slope p rank hr)
  have hs := ((Measure.integrable_compProd_iff (f := f2) (μ := μ) (κ := κ)
    (hf.pow_const 2).aestronglyMeasurable).mp hsecond).2
  apply hs.mono' ((measurable_zeroWalkPortMean L M K slope forward f hf).pow_const 2).aestronglyMeasurable
  filter_upwards [] with v
  have hnorm : (∫ q, ‖f2 (v,q)‖ ∂κ v) = ∫ q, (f v q)^2 ∂κ v := by
    apply integral_congr_ae
    exact Eventually.of_forall fun q => Real.norm_of_nonneg (sq_nonneg (f v q))
  have hvar := zeroWalkPortMean_variance L M K slope forward f v
  have hn : 0 ≤ ∫ q, (f v q - zeroWalkPortMean L M K slope forward f v)^2 ∂κ v :=
    integral_nonneg fun q => sq_nonneg (f v q - zeroWalkPortMean L M K slope forward f v)
  rw [Real.norm_of_nonneg (sq_nonneg (zeroWalkPortMean L M K slope forward f v)),hnorm]
  change _ ≤ ∫ q, (f v q)^2 ∂zeroWalkPortKernel L M K slope forward v
  change 0 ≤ ∫ q, (f v q - zeroWalkPortMean L M K slope forward f v)^2
    ∂zeroWalkPortKernel L M K slope forward v at hn
  linarith

end LorentzMirror.Homogenization
