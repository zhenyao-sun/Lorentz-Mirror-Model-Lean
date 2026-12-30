import LorentzMirror.Homogenization.HarmonicMomentUniqueness
import LorentzMirror.Homogenization.AnchorWalkTruncation

open Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- A square-integrable harmonic increment of the original uncut Palm
walk vanishes at the physical port it samples if the corresponding
potential increments are subdiffusive in probability. -/
theorem zeroWalkCenteredPort_ae_zero_of_subdiffusive (L M K slope p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (forward : Bool) (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (hf : Measurable (Function.uncurry f))
    (hsecond : Integrable (fun e => (f e.1 e.2)^2)
      ((zeroWalkPalmLaw L M K slope p rank) ⊗ₘ (zeroWalkPortKernel L M K slope forward)))
    (hprob : ∀ a > 0, Tendsto (fun n =>
      (zeroWalkFinitePathLaw L M K slope p rank hr forward n).real
        {h | a < |zeroWalkCenteredSum L M K slope forward f n h / Real.sqrt n|}) atTop (𝓝 0)) :
    ∀ᵐ e ∂((zeroWalkPalmLaw L M K slope p rank) ⊗ₘ (zeroWalkPortKernel L M K slope forward)),
      f e.1 e.2 = zeroWalkPortMean L M K slope forward f e.1 := by
  let μ := zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr forward
  let τ := (zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank) ⊗ₘ
    (zeroWalkPortKernel L M K slope forward)
  let S := zeroWalkCenteredSum L M K slope forward f
  let X n (h : ZeroWalkHistory b d B n) := S n h / Real.sqrt n
  let D (e : ZeroWalkView b d B × Option (Port d)) :=
    f e.1 e.2 - zeroWalkPortMean L M K slope forward f e.1
  let v := ∫ e, (D e)^2 ∂τ
  letI (n : ℕ) : IsProbabilityMeasure (μ n) :=
    zeroWalkFinitePathLaw_isProbability L M K slope p rank hr forward hpos n
  have hi := zeroWalkCenteredStep_integrable L M K slope p rank hr forward hpos f hf hsecond
  have hm n := zeroWalkCenteredSum_secondMoment L M K slope p rank hr hb hmiss forward hpos f hf hi n
  have hv : v = 0 := by
    refine harmonicVariance_eq_zero_of_truncations μ X ?_ ?_ v ?_ hprob ?_
    · intro n
      exact (measurable_zeroWalkCenteredSum L M K slope p rank hr forward f hf n).div_const _
    · intro n
      simpa only [X,div_pow] using (hm n).1.div_const ((Real.sqrt n)^2)
    · intro n hn
      have he := (hm n).2
      change (∫ h, (S n h)^2 ∂μ n) = (n : ℝ)*v at he
      simp only [X,div_pow,integral_div,Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [he]
      exact (div_eq_iff (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')).mpr (mul_comm _ _)
    · intro e he
      obtain ⟨c,g,hg,hgc,herr⟩ :=
        zeroWalkCenteredSum_uniform_truncation L M K slope p rank hr hb hmiss forward hpos f hf hsecond e he
      let Y n (h : ZeroWalkHistory b d B n) :=
        zeroWalkCenteredSum L M K slope forward g n h / Real.sqrt n
      refine ⟨8*(2*(c : ℝ))^4,Y,by positivity,?_,?_,?_,?_⟩
      · intro n
        apply Integrable.of_bound
          (((measurable_zeroWalkCenteredSum L M K slope p rank hr forward g hg n).div_const _).pow_const 4).aestronglyMeasurable
          (((n : ℝ)*(2*(c : ℝ)) / Real.sqrt n)^4)
        exact Eventually.of_forall fun h => by
          rw [norm_pow,norm_div,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
            (div_le_div_of_nonneg_right (norm_zeroWalkCenteredSum_le L M K slope forward g c hgc n h)
              (Real.sqrt_nonneg _)) _
      · intro n
        simpa only [X,Y,← sub_div,div_pow] using (herr n).1.div_const ((Real.sqrt n)^2)
      · intro n hn
        have hs : (Real.sqrt n)^4 = (n : ℝ)^2 := by
          rw [show (4 : ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)]
        have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
        simp only [Y,div_pow,integral_div,hs]
        exact (div_le_iff₀ (sq_pos_of_pos hn')).mpr
          (zeroWalkCenteredSum_fourthMoment_le L M K slope p rank hr hb hmiss forward hpos g hg c
            (Nat.cast_nonneg c) hgc n)
      · intro n hn
        have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
        simp only [X,Y,← sub_div,div_pow,integral_div,Real.sq_sqrt (Nat.cast_nonneg _)]
        exact (div_le_iff₀ hn').mpr ((herr n).2.trans_eq (mul_comm _ _))
  have hs := (integral_eq_zero_iff_of_nonneg (show 0 ≤ fun e => (D e)^2 from fun _ => sq_nonneg _) hi).mp hv
  filter_upwards [hs] with e he
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)

/-- The sampled-port conclusion covers every active outgoing slot of
the root cell on the original signed law. Every named active slot and
its root site have strictly positive sampling weight. -/
theorem ae_zeroObserved_activePort_of_ae_zeroWalkPort (L M K slope p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (hf : Measurable (Function.uncurry f))
    (hzero : ∀ᵐ e ∂((zeroWalkPalmLaw L M K slope p rank) ⊗ₘ
      (zeroWalkPortKernel L M K slope true)), f e.1 e.2 = 0) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ t : AmbientCell d B, ∀ q : Port d,
      q ∈ zeroWalkPorts L M K slope true (z,t) → f (z,t) (some q) = 0 := by
  let P := zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank
  let κ := zeroWalkPortKernel (B := B) (b := b) (d := d) L M K slope true
  letI : IsProbabilityMeasure P := isProbabilityMeasure_zeroWalkPalmLaw L M K slope p rank hpos
    (zeroWalkRootMass_ne_top L M K slope p rank hr)
  let T (e : ZeroWalkView b d B × Option (Port d)) := ENNReal.ofReal |f e.1 e.2|
  have hT : Measurable T := hf.norm.ennreal_ofReal
  have ht₀ : (∫⁻ e, T e ∂(P ⊗ₘ κ)) = 0 := (lintegral_eq_zero_iff hT).mpr
    (hzero.mono fun e he => by simp [T,he])
  rw [Measure.lintegral_compProd hT] at ht₀
  let s (v : ZeroWalkView b d B) := ∑ q, zeroWalkPortWeight L M K slope true v q * T (v,q)
  have hs : Measurable s := by
    apply Finset.measurable_sum
    intro q _
    let pr (v : ZeroWalkView b d B) := (v,q)
    have hp : Measurable pr := measurable_id.prodMk measurable_const
    exact ((measurable_zeroWalkPortWeight L M K slope true).comp hp).mul (hT.comp hp)
  change (∫⁻ v, ∫⁻ q, T (v,q) ∂zeroWalkPortKernel L M K slope true v ∂P) = 0 at ht₀
  simp_rw [lintegral_zeroWalkPortKernel] at ht₀
  change (∫⁻ v, s v ∂P) = 0 at ht₀
  rw [lintegral_zeroWalkPalmLaw L M K slope p rank s hs] at ht₀
  have hnorm : (zeroWalkRootMass (B := B) (b := b) L M K slope p rank)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (zeroWalkRootMass_ne_top L M K slope p rank hr)
  have ht := (mul_eq_zero.mp ht₀).resolve_left hnorm
  have hm : Measurable (fun z : RootedZeroSignedSample b d =>
      ∑ t : AmbientCell d B, (zeroWalkDegree L M K slope t z : ℝ≥0∞) * s (z,t)) := by
    apply Finset.measurable_sum
    intro t _
    exact (measurable_from_nat.comp ((measurable_zeroWalkPorts_card L M K slope true).comp
      (measurable_id.prodMk (measurable_const (a := t))))).mul
      (hs.comp (measurable_id.prodMk measurable_const))
  filter_upwards [(lintegral_eq_zero_iff hm).mp ht] with z hz
  intro t q hq
  have hd : (zeroWalkDegree L M K slope t z : ℝ≥0∞) ≠ 0 := by
    rw [show zeroWalkDegree L M K slope t z = (zeroWalkPorts L M K slope true (z,t)).card from rfl]
    exact_mod_cast (Finset.card_pos.mpr ⟨q,hq⟩).ne'
  have he : (zeroWalkDegree L M K slope t z : ℝ≥0∞) * s (z,t) = 0 :=
    le_antisymm ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ t)).trans_eq hz) zero_le
  have hs₀ := (mul_eq_zero.mp he).resolve_left hd
  have he₀ : zeroWalkPortWeight L M K slope true (z,t) (some q) * T ((z,t),some q) = 0 :=
    le_antisymm ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (some q))).trans_eq hs₀) zero_le
  have hw : zeroWalkPortWeight L M K slope true (z,t) (some q) ≠ 0 := by
    simp only [zeroWalkPortWeight,ite_eq_left hq,ne_eq,ENNReal.inv_eq_zero,ENNReal.natCast_ne_top,not_false_eq_true]
  have hT₀ := (mul_eq_zero.mp he₀).resolve_left hw
  exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hT₀) (abs_nonneg _))

end LorentzMirror.Homogenization
