import LorentzMirror.Homogenization.ZeroWalkMartingale
import LorentzMirror.Homogenization.ZeroWalkStepMoment
import LorentzMirror.Homogenization.ZeroWalkDrift

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- The actual incidence current at the port sampled from the current
view. Its sign follows that named port. -/
noncomputable def zeroWalkChoiceCurrent (J : State d → RootedZeroSignedSample b d → ℝ)
    (v : ZeroWalkView b d B) : Option (Port d) → ℝ
  | none => 0
  | some q => J (walkCellState 0 (v.2,q)) v.1

theorem measurable_zeroWalkChoiceCurrent (J : State d → RootedZeroSignedSample b d → ℝ)
    (hJ : ∀ a, Measurable (J a)) :
    Measurable (Function.uncurry (zeroWalkChoiceCurrent (B := B) J)) := by
  apply measurable_from_prod_countable_left
  intro q
  cases q with
  | none => exact measurable_const
  | some q => exact measurable_from_prod_countable_left fun t => hJ (walkCellState 0 (t,q))

/-- The actual forward and reverse increments used in the
forward-backward displacement decomposition. -/
noncomputable def zeroWalkCorrectedChoice (L M K slope : ℝ) (i : Fin d) (forward : Bool)
    (J : State d → RootedZeroSignedSample b d → ℝ)
    (v : ZeroWalkView b d B) (q : Option (Port d)) : ℝ :=
  ((if forward then zeroWalkChoiceDisplacement L M K slope i v q
    else -zeroWalkChoiceDisplacement L M K slope i v q) + zeroWalkChoiceCurrent J v q) / 2

theorem measurable_zeroWalkCorrectedChoice (L M K slope : ℝ) (i : Fin d) (forward : Bool)
    (J : State d → RootedZeroSignedSample b d → ℝ) (hJ : ∀ a, Measurable (J a)) :
    Measurable (Function.uncurry (zeroWalkCorrectedChoice (B := B) L M K slope i forward J)) := by
  have h := measurable_zeroWalkChoiceDisplacement (B := B) (b := b) L M K slope i
  have hC := measurable_zeroWalkChoiceCurrent (B := B) J hJ
  cases forward
  · exact (h.neg.add hC).div_const _
  · exact (h.add hC).div_const _

theorem zeroWalkCorrectedChoice_square_integrable (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (forward : Bool) (i : Fin d)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (J : State d → RootedZeroSignedSample b d → ℝ) (hJ : ∀ a, Measurable (J a))
    (hJ2 : ∀ a, MemLp (J a) 2 (zeroObservedLaw b d p rank))
    (hfinite : ∀ a : State d,
      (∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := B) L M K slope a i z|^2)
        ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p)) < ∞) :
    Integrable (fun e => (zeroWalkCorrectedChoice L M K slope i forward J e.1 e.2)^2)
      (zeroWalkPalmLaw (B := B) L M K slope p rank ⊗ₘ zeroWalkPortKernel L M K slope forward) := by
  let τ := zeroWalkPalmLaw (b := b) (B := B) L M K slope p rank ⊗ₘ zeroWalkPortKernel L M K slope forward
  let D := zeroWalkChoiceDisplacement (b := b) (B := B) L M K slope i
  let A := zeroWalkChoiceCurrent (B := B) J
  have hD := measurable_zeroWalkChoiceDisplacement (b := b) (B := B) L M K slope i
  have hA := measurable_zeroWalkChoiceCurrent (B := B) J hJ
  have hD2 : Integrable (fun e => (D e.1 e.2)^2) τ :=
    zeroWalkChoice_square_integrable L M K slope p rank hr forward hpos D hD
      (zeroWalkChoiceDisplacement_square_lt_top L M K slope p rank hr forward i hpos hfinite)
  let f (v : ZeroWalkView b d B) (q : Port d) := J (walkCellState 0 (v.2,q)) v.1
  have hf : Measurable (Function.uncurry f) := hA.comp
    (measurable_fst.prodMk ((measurable_of_countable Option.some).comp measurable_snd))
  have he (v : ZeroWalkView b d B) q : ENNReal.ofReal (|A v q|^2) =
      match q with | none => 0 | some q => ENNReal.ofReal (|f v q|^2) := by
    cases q <;> simp [A,f,zeroWalkChoiceCurrent]
  have hA2 : Integrable (fun e => (A e.1 e.2)^2) τ := by
    apply zeroWalkChoice_square_integrable L M K slope p rank hr forward hpos A hA
    simp_rw [he]
    apply zeroWalkPortSquare_lt_top L M K slope p rank forward hpos f hf
    intro t q
    simpa only [f,sq_abs] using (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun z => sq_nonneg (J (walkCellState 0 (t,q)) z))).mp
        (hJ2 (walkCellState 0 (t,q))).integrable_sq.hasFiniteIntegral
  have hDL := (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mpr hD2
  have hAL := (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mpr hA2
  cases forward
  · exact ((hDL.neg.add hAL).mul_const (1 / 2 : ℝ)).integrable_sq.congr
      (Eventually.of_forall (fun e => by simp [zeroWalkCorrectedChoice,Function.uncurry,div_eq_mul_inv]))
  · exact ((hDL.add hAL).mul_const (1 / 2 : ℝ)).integrable_sq.congr
      (Eventually.of_forall (fun e => by simp [zeroWalkCorrectedChoice,Function.uncurry,div_eq_mul_inv]))

/-- Equality of the integrated square with the number of steps times the
stationary step variance, for the two actual corrected port sums. -/
theorem zeroWalkCorrectedSum_secondMoment (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (forward : Bool) (i : Fin d)
    (hpos : 0 < zeroWalkRootMass (b := b) (B := B) L M K slope p rank)
    (J : State d → RootedZeroSignedSample b d → ℝ) (hJ : ∀ a, Measurable (J a))
    (hJ2 : ∀ a, MemLp (J a) 2 (zeroObservedLaw b d p rank))
    (hfinite : ∀ a : State d,
      (∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := B) L M K slope a i z|^2)
        ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p)) < ∞) (n : ℕ) :
    let f := zeroWalkCorrectedChoice (B := B) L M K slope i forward J
    let ν := zeroWalkFinitePathLaw L M K slope p rank hr forward n
    let τ := zeroWalkPalmLaw L M K slope p rank ⊗ₘ zeroWalkPortKernel L M K slope forward
    (∫ h, (zeroWalkCenteredSum L M K slope forward f n h)^2 ∂ν) =
      (n : ℝ) * ∫ e, (f e.1 e.2 - zeroWalkPortMean L M K slope forward f e.1)^2 ∂τ := by
  let f := zeroWalkCorrectedChoice (B := B) L M K slope i forward J
  have hf := measurable_zeroWalkCorrectedChoice (B := B) L M K slope i forward J hJ
  exact (zeroWalkCenteredSum_secondMoment L M K slope p rank hr hb hmiss forward hpos f hf
    (zeroWalkCenteredStep_integrable L M K slope p rank hr forward hpos f hf
      (zeroWalkCorrectedChoice_square_integrable L M K slope p rank hr forward i hpos J hJ hJ2 hfinite)) n).2

theorem zeroWalkPortMean_eq_active_sum (L M K slope : ℝ) (forward : Bool)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (v : ZeroWalkView b d B)
    (hnone : f v none = 0) :
    zeroWalkPortMean L M K slope forward f v =
      (∑ q ∈ zeroWalkPorts L M K slope forward v, f v (some q)) /
        (zeroWalkPorts L M K slope forward v).card := by
  rw [zeroWalkPortMean,integral_zeroWalkPortKernel,Fintype.sum_option,hnone,mul_zero,zero_add]
  have hw q : (zeroWalkPortWeight L M K slope forward v (some q)).toReal * f v (some q) =
      if q ∈ zeroWalkPorts L M K slope forward v then
        ((zeroWalkPorts L M K slope forward v).card : ℝ)⁻¹ * f v (some q)
      else 0 := by
    by_cases hq : q ∈ zeroWalkPorts L M K slope forward v <;>
      simp [zeroWalkPortWeight,hq,ENNReal.toReal_inv]
  simp_rw [hw]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.mul_sum,div_eq_inv_mul]

theorem zeroWalkCorrectedChoice_mean (L M K slope : ℝ) (i : Fin d) (forward : Bool)
    (J : State d → RootedZeroSignedSample b d → ℝ) (v : ZeroWalkView b d B) :
    zeroWalkPortMean L M K slope forward (zeroWalkCorrectedChoice L M K slope i forward J) v =
      if forward then observedZeroOutgoingMean (B := B) L M K slope (walkCellSite B 0 v.2) i
        (fun a => J a v.1) v.1
      else observedZeroIncomingMean (B := B) L M K slope (walkCellSite B 0 v.2) i
        (fun a => J a v.1) v.1 := by
  rcases v with ⟨z,t⟩
  rw [zeroWalkPortMean_eq_active_sum _ _ _ _ _ _ _ (by
    cases forward <;> simp [zeroWalkCorrectedChoice,zeroWalkChoiceDisplacement,zeroWalkChoiceCurrent])]
  cases forward
  · simp only [zeroWalkPorts_eq_star_filter,Bool.false_eq_true,ite_false,
      observedZeroIncomingMean,observedZeroStar]
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    have ha := (Finset.mem_filter.mp hq).1
    simp [zeroWalkCorrectedChoice,zeroWalkChoiceDisplacement,zeroWalkChoiceCurrent,
      zeroGeometryDisplacement,observedZeroDisplacement,observedZeroEndpoint,walkCellState,ha]
  · simp only [zeroWalkPorts_eq_star_filter,ite_true,observedZeroOutgoingMean,observedZeroStar]
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    have ha := (Finset.mem_filter.mp hq).1
    simp [zeroWalkCorrectedChoice,zeroWalkChoiceDisplacement,zeroWalkChoiceCurrent,
      zeroGeometryDisplacement,observedZeroDisplacement,observedZeroEndpoint,walkCellState,ha]

end LorentzMirror.Homogenization
