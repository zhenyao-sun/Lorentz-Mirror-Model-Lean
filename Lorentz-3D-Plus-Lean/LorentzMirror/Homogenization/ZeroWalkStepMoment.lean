import LorentzMirror.Homogenization.ZeroWalkPathStationarity
import LorentzMirror.Homogenization.ZeroWalkJumpTail

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- The degree-weighted port experiment inherits the per-incidence
second moment by a finite sum over the original root cell. -/
theorem zeroWalkPortSquare_lt_top (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (forward : Bool)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (f : ZeroWalkView b d B → Port d → ℝ) (hf : Measurable (Function.uncurry f))
    (hfinite : ∀ (t : AmbientCell d B) (q : Port d),
      (∫⁻ z, ENNReal.ofReal (|f (z,t) q|^2) ∂zeroObservedLaw b d p rank) < ∞) :
    (∫⁻ v, ∫⁻ q, (match q with
      | none => 0
      | some q => ENNReal.ofReal (|f v q|^2))
      ∂zeroWalkPortKernel L M K slope forward v ∂zeroWalkPalmLaw L M K slope p rank) < ∞ := by
  let g (v : ZeroWalkView b d B) (q : Option (Port d)) :=
    match q with | none => 0 | some q => ENNReal.ofReal (|f v q|^2)
  let G (v : ZeroWalkView b d B) := ∑ q : Port d, g v (some q)
  let T (v : ZeroWalkView b d B) := ∑ q : Option (Port d),
    zeroWalkPortWeight L M K slope forward v q * g v q
  have hg : Measurable (Function.uncurry g) := by
    apply measurable_from_prod_countable_left
    intro q
    cases q with
    | none => exact measurable_const
    | some q =>
      have hq : Measurable (fun v => f v q) := hf.comp (measurable_id.prodMk (measurable_const (a := q)))
      change Measurable (fun v : ZeroWalkView b d B => ENNReal.ofReal (|f v q|^2))
      simpa only [Real.norm_eq_abs] using (hq.norm.pow_const 2).ennreal_ofReal
  have hT : Measurable T := by
    apply Finset.measurable_sum
    intro q _
    exact ((measurable_zeroWalkPortWeight L M K slope forward).comp
      (measurable_id.prodMk measurable_const)).mul (hg.comp (measurable_id.prodMk measurable_const))
  have hTG (v : ZeroWalkView b d B) : T v ≤ G v := by
    unfold T G
    rw [Fintype.sum_option]
    simp only [show g v none = 0 from rfl,mul_zero,zero_add]
    apply Finset.sum_le_sum
    intro q _
    apply mul_le_of_le_one_left'
    have hw := Finset.single_le_sum (f := zeroWalkPortWeight L M K slope forward v)
      (fun _ _ => zero_le) (Finset.mem_univ (some q))
    exact hw.trans_eq (sum_zeroWalkPortWeight L M K slope forward v)
  have hdeg (v : ZeroWalkView b d B) :
      (zeroWalkDegree L M K slope v.2 v.1 : ℝ≥0∞) ≤ (Fintype.card (Port d) : ℝ≥0∞) := by
    exact_mod_cast Finset.card_le_univ (zeroWalkPorts L M K slope true v)
  have hgFin :
      (∫⁻ z, ∑ t : AmbientCell d B, (Fintype.card (Port d) : ℝ≥0∞) * G (z,t)
        ∂zeroObservedLaw b d p rank) < ∞ := by
    let elem (t : AmbientCell d B) (q : Port d) (z : RootedZeroSignedSample b d) :=
      (Fintype.card (Port d) : ℝ≥0∞) * g (z,t) (some q)
    have hgm t q : Measurable (fun z : RootedZeroSignedSample b d => g (z,t) (some q)) :=
      hg.comp ((measurable_id.prodMk (measurable_const (a := t))).prodMk (measurable_const (a := some q)))
    have hm t q : Measurable (elem t q) :=
      measurable_const.mul (hgm t q)
    have helem t q : (∫⁻ z, elem t q z ∂zeroObservedLaw b d p rank) < ∞ := by
      have hz := hgm t q
      rw [show elem t q = (fun z => (Fintype.card (Port d) : ℝ≥0∞) * g (z,t) (some q)) from rfl,
        lintegral_const_mul _ hz]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (hfinite t q)
    simp_rw [G,Finset.mul_sum]
    change (∫⁻ z, ∑ t, ∑ q, elem t q z ∂zeroObservedLaw b d p rank) < ∞
    rw [lintegral_finsetSum' (f := fun t z => ∑ q, elem t q z) _
      (fun t _ => (Finset.measurable_sum _ fun q _ => hm t q).aemeasurable)]
    refine ENNReal.sum_lt_top.mpr fun t _ => ?_
    rw [lintegral_finsetSum' _ (fun q _ => (hm t q).aemeasurable)]
    exact ENNReal.sum_lt_top.mpr (fun q _ => helem t q)
  simp_rw [lintegral_zeroWalkPortKernel]
  change (∫⁻ v, T v ∂zeroWalkPalmLaw L M K slope p rank) < ∞
  rw [lintegral_zeroWalkPalmLaw L M K slope p rank T hT]
  apply ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hpos)
  refine (lintegral_mono fun z => Finset.sum_le_sum fun t _ => ?_).trans_lt hgFin
  exact mul_le_mul' (hdeg (z,t)) (hTG (z,t))

/-- The actual physical displacement of the sampled route, measured from
its current endpoint. The zero value at an idle choice contributes no mass. -/
noncomputable def zeroWalkChoiceDisplacement (L M K slope : ℝ) (i : Fin d)
    (v : ZeroWalkView b d B) (q : Option (Port d)) : ℝ :=
  match q with
  | none => 0
  | some q => zeroGeometryDisplacement (B := B) L M K slope (walkCellState 0 (v.2,q)) i v.1.1

theorem measurable_zeroWalkChoiceDisplacement (L M K slope : ℝ) (i : Fin d) :
    Measurable (Function.uncurry (zeroWalkChoiceDisplacement (b := b) (B := B) L M K slope i)) := by
  apply measurable_from_prod_countable_left
  intro q
  cases q with
  | none => exact measurable_const
  | some q =>
    apply measurable_from_prod_countable_left
    intro t
    exact (measurable_zeroGeometryDisplacement L M K slope (walkCellState 0 (t,q)) i).comp measurable_fst

theorem zeroWalkChoiceDisplacement_square_lt_top (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (forward : Bool) (i : Fin d)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (hfinite : ∀ a : State d,
      (∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := B) L M K slope a i z|^2)
        ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p)) < ∞) :
    (∫⁻ v, ∫⁻ q, ENNReal.ofReal (|zeroWalkChoiceDisplacement L M K slope i v q|^2)
      ∂zeroWalkPortKernel L M K slope forward v ∂zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank) < ∞ := by
  let f (v : ZeroWalkView b d B) (q : Port d) := zeroWalkChoiceDisplacement L M K slope i v (some q)
  have hf : Measurable (Function.uncurry f) :=
    (measurable_zeroWalkChoiceDisplacement L M K slope i).comp
      (measurable_fst.prodMk ((measurable_of_countable Option.some).comp measurable_snd))
  have he (v : ZeroWalkView b d B) q : ENNReal.ofReal (|zeroWalkChoiceDisplacement L M K slope i v q|^2) =
      match q with | none => 0 | some q => ENNReal.ofReal (|f v q|^2) := by
    cases q <;> simp [f,zeroWalkChoiceDisplacement]
  simp_rw [he]
  apply zeroWalkPortSquare_lt_top L M K slope p rank forward hpos f hf
  intro t q
  let a := walkCellState 0 (t,q)
  let g (z : RootedZeroCutSample b d) := ENNReal.ofReal (|zeroGeometryDisplacement (B := B)
    L M K slope a i z|^2)
  have hg : Measurable g := by
    simpa only [g,Real.norm_eq_abs] using
      ((measurable_zeroGeometryDisplacement (B := B) (b := b) L M K slope a i).norm.pow_const 2).ennreal_ofReal
  change (∫⁻ z, g z.1 ∂zeroObservedLaw b d p rank) < ∞
  rw [(zeroObservedLaw_geometry_preserves (b := b) p rank hr).lintegral_comp hg]
  exact hfinite a

/-- The nested second-moment bound is square integrability on the
actual one-step sampling law. -/
theorem zeroWalkChoice_square_integrable (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (forward : Bool)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (hf : Measurable (Function.uncurry f))
    (hfinite : (∫⁻ v, ∫⁻ q, ENNReal.ofReal (|f v q|^2)
      ∂zeroWalkPortKernel L M K slope forward v ∂zeroWalkPalmLaw L M K slope p rank) < ∞) :
    Integrable (fun e => (f e.1 e.2)^2)
      (zeroWalkPalmLaw L M K slope p rank ⊗ₘ zeroWalkPortKernel L M K slope forward) := by
  let μ := zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank
  let κ := zeroWalkPortKernel (B := B) (b := b) (d := d) L M K slope forward
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_zeroWalkPalmLaw L M K slope p rank hpos
    (zeroWalkRootMass_ne_top L M K slope p rank hr)
  have hmeas : Measurable (fun e : ZeroWalkView b d B × Option (Port d) => (f e.1 e.2)^2) :=
    hf.pow_const 2
  refine ⟨hmeas.aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (μ := μ ⊗ₘ κ)
    (f := fun e : ZeroWalkView b d B × Option (Port d) => (f e.1 e.2)^2)
    (Eventually.of_forall fun e => sq_nonneg (f e.1 e.2))).mpr
  calc
    _ = ∫⁻ v, ∫⁻ q, ENNReal.ofReal ((f v q)^2) ∂κ v ∂μ :=
      Measure.lintegral_compProd hmeas.ennreal_ofReal
    _ < ∞ := by simpa only [sq_abs] using hfinite

end LorentzMirror.Homogenization
