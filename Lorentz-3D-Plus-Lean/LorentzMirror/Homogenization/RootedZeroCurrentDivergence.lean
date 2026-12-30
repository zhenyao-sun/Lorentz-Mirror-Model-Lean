import LorentzMirror.Homogenization.RootedZeroCurrentLimit

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

private theorem clipOne_abs_sub_le (x y : ℝ) :
    |clipIncidenceCurrent 1 x - clipIncidenceCurrent 1 y| ≤ |x-y| := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    (lipschitz_clipIncidenceCurrent 1).dist_le_mul x y

private theorem clipOne_eq_zero_iff (x : ℝ) : clipIncidenceCurrent 1 x = 0 ↔ x = 0 := by
  unfold clipIncidenceCurrent
  by_cases h : x ≤ 1
  · rw [min_eq_right h]
    by_cases hl : -1 ≤ x
    · rw [max_eq_right hl]
    · rw [max_eq_left (le_of_not_ge hl)]
      constructor <;> intro hh <;> linarith
  · rw [min_eq_left (le_of_not_ge h),max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    constructor <;> intro hh <;> linarith

/-- The uncut forcing is the signed coordinate displacement of the
actual named rays from the given site. -/
noncomputable def rootedZeroForcingAt (L M K : ℕ) (slope : ℝ)
    (rank : State d → ℕ) (a : State d) (i : Fin d) (z : RootedZeroSignedSample b d) : ℝ :=
  rootedZeroNamedWindow (B := B) L M K slope rank true a i 1 (fun _ => 1) z

theorem rootedZeroForcingAt_eq (L M K : ℕ) (slope : ℝ)
    (rank : State d → ℕ) (a : State d) (i : Fin d) (z : RootedZeroSignedSample b d) :
    rootedZeroForcingAt (B := B) L M K slope rank a i z =
      let ω : Environment d := fun x => (z.1.2 x).2
      zeroCurrentForce ω (zeroSampleCore (B := B) L M K slope z.1)
        (zeroPathForward rank z.2 ω) i a.1 := by
  simp [rootedZeroForcingAt,rootedZeroNamedWindow,zeroNamedWindow,zeroPolynomialPotential]

private theorem finite_named_forcing (L K M : ℕ) (slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d) (i : Fin d)
    (n : ℕ) (z : RootedSignedSample b d) :
    rootedFiniteNamedWindow (B := B) L M K slope rank hr n true a i 1 (fun _ => 1) z =
      rootedFiniteForcingAt (B := B) L M K slope rank hr n a.1 i z := by
  simp [rootedFiniteNamedWindow,finiteNamedWindow,finiteNamedPolynomialPotential,rootedFiniteForcingAt]

/-- An actual uncut coordinate current is divergence-compatible once
the common windows approximate all the incidences of its finite
physical star. The forcing is read jointly with those windows. -/
theorem rootedZeroCurrent_divergence
    (L K M : ℕ) (slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (hmiss : ∀ a : State d,
      ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
        (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (a : State d) (i : Fin d) (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ)
    (clip : ℕ → ℝ) (error : ℕ → ℝ≥0∞) (herror : Tendsto error atTop (𝓝 0))
    (hwindow : ∀ j q, ∀ᶠ n in atTop,
      eLpNorm (fun z => rootedFiniteResolventAt (B := B) L M K slope rank hr n (a.1,q) i z -
        clipIncidenceCurrent (clip j) (rootedFinitePolynomialAt (B := B) (b := b)
          L M K slope rank hr n (a.1,q) i (order j) (coeff j) z))
        2 (rootedSignedLaw b d p 0) ≤ error j)
    (J : Port d → Lp ℝ 2 (rootedZeroSignedLaw b d p))
    (hJ : ∀ q, Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (clip j) ∘
        rootedZeroPolynomialAt (B := B) (b := b) L M K slope rank (a.1,q) i (order j) (coeff j)) -
          (J q : _ → ℝ)) 2 (rootedZeroSignedLaw b d p)) atTop (𝓝 0)) :
    ∀ᵐ z ∂rootedZeroSignedLaw b d p, -(∑ q, J q z) =
      rootedZeroForcingAt (B := B) L M K slope rank a i z := by
  let μ := rootedSignedLaw b d p 0
  let ν := rootedZeroSignedLaw b d p
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν rootedZeroSignedLaw; infer_instance
  let F n j q := clipIncidenceCurrent (clip j) ∘ rootedFinitePolynomialAt (B := B) (b := b)
    L M K slope rank hr n (a.1,q) i (order j) (coeff j)
  let G j q := clipIncidenceCurrent (clip j) ∘ rootedZeroPolynomialAt (B := B) (b := b)
    L M K slope rank (a.1,q) i (order j) (coeff j)
  let H := rootedZeroForcingAt (B := B) (b := b) L M K slope rank a i
  let hf n := rootedFiniteForcingAt (B := B) (b := b) L M K slope rank hr n a.1 i
  let R n q := rootedFiniteResolventAt (B := B) (b := b) L M K slope rank hr n (a.1,q) i
  let E n j z := clipIncidenceCurrent 1 (hf n z + ∑ q, F n j q z)
  let D j z := clipIncidenceCurrent 1 (H z + ∑ q, G j q z)
  have hE (n j : ℕ) : Measurable (E n j) := by
    apply (lipschitz_clipIncidenceCurrent 1).continuous.measurable.comp
    apply Measurable.add
    · have hEq : hf n = rootedFiniteNamedWindow (B := B) (b := b) L M K slope
          rank hr n true a i 1 (fun _ => 1) :=
        funext fun z => (finite_named_forcing L K M slope rank hr a i n z).symm
      rw [hEq]
      exact measurable_rootedFiniteNamedWindow (B := B) (b := b) L M K slope
        rank hr n true a i 1 (fun _ => 1)
    · exact Finset.measurable_sum _ fun q _ =>
        (lipschitz_clipIncidenceCurrent (clip j)).continuous.measurable.comp
          (measurable_rootedFinitePolynomialAt (B := B) L M K slope rank hr n (a.1,q) i (order j) (coeff j))
  have hH : Measurable H := measurable_rootedZeroNamedWindow (B := B) (b := b)
    L M K slope rank hr true a i 1 (fun _ => 1)
  have hG j q : Measurable (G j q) :=
    (lipschitz_clipIncidenceCurrent (clip j)).continuous.measurable.comp
      (measurable_rootedZeroPolynomialAt (B := B) L M K slope rank hr (a.1,q) i (order j) (coeff j))
  have hD j : Measurable (D j) := (lipschitz_clipIncidenceCurrent 1).continuous.measurable.comp
    (hH.add (Finset.measurable_sum _ fun q _ => hG j q))
  have hClipBound (x : ℝ) : ‖(clipIncidenceCurrent 1 x)^2‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg (clipIncidenceCurrent 1 x))
      (abs_clipIncidenceCurrent_le (by norm_num : (0 : ℝ) ≤ 1) x) 2
  have hDlim j : Tendsto (fun n => eLpNorm (E n j) 2 μ) atTop (𝓝 (eLpNorm (D j) 2 ν)) := by
    let potential : Option (Port d) → Bool := Option.isNone
    let site (q : Option (Port d)) : State d := (a.1,q.getD a.2)
    let ord (q : Option (Port d)) := if q.isNone then 1 else order j
    let cf (q : Option (Port d)) := if q.isNone then (fun _ => 1) else coeff j
    let test (u : Option (Port d) → ℝ) :=
      (clipIncidenceCurrent 1 (u none + ∑ q, clipIncidenceCurrent (clip j) (u (some q))))^2
    have ht : Measurable test :=
      ((lipschitz_clipIncidenceCurrent 1).continuous.measurable.comp
        ((measurable_pi_apply none).add (Finset.measurable_sum _ fun q _ =>
        (lipschitz_clipIncidenceCurrent (clip j)).continuous.measurable.comp
          (measurable_pi_apply (some q))))).pow_const _
    have h := rootedZeroNamedWindows_integral_tendsto (B := B) L M K slope rank hr hb p hmiss
      potential site (fun _ => i) ord cf test ht 1 (fun _ => hClipBound _)
    have hi : Tendsto (fun n => ∫ z, (E n j z)^2 ∂μ) atTop
        (𝓝 (∫ z, (D j z)^2 ∂ν)) := by
      simpa only [test,potential,site,ord,cf,Option.isNone_none,Option.isNone_some,
        Option.getD_none,Option.getD_some,ite_true,ite_false,Bool.false_eq_true,E,D,H,hf,
        rootedZeroForcingAt,finite_named_forcing,rootedFiniteNamedWindow,finiteNamedWindow,
        rootedFinitePolynomialAt,finiteNamedPolynomialPotential,Finset.range_one,Finset.sum_singleton,
        one_mul,Function.iterate_zero,Function.id_comp,id_eq,rootedFiniteForcingAt,rootedZeroNamedWindow,zeroNamedWindow,rootedZeroPolynomialAt,
        F,G,Function.comp_apply,Prod.mk.eta] using h
    have hEi n : Integrable (fun z => (E n j z)^2) μ := Integrable.of_bound
      ((hE n j).pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun _ => hClipBound _)
    have hDi : Integrable (fun z => (D j z)^2) ν := Integrable.of_bound
      ((hD j).pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun _ => hClipBound _)
    have hh := ((ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).tendsto
      (ENNReal.ofReal (∫ z, (D j z)^2 ∂ν))).comp (ENNReal.tendsto_ofReal hi)
    rw [rootedError_norm_eq_root_meanSquare ν _ (hD j) hDi]
    exact hh.congr (fun n => (rootedError_norm_eq_root_meanSquare μ _ (hE n j) (hEi n)).symm)
  have hdBound j : eLpNorm (D j) 2 ν ≤ ∑ _ : Port d, error j := by
    apply le_of_tendsto (hDlim j)
    filter_upwards [eventually_all.mpr (hwindow j)] with n hn
    have hle : eLpNorm (E n j) 2 μ ≤ eLpNorm (∑ q, (F n j q - R n q)) 2 μ := by
      apply eLpNorm_mono_ae (hE n j).aestronglyMeasurable
      filter_upwards with z
      have hrs := rootedFiniteResolvent_divergence (B := B) L M K slope rank hr n a.1 i z
      change -(∑ q, R n q z) = hf n z at hrs
      simp only [E,Real.norm_eq_abs,Finset.sum_apply,Pi.sub_apply,Finset.sum_sub_distrib,← hrs]
      simpa only [clipIncidenceCurrent, show (max (-1) (min 1 (0 : ℝ))) = 0 by norm_num,
        sub_zero,sub_eq_add_neg, neg_zero,zero_add,add_comm] using clipOne_abs_sub_le (-(∑ q, R n q z) + ∑ q, F n j q z) 0
    refine hle.trans ((eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun q _ => ?_))
    rw [← neg_sub, eLpNorm_neg]
    exact hn q
  let Dlimit z := clipIncidenceCurrent 1 (H z + ∑ q, J q z)
  have hsum : AEStronglyMeasurable (fun z => ∑ q, J q z) ν := by
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun q _ => Lp.aestronglyMeasurable (J q)
  have hDlimit : AEStronglyMeasurable Dlimit ν :=
    (lipschitz_clipIncidenceCurrent 1).continuous.comp_aestronglyMeasurable
      (hH.aestronglyMeasurable.add hsum)
  have hdist j : eLpNorm (Dlimit - D j) 2 ν ≤ ∑ q, eLpNorm (G j q - (J q : _ → ℝ)) 2 ν := by
    refine (eLpNorm_mono_ae (hDlimit.sub (hD j).aestronglyMeasurable) ?_).trans
      ((eLpNorm_sum_le (f := fun q => G j q - (J q : _ → ℝ)) (by norm_num)))
    filter_upwards with z
    simp only [Dlimit,D,Pi.sub_apply,Real.norm_eq_abs,Finset.sum_apply,Finset.sum_sub_distrib]
    simpa only [add_sub_add_left_eq_sub,abs_sub_comm] using
      clipOne_abs_sub_le (H z + ∑ q, J q z) (H z + ∑ q, G j q z)
  have hfinal j : eLpNorm Dlimit 2 ν ≤
      (∑ q, eLpNorm (G j q - (J q : _ → ℝ)) 2 ν) + ∑ _ : Port d, error j := by
    calc
      _ = eLpNorm ((Dlimit - D j) + D j) 2 ν := by rw [sub_add_cancel]
      _ ≤ _ := (eLpNorm_add_le (by norm_num)).trans (add_le_add (hdist j) (hdBound j))
  have hlim : Tendsto (fun j =>
      (∑ q, eLpNorm (G j q - (J q : _ → ℝ)) 2 ν) + ∑ _ : Port d, error j) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero,add_zero] using
      (tendsto_finsetSum Finset.univ (fun q _ => hJ q)).add
        (tendsto_finsetSum (Finset.univ : Finset (Port d)) (fun _ _ => herror))
  have hz : eLpNorm Dlimit 2 ν = 0 :=
    le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hfinal)) zero_le
  filter_upwards [(eLpNorm_eq_zero_iff (by norm_num)).mp hz] with z hz
  have he := (clipOne_eq_zero_iff _).mp hz
  change H z + ∑ q, J q z = 0 at he
  linarith

end LorentzMirror.Homogenization
