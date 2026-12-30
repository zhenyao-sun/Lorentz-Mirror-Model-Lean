import LorentzMirror.Homogenization.SourceRootedCurrent
import LorentzMirror.Homogenization.RootedVanishingCutWindows

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

theorem current_test_edist_le {X G A : Type*} [MeasurableSpace X] [MeasurableSpace G] [Fintype A]
    (μ : Measure X) [IsProbabilityMeasure μ] (f g : A → X → ℝ)
    (hf : ∀ a, AEStronglyMeasurable (f a) μ) (hg : ∀ a, AEStronglyMeasurable (g a) μ)
    (geometry : X → G) (hgeometry : Measurable geometry)
    (test : G → (A → ℝ) → ℝ) (c : ℝ≥0) (htest : ∀ y, LipschitzWith c (test y))
    (hjoint : Measurable (Function.uncurry test))
    (C : ℝ) (hC : ∀ y u, ‖test y u‖ ≤ C) :
    edist (∫ z, test (geometry z) (fun a => f a z) ∂μ) (∫ z, test (geometry z) (fun a => g a z) ∂μ) ≤
      (c : ℝ≥0∞) * ∑ a, eLpNorm (f a - g a) 2 μ := by
  let F z := test (geometry z) (fun a => f a z)
  let G z := test (geometry z) (fun a => g a z)
  have hF : Integrable F μ := Integrable.of_bound
    (hjoint.comp_aemeasurable (hgeometry.aemeasurable.prodMk
      (aemeasurable_pi_iff.mpr fun a => (hf a).aemeasurable))).aestronglyMeasurable
    C (Eventually.of_forall fun _ => hC _ _)
  have hG : Integrable G μ := Integrable.of_bound
    (hjoint.comp_aemeasurable (hgeometry.aemeasurable.prodMk
      (aemeasurable_pi_iff.mpr fun a => (hg a).aemeasurable))).aestronglyMeasurable
    C (Eventually.of_forall fun _ => hC _ _)
  have hgeom z :
      edist (fun a => f a z) (fun a => g a z) ≤ ∑ a, ‖(f a - g a) z‖ₑ :=
    edist_pi_le_iff.mpr fun a => by
      rw [edist_eq_enorm_sub]
      exact Finset.single_le_sum (f := fun a => ‖f a z - g a z‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ a)
  change edist (∫ z, F z ∂μ) (∫ z, G z ∂μ) ≤ _
  rw [edist_eq_enorm_sub,← integral_sub hF hG]
  calc
    _ ≤ ∫⁻ z, ‖F z - G z‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z, (c : ℝ≥0∞) * ∑ a, ‖(f a - g a) z‖ₑ ∂μ := by
      apply lintegral_mono
      intro z
      change ‖F z - G z‖ₑ ≤ (c : ℝ≥0∞) * ∑ a, ‖(f a - g a) z‖ₑ
      rw [← edist_eq_enorm_sub]
      exact (htest (geometry z) (fun a => f a z) (fun a => g a z)).trans
        (mul_le_mul_right (hgeom z) _)
    _ = (c : ℝ≥0∞) * ∑ a, eLpNorm (f a - g a) 1 μ := by
      rw [lintegral_const_mul' _ (fun z => ∑ a, ‖(f a - g a) z‖ₑ) (by simp),
        lintegral_finsetSum' Finset.univ
          (f := fun a z => ‖(f a - g a) z‖ₑ)
          (fun a _ => ((hf a).sub (hg a)).enorm)]
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun a _ =>
          (eLpNorm_one_eq_lintegral_enorm ((hf a).sub (hg a))).symm)
    _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum fun a _ =>
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)) _

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Uniform approximation by common physical windows identifies
the actual current law as the cut rate tends to zero. Test
evaluations may involve a finite joint family of named incidences
and different coordinate currents. -/
theorem rootedCurrents_geometry_integral_tendsto_zero {A : Type*} [Fintype A]
    (L K M : ℕ) (slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (hmiss : ∀ a : State d,
      ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
        (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (a : A → State d) (i : A → Fin d) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ)
    (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (J0 : A → Lp ℝ 2 (rootedZeroSignedLaw b d p))
    (Jr : (n : ℕ) → A → Lp ℝ 2 (rootedSignedLaw b d p (rates n)))
    (h0 : ∀ j, Tendsto (fun k => eLpNorm ((clipIncidenceCurrent (clip k) ∘
      rootedZeroPolynomialAt (B := B) L M K slope rank (a j) (i j) (order k) (coeff k)) -
        (J0 j : _ → ℝ)) 2 (rootedZeroSignedLaw b d p)) atTop (𝓝 0))
    (hR : ∀ n j k, eLpNorm ((Jr n j : _ → ℝ) - clipIncidenceCurrent (clip k) ∘
      rootedInfinitePolynomialAt (B := B) L M K slope rank (a j) (i j) (order k) (coeff k))
        2 (rootedSignedLaw b d p (rates n)) ≤ δ k)
    (test : RootedZeroCutSample b d → (A → ℝ) → ℝ) (c : ℝ≥0)
    (htest : ∀ y, LipschitzWith c (test y)) (hjoint : Measurable (Function.uncurry test))
    (C : ℝ) (hC : ∀ y u, ‖test y u‖ ≤ C) :
    Tendsto (fun n => ∫ z, test (forgetRootedCuts z) (fun j => Jr n j z) ∂rootedSignedLaw b d p (rates n))
      atTop (𝓝 (∫ z, test z.1 (fun j => J0 j z) ∂rootedZeroSignedLaw b d p)) := by
  let μ n := rootedSignedLaw b d p (rates n)
  let ν := rootedZeroSignedLaw b d p
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ n : IsProbabilityMeasure (μ n) := by unfold μ rootedSignedLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν rootedZeroSignedLaw; infer_instance
  let Pr k j := clipIncidenceCurrent (clip k) ∘ rootedInfinitePolynomialAt (B := B) (b := b)
    L M K slope rank (a j) (i j) (order k) (coeff k)
  let P0 k j := clipIncidenceCurrent (clip k) ∘ rootedZeroPolynomialAt (B := B) (b := b)
    L M K slope rank (a j) (i j) (order k) (coeff k)
  let ar n k := ∫ z, test (forgetRootedCuts z) (fun j => Pr k j z) ∂μ n
  let a0 k := ∫ z, test z.1 (fun j => P0 k j z) ∂ν
  let xr n := ∫ z, test (forgetRootedCuts z) (fun j => Jr n j z) ∂μ n
  let x0 := ∫ z, test z.1 (fun j => J0 j z) ∂ν
  have hPr k j : Measurable (Pr k j) := (lipschitz_clipIncidenceCurrent (clip k)).continuous.measurable.comp
    (measurable_rootedInfinitePolynomialAt (B := B) L M K slope rank (a j) (i j) (order k) (coeff k))
  have hP0 k j : Measurable (P0 k j) := (lipschitz_clipIncidenceCurrent (clip k)).continuous.measurable.comp
    (measurable_rootedZeroPolynomialAt (B := B) L M K slope rank hr (a j) (i j) (order k) (coeff k))
  have hA k : Tendsto (fun n => ar n k) atTop (𝓝 (a0 k)) :=
    rootedInfiniteGeometryWindows_integral_tendsto_zero (B := B) L M K slope rank hr hb p hmiss
      a i (fun _ => order k) (fun _ => coeff k) rates hpos hrates
      (fun y u => test y (fun j => clipIncidenceCurrent (clip k) (u j)))
      (hjoint.comp (measurable_fst.prodMk (measurable_pi_iff.mpr fun j =>
        (lipschitz_clipIncidenceCurrent (clip k)).continuous.measurable.comp
          ((measurable_pi_apply j).comp measurable_snd))))
      C (fun _ _ => hC _ _)
  let r k := (c : ℝ≥0∞) * ∑ _ : A, δ k
  let l k := (c : ℝ≥0∞) * ∑ j, eLpNorm (P0 k j - (J0 j : _ → ℝ)) 2 ν
  have hr k n : edist (xr n) (ar n k) ≤ r k :=
    (current_test_edist_le (μ n) (fun j => (Jr n j : _ → ℝ)) (Pr k)
      (fun j => Lp.aestronglyMeasurable (Jr n j)) (fun j => (hPr k j).aestronglyMeasurable)
      forgetRootedCuts measurable_forgetRootedCuts test c htest hjoint C hC).trans (mul_le_mul_right (Finset.sum_le_sum fun j _ => hR n j k) _)
  have hl k : edist (a0 k) x0 ≤ l k :=
    current_test_edist_le ν (P0 k) (fun j => (J0 j : _ → ℝ))
      (fun j => (hP0 k j).aestronglyMeasurable) (fun j => Lp.aestronglyMeasurable (J0 j))
      Prod.fst measurable_fst test c htest hjoint C hC
  have hrl : Tendsto (fun k => r k + l k) atTop (𝓝 0) := by
    have hmul := (ENNReal.continuous_const_mul (show (c : ℝ≥0∞) ≠ ∞ by simp)).tendsto (0 : ℝ≥0∞)
    have hs1 : Tendsto (fun k => ∑ _ : A, δ k) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.univ : Finset A) (fun _ _ => hδ)
    have hs2 : Tendsto (fun k => ∑ j, eLpNorm (P0 k j - (J0 j : _ → ℝ)) 2 ν)
        atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => h0 j)
    have hr' := hmul.comp hs1
    have hl' := hmul.comp hs2
    simpa only [r,l,Finset.sum_const_zero,Function.comp_apply,mul_zero,add_zero] using hr'.add hl'
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  have hefin : e ≠ ∞ := ne_top_of_le_ne_top (by simp) (min_le_right _ _)
  have hhalf : 0 < e/2 := ENNReal.div_pos he.ne' (by norm_num)
  obtain ⟨k,hk⟩ := (ENNReal.tendsto_nhds_zero.mp hrl _ hhalf).exists
  filter_upwards [(EMetric.tendsto_nhds.mp (hA k)) (e/2) hhalf] with n hn
  change edist (xr n) x0 < ε
  calc
    _ ≤ edist (xr n) (ar n k) + (edist (ar n k) (a0 k) + edist (a0 k) x0) :=
      (edist_triangle _ (ar n k) _).trans (add_le_add le_rfl (edist_triangle _ (a0 k) _))
    _ = (edist (xr n) (ar n k) + edist (a0 k) x0) + edist (ar n k) (a0 k) := by ac_rfl
    _ ≤ (r k + l k) + edist (ar n k) (a0 k) :=
      add_le_add (add_le_add (hr k n) (hl k)) le_rfl
    _ ≤ e/2 + edist (ar n k) (a0 k) := add_le_add hk le_rfl
    _ < e/2 + e/2 := (ENNReal.add_lt_add_iff_left (ENNReal.div_ne_top hefin (by norm_num))).mpr hn
    _ = e := ENNReal.add_halves e
    _ ≤ ε := min_le_left _ _

theorem rootedCurrents_integral_tendsto_zero {A : Type*} [Fintype A]
    (L K M : ℕ) (slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (hmiss : ∀ a : State d,
      ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
        (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (a : A → State d) (i : A → Fin d) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ)
    (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (J0 : A → Lp ℝ 2 (rootedZeroSignedLaw b d p))
    (Jr : (n : ℕ) → A → Lp ℝ 2 (rootedSignedLaw b d p (rates n)))
    (h0 : ∀ j, Tendsto (fun k => eLpNorm ((clipIncidenceCurrent (clip k) ∘
      rootedZeroPolynomialAt (B := B) L M K slope rank (a j) (i j) (order k) (coeff k)) -
        (J0 j : _ → ℝ)) 2 (rootedZeroSignedLaw b d p)) atTop (𝓝 0))
    (hR : ∀ n j k, eLpNorm ((Jr n j : _ → ℝ) - clipIncidenceCurrent (clip k) ∘
      rootedInfinitePolynomialAt (B := B) L M K slope rank (a j) (i j) (order k) (coeff k))
        2 (rootedSignedLaw b d p (rates n)) ≤ δ k)
    (test : (A → ℝ) → ℝ) (c : ℝ≥0) (htest : LipschitzWith c test)
    (C : ℝ) (hC : ∀ u, ‖test u‖ ≤ C) :
    Tendsto (fun n => ∫ z, test (fun j => Jr n j z) ∂rootedSignedLaw b d p (rates n))
      atTop (𝓝 (∫ z, test (fun j => J0 j z) ∂rootedZeroSignedLaw b d p)) :=
  rootedCurrents_geometry_integral_tendsto_zero (B := B) L K M slope rank hr hb p hmiss a i rates hpos hrates
    order coeff clip δ hδ J0 Jr h0 hR (fun _ => test) c (fun _ => htest)
    (htest.continuous.measurable.comp measurable_snd) C (fun _ => hC)

open LorentzMirror.Retention.ClippedProbeScale

/-- The original source parameters give an actual common zero-cut
field, and the positive-rate resolvent currents converge to its
finite joint rooted laws as the cut rate tends to zero. -/
theorem exists_odd_sourceRootedCurrent_geometry_law (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 1 < b ∧ ∃ s : ℝ, 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
        ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank),
          ∃ J0 : State (n+3) → Fin (n+3) → Lp ℝ 2 (rootedZeroSignedLaw b (n+3) p),
            ∀ (rates : ℕ → I), (∀ m, 0 < (rates m : ℝ)) →
              Tendsto (fun m => (rates m : ℝ)) atTop (𝓝 0) →
              ∃ Jr : (m : ℕ) → State (n+3) → Fin (n+3) →
                  Lp ℝ 2 (rootedSignedLaw b (n+3) p (rates m)),
                (∀ m a i, Tendsto (fun top => (rootedFiniteResolventAt_memLp (B := box p)
                  (b := b) top (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
                  (s*p*(box p:ℝ)) rank hr a i p (rates m)).toLp _) atTop
                    (𝓝 (Jr m a i))) ∧
                ∀ (A : Type) [Fintype A] (a : A → State (n+3)) (i : A → Fin (n+3))
                  (test : RootedZeroCutSample b (n+3) → (A → ℝ) → ℝ) (c : ℝ≥0),
                  (∀ y, LipschitzWith c (test y)) → Measurable (Function.uncurry test) →
                  ∀ C : ℝ, (∀ y u, ‖test y u‖ ≤ C) →
                  Tendsto (fun m => ∫ z, test (forgetRootedCuts z) (fun j => Jr m (a j) (i j) z)
                      ∂rootedSignedLaw b (n+3) p (rates m)) atTop
                    (𝓝 (∫ z, test z.1 (fun j => J0 (a j) (i j) z) ∂rootedZeroSignedLaw b (n+3) p)) := by
  obtain ⟨b,hod,hb,s,hs,hsource⟩ := exists_odd_sourceRootedCurrents n
  refine ⟨b,hod,hb,s,hs,?_⟩
  filter_upwards [hsource] with p hp
  intro hB hb' rank hr
  obtain ⟨order,coeff,clip,J0,_,h0,_,δ,hδ,hWindow⟩ := (@hp hB hb').2.1 rank hr
  refine ⟨J0,?_⟩
  intro rates hpos hrates
  choose Jr hJr herr using fun (m : ℕ) (a : State (n+3)) (i : Fin (n+3)) =>
    hWindow (rates m) (hpos m) a i
  refine ⟨Jr,hJr,?_⟩
  intro A inst a i test c ht hjoint C hC
  exact rootedCurrents_geometry_integral_tendsto_zero (B := box p)
    (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
    (s*p*(box p:ℝ)) rank hr hb p (@hp hB hb').1 a i rates hpos hrates order coeff clip
    δ hδ (fun j => J0 (a j) (i j)) (fun m j => Jr m (a j) (i j))
    (fun j => h0 (a j) (i j)) (fun m j => herr m (a j) (i j)) test c ht hjoint C hC

theorem exists_odd_sourceRootedCurrent_law (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 1 < b ∧ ∃ s : ℝ, 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
        ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank),
          ∃ J0 : State (n+3) → Fin (n+3) → Lp ℝ 2 (rootedZeroSignedLaw b (n+3) p),
            ∀ (rates : ℕ → I), (∀ m, 0 < (rates m : ℝ)) →
              Tendsto (fun m => (rates m : ℝ)) atTop (𝓝 0) →
              ∃ Jr : (m : ℕ) → State (n+3) → Fin (n+3) →
                  Lp ℝ 2 (rootedSignedLaw b (n+3) p (rates m)),
                (∀ m a i, Tendsto (fun top => (rootedFiniteResolventAt_memLp (B := box p)
                  (b := b) top (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
                  (s*p*(box p:ℝ)) rank hr a i p (rates m)).toLp _) atTop
                    (𝓝 (Jr m a i))) ∧
                ∀ (A : Type) [Fintype A] (a : A → State (n+3)) (i : A → Fin (n+3))
                  (test : (A → ℝ) → ℝ) (c : ℝ≥0), LipschitzWith c test →
                  ∀ C : ℝ, (∀ u, ‖test u‖ ≤ C) →
                  Tendsto (fun m => ∫ z, test (fun j => Jr m (a j) (i j) z)
                      ∂rootedSignedLaw b (n+3) p (rates m)) atTop
                    (𝓝 (∫ z, test (fun j => J0 (a j) (i j) z) ∂rootedZeroSignedLaw b (n+3) p)) := by
  obtain ⟨b,hod,hb,s,hs,hsource⟩ := exists_odd_sourceRootedCurrent_geometry_law n
  refine ⟨b,hod,hb,s,hs,?_⟩
  filter_upwards [hsource] with p hp
  intro hB hb' rank hr
  obtain ⟨J0,hJ0⟩ := @hp hB hb' rank hr
  refine ⟨J0,?_⟩
  intro rates hpos hrates
  obtain ⟨Jr,hJr,hjoint⟩ := hJ0 rates hpos hrates
  refine ⟨Jr,hJr,?_⟩
  intro A inst a i test c ht C hC
  exact hjoint A a i (fun _ => test) c (fun _ => ht)
    (ht.continuous.measurable.comp measurable_snd) C (fun _ => hC)

end LorentzMirror.Homogenization
