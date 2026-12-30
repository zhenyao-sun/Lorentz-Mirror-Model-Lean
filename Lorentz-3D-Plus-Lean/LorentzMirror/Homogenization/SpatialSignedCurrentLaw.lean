import LorentzMirror.Homogenization.RootedVanishingCurrent
import LorentzMirror.Homogenization.SpatialOutgoingExhaustion

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Full resolvent current evaluations converge jointly with the
actual outgoing-port observations and the original geometry. -/
theorem rootedCurrents_signedGeometry_integral_tendsto_zero {A P : Type*} [Fintype A] [Fintype P]
    (L K M : ℕ) (slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (hmiss : ∀ a : State d,
      ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
        (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (a : A → State d) (i : A → Fin d) (probe : P → State d) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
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
    (test : (RootedZeroCutSample b d × (P → Bool)) → (A → ℝ) → ℝ) (c : ℝ≥0)
    (htest : ∀ y, LipschitzWith c (test y)) (hjoint : Measurable (Function.uncurry test))
    (C : ℝ) (hC : ∀ y u, ‖test y u‖ ≤ C) :
    Tendsto (fun n => ∫ z, test (forgetRootedCuts z,fun l => rootedInfiniteOutgoing (B := B) L M K slope rank (probe l) z) (fun j => Jr n j z) ∂rootedSignedLaw b d p (rates n))
      atTop (𝓝 (∫ z, test (z.1,fun l => rootedZeroOutgoing (B := B) L M K slope rank (probe l) z) (fun j => J0 j z) ∂rootedZeroSignedLaw b d p)) := by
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
  let geomR (z : RootedSignedSample b d) :=
    (forgetRootedCuts z,fun l => rootedInfiniteOutgoing (B := B) L M K slope rank (probe l) z)
  let geom0 (z : RootedZeroSignedSample b d) :=
    (z.1,fun l => rootedZeroOutgoing (B := B) L M K slope rank (probe l) z)
  have hgeomR : Measurable geomR := measurable_forgetRootedCuts.prodMk
    (measurable_pi_iff.mpr fun l => measurable_rootedInfiniteOutgoing (B := B) L M K slope rank (probe l))
  have hgeom0 : Measurable geom0 := measurable_fst.prodMk
    (measurable_pi_iff.mpr fun l => measurable_rootedZeroOutgoing (B := B) L M K slope rank hr (probe l))
  let ar n k := ∫ z, test (geomR z) (fun j => Pr k j z) ∂μ n
  let a0 k := ∫ z, test (geom0 z) (fun j => P0 k j z) ∂ν
  let xr n := ∫ z, test (geomR z) (fun j => Jr n j z) ∂μ n
  let x0 := ∫ z, test (geom0 z) (fun j => J0 j z) ∂ν
  have hPr k j : Measurable (Pr k j) := (lipschitz_clipIncidenceCurrent (clip k)).continuous.measurable.comp
    (measurable_rootedInfinitePolynomialAt (B := B) L M K slope rank (a j) (i j) (order k) (coeff k))
  have hP0 k j : Measurable (P0 k j) := (lipschitz_clipIncidenceCurrent (clip k)).continuous.measurable.comp
    (measurable_rootedZeroPolynomialAt (B := B) L M K slope rank hr (a j) (i j) (order k) (coeff k))
  have hA k : Tendsto (fun n => ar n k) atTop (𝓝 (a0 k)) := by
    have ht : Measurable (Function.uncurry
        (fun (y : RootedZeroCutSample b d) (u : (A → ℝ) × (P → Bool)) =>
          test (y,u.2) (fun j => clipIncidenceCurrent (clip k) (u.1 j)))) :=
      hjoint.comp ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
        (measurable_pi_iff.mpr fun j =>
          (lipschitz_clipIncidenceCurrent (clip k)).continuous.measurable.comp
            ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))))
    exact rootedInfiniteSignedWindows_integral_tendsto_zero (B := B) L M K slope rank hr hb p hmiss
      a i (fun _ => order k) (fun _ => coeff k) probe rates hpos hrates
      (fun y u => test (y,u.2) (fun j => clipIncidenceCurrent (clip k) (u.1 j))) ht
      C (fun _ _ => hC _ _)
  let r k := (c : ℝ≥0∞) * ∑ _ : A, δ k
  let l k := (c : ℝ≥0∞) * ∑ j, eLpNorm (P0 k j - (J0 j : _ → ℝ)) 2 ν
  have hr k n : edist (xr n) (ar n k) ≤ r k :=
    (current_test_edist_le (μ n) (fun j => (Jr n j : _ → ℝ)) (Pr k)
      (fun j => Lp.aestronglyMeasurable (Jr n j)) (fun j => (hPr k j).aestronglyMeasurable)
      geomR hgeomR test c htest hjoint C hC).trans (mul_le_mul_right (Finset.sum_le_sum fun j _ => hR n j k) _)
  have hl k : edist (a0 k) x0 ≤ l k :=
    current_test_edist_le ν (P0 k) (fun j => (J0 j : _ → ℝ))
      (fun j => (hP0 k j).aestronglyMeasurable) (fun j => Lp.aestronglyMeasurable (J0 j))
      geom0 hgeom0 test c htest hjoint C hC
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

open LorentzMirror.Retention.ClippedProbeScale

set_option maxHeartbeats 900000 in
theorem exists_odd_sourceRootedCurrent_signedGeometry_law (n : ℕ) :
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
                ∀ (A P : Type) [Fintype A] [Fintype P] (a : A → State (n+3)) (i : A → Fin (n+3))
                  (probe : P → State (n+3))
                  (test : (RootedZeroCutSample b (n+3) × (P → Bool)) → (A → ℝ) → ℝ) (c : ℝ≥0),
                  (∀ y, LipschitzWith c (test y)) → Measurable (Function.uncurry test) →
                  ∀ C : ℝ, (∀ y u, ‖test y u‖ ≤ C) →
                  Tendsto (fun m => ∫ z, test (forgetRootedCuts z,fun k => rootedInfiniteOutgoing (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p)
                        (expansionSliceQuota p) (s*p*(box p:ℝ)) rank (probe k) z) (fun j => Jr m (a j) (i j) z)
                      ∂rootedSignedLaw b (n+3) p (rates m)) atTop
                    (𝓝 (∫ z, test (z.1,fun k => rootedZeroOutgoing (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p)
                        (expansionSliceQuota p) (s*p*(box p:ℝ)) rank (probe k) z) (fun j => J0 (a j) (i j) z) ∂rootedZeroSignedLaw b (n+3) p)) := by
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
  intro A P instA instP a i probe test c ht hjoint C hC
  exact rootedCurrents_signedGeometry_integral_tendsto_zero (B := box p)
    (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
    (s*p*(box p:ℝ)) rank hr hb p (@hp hB hb').1 a i probe rates hpos hrates order coeff clip
    δ hδ (fun j => J0 (a j) (i j)) (fun m j => Jr m (a j) (i j))
    (fun j => h0 (a j) (i j)) (fun m j => herr m (a j) (i j)) test c ht hjoint C hC

end LorentzMirror.Homogenization
