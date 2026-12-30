import LorentzMirror.Homogenization.SpatialFluxDisplacementCancellation
import LorentzMirror.Homogenization.ZeroWalkJumpTail
import Mathlib.MeasureTheory.Function.L2Space

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention ClippedProbeScale

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- The current times physical displacement is integrable on the observed
law by the two actual per-incidence second moments. -/
theorem integrable_zeroTailCurrentDisplacement (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (j : Fin d)
    (J : State d → Lp ℝ 2 (zeroObservedLaw b d p rank)) (a : State d)
    (hD : (∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := B)
      L M K slope a j z|^2) ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p)) < ∞) :
    Integrable (zeroTailCurrentDisplacement (B := B) L M K slope j (fun t => J t) a)
      (zeroObservedLaw b d p rank) := by
  let μ := zeroObservedLaw b d p rank
  let D (z : RootedZeroSignedSample b d) := zeroGeometryDisplacement (B := B) L M K slope a j z.1
  have hm : Measurable D := (measurable_zeroGeometryDisplacement (B := B)
    L M K slope a j).comp measurable_fst
  have hD' : Integrable (fun z => D z ^ 2) μ := by
    refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg (D z))).mpr
    have hg : Measurable (fun z : RootedZeroCutSample b d =>
        ENNReal.ofReal (|zeroGeometryDisplacement (B := B) L M K slope a j z|^2)) := by
      simpa only [Real.norm_eq_abs] using
        ((measurable_zeroGeometryDisplacement (B := B) L M K slope a j).norm.pow_const 2).ennreal_ofReal
    simpa only [sq_abs,D] using
      ((zeroObservedLaw_geometry_preserves p rank hr).lintegral_comp hg).trans_lt hD
  have hJ : Integrable (fun z => J a z ^ 2) μ :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (J a))).mp (Lp.memLp (J a))
  refine (hJ.add hD').mono'
    (measurable_zeroTailCurrentDisplacement (B := B) L M K slope j (fun t => J t)
      (fun t => (Lp.stronglyMeasurable (J t)).measurable) a).aestronglyMeasurable ?_
  refine Eventually.of_forall fun z => ?_
  change ‖zeroTailCurrentDisplacement (B := B) L M K slope j (fun t => J t) a z‖ ≤ J a z ^ 2 + D z ^ 2
  by_cases hout : zeroOutgoing (B := B) L M K slope a z
  · cases he : observedZeroEndpoint (B := B) L M K slope a z with
    | none => simpa [zeroTailCurrentDisplacement,hout,he] using add_nonneg (sq_nonneg (J a z)) (sq_nonneg (D z))
    | some e =>
      cases e with
      | inr t => simpa [zeroTailCurrentDisplacement,hout,he] using add_nonneg (sq_nonneg (J a z)) (sq_nonneg (D z))
      | inl t =>
        have hD : D z = realSite t.1 j - realSite a.1 j := by
          unfold D zeroGeometryDisplacement
          rw [if_pos hout.1]
          change ((observedZeroEndpoint (B := B) L M K slope a z).map _).getD 0 = _
          simp [he,rootedDartPosition]
        rw [zeroTailCurrentDisplacement,if_pos hout,he]
        change ‖J a z * (realSite t.1 j - realSite a.1 j)‖ ≤ _
        rw [← hD,Real.norm_eq_abs,abs_mul]
        nlinarith [sq_nonneg (|J a z| - |D z|),sq_abs (J a z),sq_abs (D z),
          sq_nonneg (J a z),sq_nonneg (D z)]
  · simpa [zeroTailCurrentDisplacement,hout] using add_nonneg (sq_nonneg (J a z)) (sq_nonneg (D z))

/-- The outgoing current–displacement coefficient of (32), on the same
observed law as its window approximants, has zero mean. -/
theorem observedPolynomialLimit_currentDisplacement_mean_zero (L M K : ℕ) (slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (i j : Fin d) (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ)
    (hclip : ∀ n, 0 ≤ clip n)
    (J : State d → Lp ℝ 2 (zeroObservedLaw b d p rank))
    (hJ : ∀ a, Tendsto (fun n => eLpNorm ((clipIncidenceCurrent (clip n) ∘
      observedZeroPolynomial (B := B) (b := b) L M K slope a i (order n) (coeff n)) -
      (J a : _ → ℝ)) 2 (zeroObservedLaw b d p rank)) atTop (𝓝 0))
    (hcov : ∀ q a, ∀ᵐ z ∂zeroObservedLaw b d p rank,
      J a (shiftZeroObserved (B := B) q z) = J (shiftState (cellOffset B q) a) z)
    (hD : ∀ a : State d, (∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := B)
      L M K slope a j z|^2) ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p)) < ∞) :
    (∫ z, ∑ a : WalkCellPort d B,
      zeroTailCurrentDisplacement (B := B) L M K slope j (fun t => J t) (walkCellState 0 a) z
      ∂zeroObservedLaw b d p rank) = 0 :=
  integral_zeroTailCurrentDisplacement_sum_eq_zero (B := B) L M K slope p rank hr hb hmiss j
    (fun a => J a) (fun a => (Lp.stronglyMeasurable (J a)).measurable) hcov
    (ae_observedZeroCurrent_reciprocal (B := B) L M K slope p rank hr hb hmiss i order coeff clip hclip J hJ)
    (fun a => ae_observedZeroCurrent_flip (B := B) L M K slope p rank hr a i order coeff clip hclip (J a) (hJ a))
    (fun a => integrable_zeroTailCurrentDisplacement L M K slope p rank hr j J
      (walkCellState 0 a) (hD (walkCellState 0 a)))

/-- The stationary realization of the original rooted current has the
same rooted L² representative and zero mean current–displacement. -/
theorem exists_observedRootedCurrent_with_displacement_mean_zero
    (L M K : ℕ) (slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ)
    (hclip : ∀ n, 0 ≤ clip n) (J : State d → Fin d → Lp ℝ 2 (rootedZeroSignedLaw b d p))
    (hJ : ∀ a i, Tendsto (fun n => eLpNorm ((clipIncidenceCurrent (clip n) ∘
      rootedZeroPolynomialAt (B := B) L M K slope rank a i (order n) (coeff n)) -
      (J a i : _ → ℝ)) 2 (rootedZeroSignedLaw b d p)) atTop (𝓝 0))
    (hD : ∀ (a : State d) (j : Fin d), (∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := B)
      L M K slope a j z|^2) ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p)) < ∞) :
    ∃ H : State d → Fin d → Lp ℝ 2 (zeroObservedLaw b d p rank),
      (∀ a i, Lp.compMeasurePreserving (observeZeroSigns rank)
        (observeZeroSigns_preserves p rank hr) (H a i) = J a i) ∧
      ∀ i j, (∫ z, ∑ a : WalkCellPort d B,
        zeroTailCurrentDisplacement (B := B) L M K slope j (fun t => H t i) (walkCellState 0 a) z
        ∂zeroObservedLaw b d p rank) = 0 := by
  obtain ⟨H,hPull,hCov,hWin⟩ := stationaryZeroCurrent_of_rooted_limit (B := B)
    L M K slope rank hr p hb order coeff clip hclip J hJ
  refine ⟨H,hPull,fun i j => observedPolynomialLimit_currentDisplacement_mean_zero
    L M K slope p rank hr hb hmiss i j order coeff clip hclip (fun a => H a i) (fun a => hWin a i)
      (fun q a => ?_) (fun a => hD a j)⟩
  have h := Lp.coeFn_compMeasurePreserving (H a i)
    (shiftZeroObserved_preserves (B := B) p q rank hr)
  rw [hCov q a i] at h
  exact h.symm

/-- On the actual dilute source scales, the original rooted current has
an observed realization with vanishing displacement mean. The
incidence moment and absence of missing returns come from the same
source choice as the rooted current. -/
theorem exists_odd_sourceCurrentDisplacement_mean_zero (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 1 < b ∧ ∃ s : ℝ, 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
        ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank),
        ∃ (J : State (n+3) → Fin (n+3) → Lp ℝ 2 (rootedZeroSignedLaw b (n+3) p))
          (H : State (n+3) → Fin (n+3) → Lp ℝ 2 (zeroObservedLaw b (n+3) p rank))
          (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ),
          (∀ a i, Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (clip j) ∘
            rootedZeroPolynomialAt (B := box p) (b := b) (lineMarkQuota p)
              (sourceTrailMarkQuota (n+3) p) (expansionSliceQuota p) (s*p*(box p:ℝ))
              rank a i (order j) (coeff j)) - (J a i : _ → ℝ)) 2 (rootedZeroSignedLaw b (n+3) p))
              atTop (𝓝 0)) ∧
          (∀ a i, Lp.compMeasurePreserving (observeZeroSigns rank)
            (observeZeroSigns_preserves p rank hr) (H a i) = J a i) ∧
          ∀ i j, (∫ z, ∑ a : WalkCellPort (n+3) (box p),
            zeroTailCurrentDisplacement (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p)
              (expansionSliceQuota p) (s*p*(box p:ℝ)) j (fun t => H t i) (walkCellState 0 a) z
            ∂zeroObservedLaw b (n+3) p rank) = 0 := by
  obtain ⟨b,ho,hb,s,hs,hp⟩ := exists_odd_sourceRootedCurrents_with_jumpSquare n
  refine ⟨b,ho,hb,s,hs,?_⟩
  filter_upwards [hp] with p hp
  intro hB hBase rank hr
  have hsource := @hp hB hBase
  obtain ⟨order,coeff,clip,J,hclip,hJ,_,_⟩ := hsource.2.2.1 rank hr
  obtain ⟨H,hPull,hmean⟩ := exists_observedRootedCurrent_with_displacement_mean_zero
    (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p) (expansionSliceQuota p)
    (s*p*(box p:ℝ)) p rank hr hb hsource.2.1 order coeff clip hclip J hJ hsource.1
  exact ⟨J,H,order,coeff,clip,hJ,hPull,hmean⟩

end LorentzMirror.Homogenization
