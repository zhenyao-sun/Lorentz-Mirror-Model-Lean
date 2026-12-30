import LorentzMirror.Homogenization.PhysicalFluxArrivalMoments
import LorentzMirror.Homogenization.PhysicalFluxCurrentDivergence

open Filter MeasureTheory
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention LorentzMirror.Retention.ClippedProbeScale

/-- A uniformly clipped approximation with a fixed finite error
bounds the original source core-port current uniformly in space and
the positive cut rate. -/
theorem rootedFlux_current_eLpNorm_le_of_window (L M K h p : ℝ)
    (rank : State d → ℕ) (rate : I) [NeZero B] [NeZero b]
    (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (A : ℝ≥0∞)
    (J : Lp ℝ 2 (rootedSignedLaw b d p rate))
    (hJ : eLpNorm ((J : _ → ℝ) - clipIncidenceCurrent C ∘ rootedInfinitePolynomialAt (B := B)
      L M K h rank a i N coeff) 2 (rootedSignedLaw b d p rate) ≤ A) :
    eLpNorm (J : _ → ℝ) 2 (rootedSignedLaw b d p rate) ≤ A + ENNReal.ofReal C := by
  let μ := rootedSignedLaw b d p rate
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  let F := clipIncidenceCurrent C ∘ rootedInfinitePolynomialAt (B := B) (b := b) L M K h rank a i N coeff
  have hm : Measurable F := (lipschitz_clipIncidenceCurrent C).continuous.measurable.comp
    (measurable_rootedInfinitePolynomialAt (B := B) L M K h rank a i N coeff)
  have hF : eLpNorm F 2 μ ≤ ENNReal.ofReal C := by
    have h := eLpNorm_le_of_ae_bound (μ := μ) (p := 2) hm.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        change ‖clipIncidenceCurrent C _‖ ≤ C
        simpa only [Real.norm_eq_abs] using abs_clipIncidenceCurrent_le hC _)
    simpa only [measure_univ,ENNReal.one_rpow,one_mul] using h
  calc
    _ = eLpNorm (((J : _ → ℝ)-F)+F) 2 μ := by rw [sub_add_cancel]
    _ ≤ _ := (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add hJ hF)

/-- The chosen source witness gives both endpoint fourth moments and
strong convergence to the true divergent current on the identical
geometry. An independently chosen source branch is unnecessary. -/
theorem sourceFluxMoments_and_edgeCurrent_of_witness (n b : ℕ)
    (hb : 16*(3^(n+3)+2) ≤ b) (hb' : 4*(n+3)*(12+30*(n+6)) < b)
    (s : ℝ) (hs : 0 < s)
    (hw : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
      FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p)
        (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p) (s*p*(box p:ℝ)) (ENNReal.ofReal (p^2))) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
      (∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
        (rootedZeroCutMiss (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p)
          (expansionSliceQuota p) (s*p*(box p:ℝ)) a) = 0) ∧
      ∃ A : ℝ≥0∞, A < ∞ ∧
        ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank) (rate : I) (hpos : 0 < (rate : ℝ)),
          (∀ (a : PhysicalDart (n+3)) (i : Fin (n+3)),
            (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := box p)
              (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p) (expansionSliceQuota p)
              (s*p*(box p:ℝ)) rank a i 4 z) ∂rootedSignedLaw b (n+3) p rate) ≤ A ∧
            (∫⁻ z, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := box p)
              (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p) (expansionSliceQuota p)
              (s*p*(box p:ℝ)) rank a i 4 z) ∂rootedSignedLaw b (n+3) p rate) ≤ A) ∧
          ∃ J : State (n+3) → Fin (n+3) → Lp ℝ 2 (rootedSignedLaw b (n+3) p rate),
            (∀ a i, Tendsto (fun top => (rootedFiniteResolventAt_memLp (B := box p) (b := b)
              top (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
              (s*p*(box p:ℝ)) rank hr a i p rate).toLp _) atTop (𝓝 (J a i))) ∧
            ∀ᵐ z ∂rootedSignedLaw b (n+3) p rate,
              ∀ (P : RootedFluxPairing (B := box p) (lineMarkQuota p)
                  (sourceTrailMarkQuota (n+3) p) (expansionSliceQuota p) (s*p*(box p:ℝ)) rank z)
                  (x : Site (n+3)) (i : Fin (n+3)),
                P.network.currentDivergence (P.edgeCurrent (fun a => J a i z)) (.inl x) =
                  P.network.displacementIncidence (P.displacement i) (.inl x) := by
  have hb₀ : 1 < b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  filter_upwards [sourceFluxDepartureArrivalFourthMoment_eventually n b hb s hw,
    sourceRootedCurrents_with_jumpSquare_of_witness n b hb hb' s hs hw] with p hm hc
  intro hB hBase
  obtain ⟨_,hmiss,_,hcur⟩ := @hc hB hBase
  obtain ⟨A,hA,hm⟩ := @hm hB hBase
  refine ⟨hmiss,A,hA,fun rank hr rate hpos => ⟨hm rate hpos rank hr,?_⟩⟩
  choose J hJ using hcur rank hr rate hpos
  exact ⟨J,hJ,rootedFluxEdgeCurrent_divergence_ae (B := box p)
    (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
    (s*p*(box p:ℝ)) rank hr hb₀ p rate hpos J hJ⟩

end LorentzMirror.Homogenization
