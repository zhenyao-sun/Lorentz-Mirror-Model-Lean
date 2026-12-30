import LorentzMirror.Homogenization.PhysicalFluxObservedAffine

open MeasureTheory Filter
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- Simultaneous current and displacement cylinders for a real
source slot, with independently selected coordinate components. -/
theorem exists_observedProductSourceCylinders_near
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ q : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h q) = 0)
    (a : State d) (i j : Fin d)
    (S : ℕ → Finset (State d)) (hS : ∀ q, ∀ᶠ n in atTop, q ∈ S n)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (N : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (M₀ : ℕ → ℝ) (hM : ∀ j, 0 ≤ M₀ j)
    (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (J₀ : Lp ℝ 2 (rootedZeroSignedLaw b d p))
    (J : (n : ℕ) → Lp ℝ 2 (rootedSignedLaw b d p (rates n)))
    (h₀ : Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (M₀ j) ∘ rootedZeroPolynomialAt (B := B)
      L M K h rank a i (N j) (c j)) - (J₀ : _ → ℝ)) 2 (rootedZeroSignedLaw b d p)) atTop (𝓝 0))
    (hR : ∀ n j, eLpNorm ((J n : _ → ℝ) - clipIncidenceCurrent (M₀ j) ∘ rootedInfinitePolynomialAt (B := B)
      L M K h rank a i (N j) (c j)) 2 (rootedSignedLaw b d p (rates n)) ≤ δ j)
    (H : ℕ → RootedSignedSample b d → ℝ) (H₀ : RootedZeroSignedSample b d → ℝ)
    (hH : ∀ n, Measurable (H n)) (hH₀ : Measurable H₀)
    (hJ : ∀ n, H n ∘ observePositiveSigns rank =ᵐ[rootedSignedLaw b d p (rates n)] J n)
    (hJ₀ : H₀ ∘ observeZeroSigns rank =ᵐ[rootedZeroSignedLaw b d p] J₀)
    (A : ℝ≥0∞) (hAfin : A ≠ ∞)
    (hA : ∀ n, (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B)
      L M K h rank (.inl a) j 4 z) ∂rootedSignedLaw b d p (rates n)) ≤ A)
    (ρ : ℝ) (hρ : 0 < ρ) :
    let D := positiveObservedCoreDepartureDisplacement (B := B) (b := b) L M K h a j
    let D₀ (z : RootedZeroSignedSample b d) :=
      zeroCoreDepartureDisplacement (B := B) L M K h a j z.1
        (zeroObservedOutgoing (B := B) L M K h a z)
    ∃ F G : RealDepartureCylinder b d,
      eLpNorm (D₀ - F.zeroObserved (B := B) L M K h) 2 (zeroObservedLaw b d p rank) ≤ ENNReal.ofReal (2*ρ) ∧
      eLpNorm (H₀ - G.zeroObserved (B := B) L M K h) 2 (zeroObservedLaw b d p rank) ≤ ENNReal.ofReal (2*ρ) ∧
      ∀ᶠ n in atTop,
        eLpNorm (D - F.positiveObserved (B := B) L M K h) 2
          (positiveObservedLaw b d p (rates n) rank) ≤ ENNReal.ofReal (2*ρ) ∧
        eLpNorm (H n - G.positiveObserved (B := B) L M K h) 2
          (positiveObservedLaw b d p (rates n) rank) ≤ ENNReal.ofReal (2*ρ) := by
  intro D D₀
  obtain ⟨F,hf₀,hf⟩ := exists_displacementDepartureCylinder (B := B) L M K h p rank hr hb hmiss
    rates hpos hlim a j A hAfin hA ρ hρ
  obtain ⟨G,hg₀,hg⟩ := exists_currentDepartureCylinder (B := B) L M K h p rank hr hb hmiss
    a i S hS rates hpos hlim N c M₀ hM δ hδ J₀ J h₀ hR ρ hρ
  have hmD : Measurable D := measurable_positiveObservedCoreDepartureDisplacement (B := B) L M K h a j
  have hmD₀ : Measurable D₀ := (measurable_zeroCoreDepartureDisplacement (B := B) L M K h a j).comp
    (measurable_fst.prodMk (measurable_zeroObservedOutgoing (B := B) (b := b) L M K h a))
  have hp₀ (z : RootedZeroSignedSample b d) :
      zeroObservedOutgoing (B := B) L M K h a (observeZeroSigns rank z) =
        rootedZeroOutgoing (B := B) L M K h rank a z := by
    apply Bool.eq_iff_iff.mpr
    simp only [zeroObservedOutgoing,zeroOutgoing,observeZeroSigns,rootedZeroOutgoing,
      decide_eq_true_eq,Bool.and_eq_true]
    exact ⟨@of_decide_eq_true _ (Classical.propDecidable _), @decide_eq_true _ (Classical.propDecidable _)⟩
  refine ⟨F,G,?_,?_,?_⟩
  · rw [(rootedAffineCylinder_observedL2_eq (B := B) L M K h p rank hr (rates 0) F D D₀ hmD hmD₀).2]
    change eLpNorm (fun z => zeroCoreDepartureDisplacement (B := B) L M K h a j z.1
      (zeroObservedOutgoing (B := B) L M K h a (observeZeroSigns rank z)) -
        F.zero (B := B) L M K h rank z) 2 (rootedZeroSignedLaw b d p) ≤ _
    simp_rw [hp₀]
    exact hf₀.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · rw [(rootedAffineCylinder_observedL2_eq (B := B) L M K h p rank hr (rates 0)
      G (H 0) H₀ (hH 0) hH₀).2]
    exact (eLpNorm_congr_ae (hJ₀.sub EventuallyEq.rfl)).trans_le hg₀
  · filter_upwards [hf,hg] with n hnD hnJ
    constructor
    · rw [(rootedAffineCylinder_observedL2_eq (B := B) L M K h p rank hr (rates n) F D D₀ hmD hmD₀).1]
      change eLpNorm (fun z => positiveObservedCoreDepartureDisplacement (B := B) L M K h a j
        (observePositiveSigns rank z) - F.positive (B := B) L M K h rank z)
        2 (rootedSignedLaw b d p (rates n)) ≤ _
      simp_rw [positiveObservedCoreDepartureDisplacement_pullback]
      exact hnD
    · rw [(rootedAffineCylinder_observedL2_eq (B := B) L M K h p rank hr (rates n)
        G (H n) H₀ (hH n) hH₀).1]
      exact (eLpNorm_congr_ae ((hJ n).sub EventuallyEq.rfl)).trans_le hnJ

end LorentzMirror.Homogenization
