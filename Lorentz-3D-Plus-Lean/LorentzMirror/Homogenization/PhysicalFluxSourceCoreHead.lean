import LorentzMirror.Homogenization.PhysicalFluxCoreHeadAssembly
import LorentzMirror.Homogenization.PhysicalFluxSourceProduct
import LorentzMirror.Homogenization.PhysicalFluxCommonWindows

open MeasureTheory Filter
open scoped Classical ENNReal NNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B n : ℕ} [NeZero b] [NeZero B]

/-- Vanishing of the actual compact core head expectation, using
the original current, source fourth moments, and same-law
stationary signed block averages. -/
theorem physicalFluxSourceCoreHead_tendsto
    (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hslope : 0 < h)
    (ρ : ℝ≥0∞) (hρ : ρ ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h ρ)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (hmiss : ∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (hblock : LatticeBlockMeanConclusions (zeroObservedLaw b (n+3) p rank) (shiftZeroObserved (B := B)))
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hrate : ∀ l, (rates l : ℝ) = (ε l)^2)
    (hlim : Tendsto ε atTop (𝓝 0)) (k : Space (n+3)) (ref : Port (n+3))
    (i j : Fin (n+3)) (S₀ : ℕ → Finset (State (n+3))) (hS₀ : ∀ q, ∀ᶠ l in atTop, q ∈ S₀ l)
    (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (hClip : ∀ l, 0 ≤ clip l)
    (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (J₀ : State (n+3) → Lp ℝ 2 (rootedZeroSignedLaw b (n+3) p))
    (J : (l : ℕ) → State (n+3) → Lp ℝ 2 (rootedSignedLaw b (n+3) p (rates l)))
    (h₀ : ∀ a, Tendsto (fun l => eLpNorm ((clipIncidenceCurrent (clip l) ∘
      rootedZeroPolynomialAt (B := B) L M K h rank a i (order l) (coeff l)) - (J₀ a : _ → ℝ))
        2 (rootedZeroSignedLaw b (n+3) p)) atTop (𝓝 0))
    (hJ : ∀ l m a, eLpNorm ((J l a : _ → ℝ) - clipIncidenceCurrent (clip m) ∘
      rootedInfinitePolynomialAt (B := B) L M K h rank a i (order m) (coeff m))
        2 (rootedSignedLaw b (n+3) p (rates l)) ≤ δ m)
    (H₀ : State (n+3) → Lp ℝ 2 (zeroObservedLaw b (n+3) p rank))
    (H : (l : ℕ) → State (n+3) → Lp ℝ 2 (positiveObservedLaw b (n+3) p (rates l) rank))
    (hPull₀ : ∀ a, H₀ a ∘ observeZeroSigns rank =ᵐ[rootedZeroSignedLaw b (n+3) p] J₀ a)
    (hPull : ∀ l a, H l a ∘ observePositiveSigns rank =ᵐ[rootedSignedLaw b (n+3) p (rates l)] J l a)
    (hcov : ∀ l q a, ∀ᵐ z ∂positiveObservedLaw b (n+3) p (rates l) rank,
      H l a (shiftPositiveObserved (B := B) q z) = H l (shiftState (cellOffset B q) a) z)
    (hcov₀ : ∀ q a, ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank,
      H₀ a (shiftZeroObserved (B := B) q z) = H₀ (shiftState (cellOffset B q) a) z)
    (hApprox₀ : ∀ a, Tendsto (fun l => eLpNorm ((clipIncidenceCurrent (clip l) ∘
      observedZeroPolynomial (B := B) (b := b) L M K h a i (order l) (coeff l)) -
      (H₀ a : _ → ℝ)) 2 (zeroObservedLaw b (n+3) p rank)) atTop (𝓝 0))
    (hD₀ : ∀ a, (∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := B)
      L M K h a j z|^2) ∂(gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p)) < ∞)
    (A U : ℝ≥0∞) (hA : A ≠ ∞) (hU : U ≠ ∞)
    (hFourth : ∀ l (a : PhysicalDart (n+3)) j,
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a j 4 z)
        ∂rootedSignedLaw b (n+3) p (rates l)) ≤ A)
    (hU₀ : ∀ a, eLpNorm (H₀ a : _ → ℝ) 2 (zeroObservedLaw b (n+3) p rank) ≤ U)
    (hU₁ : ∀ l a, eLpNorm (H l a : _ → ℝ) 2 (positiveObservedLaw b (n+3) p (rates l) rank) ≤ U)
    (W S : ℕ → Finset (Site (n+3))) (ψ : Space (n+3) → ℂ) (C : ℝ≥0) (hψ : LipschitzWith C ψ)
    (Q V : ℝ) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hψb : ∀ x, ‖ψ x‖ ≤ Q)
    (hS : ∀ l, (ε l)^(n+3) * (S l).card ≤ V)
    (hW : ∀ l a, a.1 ∉ W l → ψ (ε l • rootedDartPosition (.inl a)) = 0)
    (hS' : ∀ l a, walkCellIndex B a.1 ∉ S l → ψ (ε l • rootedDartPosition (.inl a)) = 0)
    (hSc : ∀ l q, q ∉ S l → ψ (ε l • realSite (cellOffset B q)) = 0)
    (Z : ℕ → RootedSignedSample b (n+3) → ℂ) (hZ : ∀ l, Measurable (Z l)) (hZb : ∀ l z, ‖Z l z‖ ≤ 1) :
    Tendsto (fun l => ((ε l)^(n+3) : ℝ) • ∫ z, Z l z *
      ∑ a ∈ W l ×ˢ (Finset.univ : Finset (Port (n+3))), ψ (ε l • rootedDartPosition (.inl a)) *
        rootedHeadProduct (B := B) L M K h rank (midpointFourierPayoff k (ε l)) (fun a z => H l a z)
          j (.inl a) z ∂rootedSignedLaw b (n+3) p (rates l)) atTop (𝓝 0) := by
  let μ l := rootedSignedLaw b (n+3) p (rates l)
  let ν l := positiveObservedLaw b (n+3) p (rates l) rank
  let J' (l : ℕ) (a : State (n+3)) := H l a ∘ observePositiveSigns rank
  have hb' : 1 < b := by omega
  have hp (l : ℕ) : 0 < (rates l : ℝ) := by rw [hrate]; exact pow_pos (hε l) _
  have hrate' : Tendsto (fun l => (rates l : ℝ)) atTop (𝓝 0) := by
    simpa only [hrate,zero_pow (by decide : (2:ℕ) ≠ 0)] using hlim.pow 2
  have hHm (l : ℕ) (a : State (n+3)) : Measurable (H l a : RootedSignedSample b (n+3) → ℝ) :=
    (Lp.stronglyMeasurable (H l a)).measurable
  have hJm (l : ℕ) (a : State (n+3)) : Measurable (J' l a) :=
    (hHm l a).comp (measurable_observePositiveSigns rank)
  let Dmax := (1+A)^(1/2 : ℝ)
  have hDmax : Dmax ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.mpr ⟨by simp,hA⟩)).ne
  have hD (a : State (n+3)) := observedDepartureDisplacement_eLpNorm_le (B := B) L M K h p rank hr hb'
    hmiss rates hp hrate' a j A (fun l => hFourth l (.inl a) j)
  have hRaw (l : ℕ) (a : State (n+3)) : eLpNorm (J' l a) 2 (μ l) ≤ U := by
    rw [eLpNorm_comp_measurePreserving (hHm l a).aestronglyMeasurable
      (observePositiveSigns_preserves p (rates l) rank)]
    exact hU₁ l a
  have hClip' (l m : ℕ) (a : State (n+3)) :
      eLpNorm (fun z => J' l a z - clipIncidenceCurrent (clip m) (J' l a z)) 2 (μ l) ≤ δ m := by
    let P := clipIncidenceCurrent (clip m) ∘ rootedInfinitePolynomialAt (B := B) (b := b)
      L M K h rank a i (order m) (coeff m)
    have hP : Measurable P := (lipschitz_clipIncidenceCurrent (clip m)).continuous.measurable.comp
      (measurable_rootedInfinitePolynomialAt (B := B) L M K h rank a i (order m) (coeff m))
    refine (eLpNorm_currentClipError_le (μ l) (J' l a) P (hJm l a) hP (clip m) (hClip m)
      (fun z => abs_clipIncidenceCurrent_le (hClip m) _)).trans ?_
    rw [eLpNorm_congr_ae ((hPull l a).sub EventuallyEq.rfl)]
    exact hJ l m a
  let K₁ := (Dmax*U).toReal
  refine physicalFlux_actualCoreHead_tendsto (B := B) L M K h p rank hr hb' rates ε hε hrate hlim k ref j
    (fun l a z => H l a z) hHm hcov W S ψ C hψ Q V hQ hV hψb hS hW hS' Z hZ hZb K₁
    ENNReal.toReal_nonneg ?_ ?_ ?_ ?_
  · intro l a
    have hsq : (∫⁻ z, ENNReal.ofReal ((H l a z)^2) ∂ν l) ≤ U^2 := by
      rw [lintegral_sq_ofReal_eq_eLpNorm_sq _ _ (hHm l a)]
      exact pow_le_pow_left' (hU₁ l a) _
    exact integrable_coreCurrentDisplacement (B := B) L M K h p rank (rates l) j a A (U^2)
      (lt_top_iff_ne_top.mpr hA) (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr hU)) (fun a z => H l a z) (hHm l)
      (hFourth l (.inl a) j) hsq
  · intro l a
    exact integral_abs_coreCurrentDisplacement_le (B := B) L M K h p rank (rates l) j a
      Dmax U hDmax hU _ (hHm l) ((hD a).2 l) (hU₁ l a)
  · intro t
    have hC' l : (ENNReal.ofReal (ε l))^(n+3) * ((S l).card : ℝ≥0∞) ≤ ENNReal.ofReal V := by
      rw [← ENNReal.ofReal_pow (hε l).le,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (pow_nonneg (hε l).le _)]
      exact ENNReal.ofReal_le_ofReal (hS l)
    have h' := physicalFlux_fullHead_replacement_tendsto (B := B) L K M h p rank hr hb hcap hsize hslope
      ρ hρ hw rates ε hε hrate hlim k ref (walkCellState 0 t) j S (ENNReal.ofReal V) ENNReal.ofReal_ne_top hC'
      J' hJm A U hA hU (fun l a j => hFourth l (.inl a) j) hRaw clip hClip δ hδ hClip'
    simpa only [J',Function.comp_apply,walkCellState_shift,add_zero] using h'
  · have hMean := integral_zeroDepartureProduct_cell_eq_zero (B := B) L M K h p rank hr hb'
      hmiss i j order coeff clip hClip H₀ hApprox₀ hcov₀ hD₀
    refine physicalFlux_actualCellProductAnchor_tendsto (B := B) hb L K M h p hcap hsize hslope ρ hρ hw
      rank hr hmiss hblock rates ε hε hrate hlim k ref Z hZ hZb j (fun l a z => H l a z) (fun a z => H₀ a z)
      hHm (fun a => (Lp.stronglyMeasurable (H₀ a)).measurable)
      S (fun l q => ψ (ε l • realSite (cellOffset B q))) Q V hQ hV hS hSc (fun l q => hψb _)
      (fun v => (C : ℝ) * ‖realSite (cellOffset B v)‖)
      (fun _ => mul_nonneg C.coe_nonneg (norm_nonneg _))
      (fun l v q => norm_physicalFluxCornerWeight_shift_le (B := B) (ε l) (hε l).le v q ψ hψ)
      Dmax U hDmax hU (fun t => (hD (walkCellState 0 t)).1) (fun t => hU₀ (walkCellState 0 t))
      (fun l t => (hD (walkCellState 0 t)).2 l) (fun l t => hU₁ l (walkCellState 0 t)) ?_ hMean
    intro η hη t
    let a := walkCellState (B := B) 0 t
    exact exists_observedProductSourceCylinders_near (B := B) L M K h p rank hr hb' hmiss
      a i j S₀ hS₀ rates hp hrate' order coeff clip hClip δ hδ (J₀ a) (fun l => J l a)
      (h₀ a) (fun l m => hJ l m a) (fun l => H l a) (H₀ a) (fun l => hHm l a)
      (Lp.stronglyMeasurable (H₀ a)).measurable (fun l => hPull l a) (hPull₀ a)
      A hA (fun l => hFourth l (.inl a) j) η hη

end LorentzMirror.Homogenization
