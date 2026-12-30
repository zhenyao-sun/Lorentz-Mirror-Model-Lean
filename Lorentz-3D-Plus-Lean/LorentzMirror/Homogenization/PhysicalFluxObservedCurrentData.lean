import LorentzMirror.Homogenization.PhysicalFluxSourceInputs
import LorentzMirror.Homogenization.PhysicalFluxProductMean

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- The one stationary realization of the positive-rate source
current supplies the reindexing, divergence, reciprocal edge
relations, and normalized terminal transport on the same laws. -/
theorem exists_physicalFluxObservedCurrentData (L K M : ℕ) (h p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (ref : Port d)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (hclip : ∀ j, 0 ≤ clip j)
    (J : (n : ℕ) → State d → Fin d → Lp ℝ 2 (rootedSignedLaw b d p (rates n)))
    (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (hJ : ∀ n j a i, eLpNorm ((J n a i : _ → ℝ) - clipIncidenceCurrent (clip j) ∘
      rootedInfinitePolynomialAt (B := B) L M K h rank a i (order j) (coeff j))
      2 (rootedSignedLaw b d p (rates n)) ≤ δ j)
    (hResolve : ∀ n a i, Tendsto (fun top => (rootedFiniteResolventAt_memLp (B := B)
      (b := b) top L K M h rank hr a i p (rates n)).toLp _) atTop (𝓝 (J n a i))) :
    ∃ H : (n : ℕ) → State d → Fin d → Lp ℝ 2 (positiveObservedLaw b d p (rates n) rank),
      (∀ n a i, H n a i ∘ observePositiveSigns rank =ᵐ[rootedSignedLaw b d p (rates n)] J n a i) ∧
      (∀ n q a i, ∀ᵐ z ∂positiveObservedLaw b d p (rates n) rank,
        H n a i (shiftPositiveObserved (B := B) q z) = H n (shiftState (cellOffset B q) a) i z) ∧
      (∀ n, ∀ᵐ z ∂rootedSignedLaw b d p (rates n),
        ∀ (P : RootedFluxPairing (B := B) L M K h rank z) x i,
          P.network.currentDivergence (P.edgeCurrent (fun a => H n a i (observePositiveSigns rank z))) (.inl x) =
            P.network.displacementIncidence (P.displacement i) (.inl x)) ∧
      (∀ n, ∀ᵐ z ∂rootedSignedLaw b d p (rates n),
        ∀ a a' i, rootedFluxDart (B := B) L M K h z (.inl a) →
          rootedInfiniteArrowEnd (B := B) L M K h z (.inl a) = .inl a' →
          H n a i (observePositiveSigns rank z) + H n a' i (observePositiveSigns rank z) = 0) ∧
      (∀ i, Tendsto (fun n => ∫⁻ z, ∑' r : Site d, positiveObservedSourceTransport (B := B) L M K h
        (fun a z => ENNReal.ofReal ((H n a i z)^2)) 0 r z ∂positiveObservedLaw b d p (rates n) rank)
          atTop (𝓝 0)) ∧
      ∃ U : ℝ≥0∞, U ≠ ∞ ∧
        ∀ n a i, eLpNorm (J n a i : _ → ℝ) 2 (rootedSignedLaw b d p (rates n)) ≤ U ∧
          eLpNorm (H n a i : _ → ℝ) 2 (positiveObservedLaw b d p (rates n) rank) ≤ U := by
  obtain ⟨H,hH,hCov,hTerm⟩ := exists_stationaryPositiveObserved_currentTerminalSq_tendsto_zero (B := B)
    L M K h p rates hpos hlim rank hr hb ref order coeff clip hclip J δ hδ hJ
  have hp n a i := Lp.coeFn_compMeasurePreserving (H n a i) (observePositiveSigns_preserves p (rates n) rank)
  have hPull n a i : H n a i ∘ observePositiveSigns rank =ᵐ[rootedSignedLaw b d p (rates n)] J n a i := by
    have hq := hp n a i
    rw [hH n a i] at hq
    exact hq.symm
  have hPull' n : ∀ᵐ z ∂rootedSignedLaw b d p (rates n), ∀ a i,
      H n a i (observePositiveSigns rank z) = J n a i z :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun i => hPull n a i
  refine ⟨H,hPull,?_,?_,?_,hTerm,?_⟩
  · intro n q a i
    have hq := Lp.coeFn_compMeasurePreserving (H n a i)
      (shiftPositiveObserved_preserves (B := B) p (rates n) (hpos n) hb q rank hr)
    rw [hCov n q a i] at hq
    exact hq.symm
  · intro n
    filter_upwards [hPull' n,rootedFluxEdgeCurrent_divergence_ae (B := B) L K M h rank hr hb
      p (rates n) (hpos n) (J n) (hResolve n)] with z hz hd
    intro P x i
    have he : (fun a => H n a i (observePositiveSigns rank z)) = fun a => J n a i z :=
      funext fun a => hz a i
    rw [he]
    exact hd P x i
  · intro n
    filter_upwards [hPull' n,rootedFluxCurrent_incidence_relations_ae (B := B) L K M h rank hr hb
      p (rates n) (hpos n) (J n) (hResolve n)] with z hz ha
    intro a a' i h₁ h₂
    rw [hz a i,hz a' i]
    exact ha.2 a a' i h₁ h₂
  · obtain ⟨j,hj⟩ := (hδ.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ∞ by simp))).exists
    refine ⟨δ j + ENNReal.ofReal (clip j), ENNReal.add_ne_top.mpr ⟨hj.ne,ENNReal.ofReal_ne_top⟩,?_⟩
    intro n a i
    have hU := rootedFlux_current_eLpNorm_le_of_window (B := B) L M K h p rank (rates n)
      a i (order j) (coeff j) (clip j) (hclip j) (δ j) (J n a i) (hJ n j a i)
    refine ⟨hU,?_⟩
    rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (H n a i))
      (observePositiveSigns_preserves p (rates n) rank),eLpNorm_congr_ae (hPull n a i)]
    exact hU

end LorentzMirror.Homogenization
