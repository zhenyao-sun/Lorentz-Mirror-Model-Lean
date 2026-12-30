import LorentzMirror.Homogenization.PhysicalFluxErrorConvergence
import LorentzMirror.Homogenization.PhysicalFluxTestIntegrability

open MeasureTheory Filter
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- On the actual signed law the normalized physical remainder is
small in L¹. The assumptions are the proved endpoint moment and
current estimates on the same physical hierarchy. -/
theorem tendsto_physicalFluxRemainder_zero (L M K h p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (hd : 2 ≤ d)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l)
    (hrate : ∀ l, (rates l : ℝ) = (ε l)^2) (hlim : Tendsto ε atTop (𝓝 0))
    (k : Space d) (ref : Port d)
    (W : ℕ → Finset (Site d)) (φ : Space d → ℝ) (hφ : ContDiff ℝ 3 φ)
    (M₁ M₃ Q : ℝ) (hM₁ : ∀ x, ‖fderiv ℝ φ x‖ ≤ M₁) (hM₃ : ∀ x, ‖iteratedFDeriv ℝ 3 φ x‖ ≤ M₃)
    (ψ : Fin d → Space d → ℝ) (hψ : ∀ i x, ψ i x = fderiv ℝ φ x (PiLp.single 2 i 1))
    (hψdiff : ∀ i, ContDiff ℝ 2 (ψ i)) (hQ : ∀ i x, ‖iteratedFDeriv ℝ 2 (ψ i) x‖ ≤ Q)
    (hW : ∀ l v, v ∉ fluxVertexWindow (W l) → φ (ε l • RootedFluxPairing.vertexPosition v) = 0)
    (hW' : ∀ l v, v ∉ fluxVertexWindow (W l) → ∀ i, ψ i (ε l • RootedFluxPairing.vertexPosition v) = 0)
    (hW'' : ∀ l i v, v ∉ fluxVertexWindow (W l) → ∀ j,
      fderiv ℝ (ψ i) (ε l • RootedFluxPairing.vertexPosition v) (PiLp.single 2 j 1) = 0)
    (J : ℕ → Fin d → State d → RootedSignedSample b d → ℝ) (hJ : ∀ l i a, Measurable (J l i a))
    (hdiv : ∀ l, ∀ᵐ z ∂rootedSignedLaw b d p (rates l), ∀ (P : RootedFluxPairing (B := B) L M K h rank z) x i,
      P.network.currentDivergence (P.edgeCurrent (fun a => J l i a (observePositiveSigns rank z))) (.inl x) =
        P.network.displacementIncidence (P.displacement i) (.inl x))
    (hanti : ∀ l, ∀ᵐ z ∂rootedSignedLaw b d p (rates l), ∀ a a' i,
      rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedInfiniteArrowEnd (B := B) L M K h z (.inl a) = .inl a' →
        J l i a (observePositiveSigns rank z) + J l i a' (observePositiveSigns rank z) = 0)
    (A C V : ℝ≥0∞) (hA : A ≠ ∞) (hC : C ≠ ∞) (hV : V ≠ ∞)
    (hCard : ∀ l, ((fluxDartWindow (W l)).card : ℝ≥0∞) * (ENNReal.ofReal (ε l))^d ≤ V)
    (hFourth : ∀ l (a : PhysicalDart d) (i : Fin d),
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p (rates l)) ≤ A ∧
      (∫⁻ z, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p (rates l)) ≤ A)
    (hcore : ∀ l i t, (∫⁻ z, ENNReal.ofReal ((J l i t z)^2)
      ∂positiveObservedLaw b d p (rates l) rank) ≤ C)
    (hterm : ∀ l i t, (∫⁻ z, positiveObservedTerminalCurrentSq (B := B) L M K h (J l i) t z
      ∂positiveObservedLaw b d p (rates l) rank) ≤ C) :
    let μ l := rootedSignedLaw b d p (rates l)
    let f l := midpointFourierPayoff k (ε l)
    let T l := rootedTestedTerminalMass (B := B) L M K h rank (W l) (ε l) (f l) φ
    let G l := rootedFluxLeadingSum (B := B) L M K h rank (W l) (ε l) (f l) ψ (J l)
    let H l := rootedHessianHeadSum (B := B) L M K h rank (W l) (ε l) (f l) ψ (J l)
    Tendsto (fun l => ∫⁻ z, ENNReal.ofReal ‖2*T l z-G l z-H l z‖ ∂μ l) atTop (𝓝 0) := by
  intro μ f T G H
  have hp (l : ℕ) : 0 < (rates l : ℝ) := by rw [hrate]; exact pow_pos (hε l) _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rootedFluxTestError_zero (B := B) L M K h p rank hr hb hd rates ε hε hrate hlim
      W V A C hV hA hC hCard M₁ M₃ Q J hJ hFourth hcore hterm)
    (Eventually.of_forall fun _ => zero_le) ?_
  exact Eventually.of_forall fun l => lintegral_mono_ae
    (ae_rootedFlux_testedError (B := B) L M K h p rank hr hb (rates l) (hp l) (W l) (ε l) (hε l) hd
      (f l) ref (fun a => (norm_midpointFourierPayoff k (ε l) a).le) φ hφ M₁ M₃ Q hM₁ hM₃
      ψ hψ hψdiff hQ (hW l) (hW' l) (hW'' l) (J l) (hdiv l) (hanti l))

end LorentzMirror.Homogenization
