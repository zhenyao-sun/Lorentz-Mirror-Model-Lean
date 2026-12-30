import LorentzMirror.Homogenization.PhysicalFluxHessianReadout
import LorentzMirror.Homogenization.PhysicalFluxTerminalMass

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Fixed-label leading readout before taking the signed expectation. -/
noncomputable def rootedFluxLeadingSum (L M K h : ℝ) (rank : State d → ℕ)
    (W : Finset (Site d)) (ε : ℝ) (f : State d → ℂ)
    (ψ : Fin d → Space d → ℝ) (J : Fin d → State d → RootedSignedSample b d → ℝ)
    (z : RootedSignedSample b d) : ℂ :=
  (ε^d : ℝ) • ∑ i, ∑ a ∈ fluxDartWindow W, (ψ i (ε • rootedDartPosition a) : ℂ) *
    ((rootedLeadingAffineCoefficient (B := B) L M K h rank (J i) i a z : ℂ) *
      (rootedGroundedWalkGradient (B := B) L M K h rank f a z / (ε : ℂ)))

/-- The tested physical identity has a measurable terminal mass,
leading sum, and Hessian sum. Its remainder is bounded by the two
original-law moment envelopes already estimated at the kinetic scale. -/
theorem ae_rootedFlux_testedError (L M K h p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (rate : I) (hp : 0 < (rate : ℝ))
    (W : Finset (Site d)) (ε : ℝ) (hε : 0 < ε) (hd : 2 ≤ d)
    (f : State d → ℂ) (ref : Port d) (hf : ∀ a, ‖f a‖ ≤ 1)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ 3 φ) (M₁ M₃ Q : ℝ)
    (hM₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ M₁) (hM₃ : ∀ v, ‖iteratedFDeriv ℝ 3 φ v‖ ≤ M₃)
    (ψ : Fin d → Space d → ℝ) (hψ : ∀ i x, ψ i x = fderiv ℝ φ x (PiLp.single 2 i 1))
    (hψdiff : ∀ i, ContDiff ℝ 2 (ψ i)) (hQ : ∀ i x, ‖iteratedFDeriv ℝ 2 (ψ i) x‖ ≤ Q)
    (hW : ∀ v ∉ fluxVertexWindow W, φ (ε • RootedFluxPairing.vertexPosition v) = 0)
    (hW' : ∀ v ∉ fluxVertexWindow W, ∀ i, ψ i (ε • RootedFluxPairing.vertexPosition v) = 0)
    (hW'' : ∀ i v, v ∉ fluxVertexWindow W → ∀ l,
      fderiv ℝ (ψ i) (ε • RootedFluxPairing.vertexPosition v) (PiLp.single 2 l 1) = 0)
    (J : Fin d → State d → RootedSignedSample b d → ℝ)
    (hdiv : ∀ᵐ z ∂rootedSignedLaw b d p rate, ∀ (P : RootedFluxPairing (B := B) L M K h rank z) x i,
      P.network.currentDivergence (P.edgeCurrent (fun a => J i a (observePositiveSigns rank z))) (.inl x) =
        P.network.displacementIncidence (P.displacement i) (.inl x))
    (hanti : ∀ᵐ z ∂rootedSignedLaw b d p rate, ∀ a a' i,
      rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedInfiniteArrowEnd (B := B) L M K h z (.inl a) = .inl a' →
        J i a (observePositiveSigns rank z) + J i a' (observePositiveSigns rank z) = 0) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      ENNReal.ofReal ‖2 * rootedTestedTerminalMass (B := B) L M K h rank W ε f φ z -
        rootedFluxLeadingSum (B := B) L M K h rank W ε f ψ J z -
        rootedHessianHeadSum (B := B) L M K h rank W ε f ψ J z‖ ≤
          testedFluxRemainderEnvelope (B := B) L M K h rank W M₁ M₃ ε z +
          ∑ i, ((ENNReal.ofReal ε)^d * ENNReal.ofReal (Q*ε) *
            physicalFluxHessianEnvelope (B := B) L M K h rank (J i) W z) := by
  have hWder v hv i := (hψ i _).symm.trans (hW' v hv i)
  filter_upwards [ae_rootedFluxPairing (B := B) L M K h rank hr hb p rate hp,
    ae_rootedFlux_corePartner (B := B) L M K h rank hr hb p rate hp, hanti,
    ae_rootedFlux_normalizedExpansion (B := B) L M K h p rank hr hb rate hp W ε hε hd
      f ref hf φ hφ M₁ M₃ hM₁ hM₃ hW hWder J hdiv] with z ⟨P⟩ hpair ha hz
  let A := P.network.testedArrows (fluxVertexWindow W)
  let q (v : NamedCurrentVertex d) := ε • RootedFluxPairing.vertexPosition v
  let u := P.groundedValue f ref
  let j (i : Fin d) := P.edgeCurrent (fun a => J i a (observePositiveSigns rank z))
  let T := rootedTestedTerminalMass (B := B) L M K h rank W ε f φ z
  let G := rootedFluxLeadingSum (B := B) L M K h rank W ε f ψ J z
  let G₂ := rootedHessianHeadSum (B := B) L M K h rank W ε f ψ J z
  let H := (ε^d : ℝ) • ∑ i, ∑ e ∈ A, (j i e : ℂ) * u (P.network.head e) *
    ((((ψ i (q (P.network.head e)) - ψ i (q (P.network.tail e)))/ε) : ℝ) : ℂ)
  let budget i := (ENNReal.ofReal ε)^d * ENNReal.ofReal (Q*ε) *
    physicalFluxHessianEnvelope (B := B) L M K h rank (J i) W z
  have hT : ENNReal.ofReal ‖2*T-G-H‖ ≤ testedFluxRemainderEnvelope (B := B) L M K h rank W M₁ M₃ ε z := by
    have hh := hz P
    dsimp only at hh
    unfold T
    rw [rootedTestedTerminalMass_eq L M K h rank W ε f φ ref z P]
    simpa only [T,G,rootedFluxLeadingSum,H,j,A,q,u,hψ,RootedFluxPairing.vertexPosition_namedCurrentVertex]
      using hh
  let R (i : Fin d) (e : RootedFluxArrow (B := B) L M K h rank z) :=
    (j i e : ℂ) * u (P.network.head e) *
      ((((ψ i (q (P.network.head e)) - ψ i (q (P.network.tail e)))/ε -
        ∑ l, P.displacement l e * fderiv ℝ (ψ i) (q (P.network.tail e)) (PiLp.single 2 l 1)) : ℝ) : ℂ)
  have hU v : ‖u v‖ ≤ 1 := by
    cases v with
    | inl a => exact P.norm_harmonicValue_le f ref hf _
    | inr a => simp [u,RootedFluxPairing.groundedValue]
  have hR (i : Fin d) : ENNReal.ofReal ‖(ε^d : ℝ) • ∑ e ∈ A, R i e‖ ≤ budget i := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hε.le _),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hε.le]
    exact P.scaledHeadHessianError_le (ψ i) (hψdiff i) Q ε hε (hQ i) W (J i) u hU
      (fun a => rfl) (fun a a' h₁ h₂ => ha a a' i h₁ h₂)
  have hE : H-G₂ = ∑ i, (ε^d : ℝ) • ∑ e ∈ A, R i e := by
    unfold H G₂
    rw [P.hessianHeadSum_eq W ε f ref hf hpair ψ J hW'',← smul_sub,
      ← Finset.sum_sub_distrib,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun x : ℂ => (ε^d : ℝ) • x)
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    unfold R q
    rw [Complex.ofReal_sub]
    ring
  have hK : ENNReal.ofReal ‖H-G₂‖ ≤ ∑ i, budget i := by
    rw [hE]
    exact (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans
      ((ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)).le.trans
        (Finset.sum_le_sum fun i _ => hR i))
  change ENNReal.ofReal ‖2*T-G-G₂‖ ≤ _ + ∑ i, budget i
  rw [show 2*T-G-G₂ = (2*T-G-H)+(H-G₂) by ring]
  exact (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans
    ((ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)).le.trans (add_le_add hT hK))

end LorentzMirror.Homogenization
