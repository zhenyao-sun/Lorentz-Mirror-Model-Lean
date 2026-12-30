import LorentzMirror.Homogenization.PhysicalFluxLeadingReadout
import LorentzMirror.Homogenization.PhysicalFluxRemainderAssembly

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Exact normalized physical expansion underlying (32). The
leading term uses the measurable original dart readouts. The
current times head-value term still retains the actual head. -/
theorem ae_rootedFlux_normalizedExpansion (L M K h p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (rate : I) (hp : 0 < (rate : ℝ))
    (W : Finset (Site d)) (ε : ℝ) (hε : 0 < ε) (hd : 2 ≤ d)
    (f : State d → ℂ) (ref : Port d) (hf : ∀ a, ‖f a‖ ≤ 1)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ 3 φ) (M₁ M₃ : ℝ)
    (hM₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ M₁) (hM₃ : ∀ v, ‖iteratedFDeriv ℝ 3 φ v‖ ≤ M₃)
    (hW : ∀ v ∉ fluxVertexWindow W, φ (ε • RootedFluxPairing.vertexPosition v) = 0)
    (hW' : ∀ v ∉ fluxVertexWindow W, ∀ i,
      fderiv ℝ φ (ε • RootedFluxPairing.vertexPosition v) (PiLp.single 2 i 1) = 0)
    (J : Fin d → State d → RootedSignedSample b d → ℝ)
    (hdiv : ∀ᵐ z ∂rootedSignedLaw b d p rate, ∀ (P : RootedFluxPairing (B := B) L M K h rank z) x i,
      P.network.currentDivergence (P.edgeCurrent (fun a => J i a (observePositiveSigns rank z))) (.inl x) =
        P.network.displacementIncidence (P.displacement i) (.inl x)) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      ∀ P : RootedFluxPairing (B := B) L M K h rank z,
        let A := P.network.testedArrows (fluxVertexWindow W)
        let q (v : NamedCurrentVertex d) := ε • RootedFluxPairing.vertexPosition v
        let ψ (i : Fin d) (v : NamedCurrentVertex d) := fderiv ℝ φ (q v) (PiLp.single 2 i 1)
        let u := P.groundedValue f ref
        let T := (ε^(d-2) : ℝ) • ∑ v ∈ fluxVertexWindow W,
          v.elim (fun _ => 0) (P.terminalImbalance (fun x => (φ (q x) : ℂ)) f ref)
        let G := (ε^d : ℝ) • ∑ i, ∑ a ∈ fluxDartWindow W,
          (ψ i (namedCurrentVertex a) : ℂ) *
            ((rootedLeadingAffineCoefficient (B := B) L M K h rank (J i) i a z : ℂ) *
              (rootedGroundedWalkGradient (B := B) L M K h rank f a z / (ε : ℂ)))
        let H := (ε^d : ℝ) • ∑ i, ∑ e ∈ A,
          (P.edgeCurrent (fun a => J i a (observePositiveSigns rank z)) e : ℂ) *
            u (P.network.head e) * ((((ψ i (P.network.head e) - ψ i (P.network.tail e)) / ε) : ℝ) : ℂ)
        ENNReal.ofReal ‖2*T - G - H‖ ≤ testedFluxRemainderEnvelope (B := B) L M K h rank W M₁ M₃ ε z := by
  filter_upwards [hdiv,ae_rootedFlux_corePartner (B := B) L M K h rank hr hb p rate hp,
    ae_rootedFlux_terminalHead_departure (B := B) L M K h p rate hp rank hb ref,
    ae_all_iff.mpr (fun i : Fin d =>
      ae_testedArrows_rootedLeadingAffine_eq (B := B) L M K h p rank hr hb rate hp (J i) i f ref hf W
        (fun v => (fderiv ℝ φ (ε • RootedFluxPairing.vertexPosition v) (PiLp.single 2 i 1) : ℂ))
        (fun v hv => by simp [hW' v hv i]))] with z hdv hpair hcharge hG
  intro P A q ψ u T G H
  let j (i : Fin d) := P.edgeCurrent (fun a => J i a (observePositiveSigns rank z))
  let E (e : RootedFluxArrow (B := B) L M K h rank z) :=
    let x := P.network.tail e
    let y := P.network.head e
    2 * ((φ (q y) : ℂ) - (φ (q x) : ℂ)) * P.harmonicValue f ref y -
      ∑ i, (P.displacement i e : ℂ) *
        ((ε : ℂ) * (ψ i x : ℂ) + (ε : ℂ) * (ψ i y : ℂ)) * u y
  let s : ℂ := (ε^(d-2) : ℝ)
  let c : ℂ := (ε^d : ℝ)
  have he : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hc : s * (ε : ℂ) * (ε : ℂ) = c := by
    unfold s c
    rw [Complex.ofReal_pow,Complex.ofReal_pow,← pow_succ,← pow_succ]
    congr 1
    omega
  have ht := P.tested_terminalMass_current_expansion f ref hf (fluxVertexWindow W)
    (fun v => (φ (q v) : ℂ)) (fun i v => (ψ i v : ℂ)) ε j
    (fun v hv => by simp [q,hW v hv]) (fun i v hv => by simp [ψ,q,hW' v hv i]) hpair
    (fun i x => hdv P x i)
  have h1 (i : Fin d) :
      s * (∑ e ∈ A, ((P.displacement i e : ℂ) + (j i e : ℂ)) *
        ((ε : ℂ) * (ψ i (P.network.tail e) : ℂ)) *
          (u (P.network.head e) - u (P.network.tail e))) =
        c * ∑ a ∈ fluxDartWindow W, (ψ i (namedCurrentVertex a) : ℂ) *
          ((rootedLeadingAffineCoefficient (B := B) L M K h rank (J i) i a z : ℂ) *
            (rootedGroundedWalkGradient (B := B) L M K h rank f a z / (ε : ℂ))) := by
    have hi := hG i P
    change (∑ e ∈ A, ((ψ i (P.network.tail e) : ℂ) * ((P.displacement i e + j i e : ℝ) : ℂ)) *
        (u (P.network.head e) - u (P.network.tail e))) =
      ∑ a ∈ fluxDartWindow W, (ψ i (namedCurrentVertex a) : ℂ) *
        ((rootedLeadingAffineCoefficient (B := B) L M K h rank (J i) i a z : ℂ) *
          rootedGroundedWalkGradient (B := B) L M K h rank f a z) at hi
    calc
      _ = s * (ε : ℂ) * (∑ e ∈ A, ((ψ i (P.network.tail e) : ℂ) * ((P.displacement i e + j i e : ℝ) : ℂ)) *
          (u (P.network.head e) - u (P.network.tail e))) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        rw [Complex.ofReal_add]
        ring
      _ = _ := by
        rw [hi,← hc]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        field_simp
  have h2 (i : Fin d) :
      s * (∑ e ∈ A, (j i e : ℂ) * u (P.network.head e) *
        ((ε : ℂ) * (ψ i (P.network.head e) : ℂ) - (ε : ℂ) * (ψ i (P.network.tail e) : ℂ))) =
        c * ∑ e ∈ A, (j i e : ℂ) * u (P.network.head e) *
          ((((ψ i (P.network.head e) - ψ i (P.network.tail e)) / ε) : ℝ) : ℂ) := by
    rw [← hc]
    simp only [Finset.mul_sum,Complex.ofReal_div,Complex.ofReal_sub]
    apply Finset.sum_congr rfl
    intro e _
    field_simp
    <;> ring
  have hs : 2*T = G + H + s * ∑ e ∈ A, E e := by
    have hsht := congrArg (fun x : ℂ => s*x) ht
    change _ = s * (_ + _ + ∑ e ∈ A, E e) at hsht
    rw [mul_add,mul_add] at hsht
    unfold T G H
    simp only [Complex.real_smul]
    calc
      _ = s * (2 * (∑ v ∈ fluxVertexWindow W, v.elim (fun _ => 0)
          (P.terminalImbalance (fun x => (φ (q x) : ℂ)) f ref))) := by unfold s; ring
      _ = _ := by
        rw [hsht]
        change _ + _ + s * (∑ e ∈ A, E e) = _
        congr 1
        congr 1
        · rw [Finset.sum_comm]
          rw [Finset.mul_sum _ _ s,Finset.mul_sum _ _ c]
          exact Finset.sum_congr rfl (fun i _ => h1 i)
        · rw [Finset.sum_comm,Finset.mul_sum _ _ s,Finset.mul_sum _ _ c]
          exact Finset.sum_congr rfl (fun i _ => h2 i)
  rw [hs,show G + H + s * (∑ e ∈ A, E e) - G - H = s * (∑ e ∈ A, E e) by ring,norm_mul]
  rw [show ‖s‖ = ε^(d-2) by unfold s; rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ε^(d-2))]
  exact P.scaledSmoothFluxRemainder_le f ref hf φ hφ M₁ M₃ ε hε.le hM₁ hM₃ W (hcharge P)

end LorentzMirror.Homogenization
