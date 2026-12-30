import LorentzMirror.Homogenization.PhysicalFluxHeadReadout
import LorentzMirror.Homogenization.PhysicalFluxHessianEnvelope

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The exact physical head term in fixed dart labels, after the
Hessian replacement. -/
noncomputable def rootedHessianHeadSum (L M K h : ℝ) (rank : State d → ℕ)
    (W : Finset (Site d)) (ε : ℝ) (f : State d → ℂ)
    (ψ : Fin d → Space d → ℝ) (J : Fin d → State d → RootedSignedSample b d → ℝ)
    (z : RootedSignedSample b d) : ℂ :=
  (ε^d : ℝ) • ∑ i, ∑ l, ∑ a ∈ fluxDartWindow W,
    (fderiv ℝ (ψ i) (ε • rootedDartPosition a) (PiLp.single 2 l 1) : ℂ) *
      rootedHeadProduct (B := B) L M K h rank f (J i) l a z

theorem measurable_rootedHessianHeadSum (L M K h : ℝ) (rank : State d → ℕ)
    (W : Finset (Site d)) (ε : ℝ) (f : State d → ℂ) (ref : Port d)
    (ψ : Fin d → Space d → ℝ) (J : Fin d → State d → RootedSignedSample b d → ℝ)
    (hJ : ∀ i a, Measurable (J i a)) :
    Measurable (rootedHessianHeadSum (B := B) L M K h rank W ε f ψ J) := by
  unfold rootedHessianHeadSum
  simp only [Complex.real_smul]
  apply measurable_const.mul
  apply Finset.measurable_sum _
  intro i _
  apply Finset.measurable_sum _
  intro l _
  apply Finset.measurable_sum _
  intro a _
  exact measurable_const.mul (measurable_rootedHeadProduct (B := B) L M K h rank f ref (J i) (hJ i) l a)

theorem RootedFluxPairing.hessianHeadSum_eq
    {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
    (P : RootedFluxPairing (B := B) L M K h rank z)
    (W : Finset (Site d)) (ε : ℝ) (f : State d → ℂ) (ref : Port d)
    (hf : ∀ a, ‖f a‖ ≤ 1)
    (hpair : ∀ a : State d, let b := (a.1,sampleMatching z.1 a.1 a.2)
      rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedFluxDart (B := B) L M K h z (.inl b) ∧
        (rootedInfiniteArrowName (B := B) L M K h rank z (.inl b) ↔
        ¬ rootedInfiniteArrowName (B := B) L M K h rank z (.inl a)))
    (ψ : Fin d → Space d → ℝ) (J : Fin d → State d → RootedSignedSample b d → ℝ)
    (hW : ∀ i v, v ∉ fluxVertexWindow W → ∀ l,
      fderiv ℝ (ψ i) (ε • vertexPosition v) (PiLp.single 2 l 1) = 0) :
    rootedHessianHeadSum (B := B) L M K h rank W ε f ψ J z =
      (ε^d : ℝ) • ∑ i, ∑ e ∈ P.network.testedArrows (fluxVertexWindow W),
        (P.edgeCurrent (fun a => J i a (observePositiveSigns rank z)) e : ℂ) *
        P.groundedValue f ref (P.network.head e) *
        ((∑ l, P.displacement l e * fderiv ℝ (ψ i)
          (ε • vertexPosition (P.network.tail e)) (PiLp.single 2 l 1) : ℝ) : ℂ) := by
  unfold rootedHessianHeadSum
  apply congrArg (fun x : ℂ => (ε^d : ℝ) • x)
  apply Finset.sum_congr rfl
  intro i _
  have he (l : Fin d) :
      (∑ a ∈ fluxDartWindow W, (fderiv ℝ (ψ i) (ε • rootedDartPosition a) (PiLp.single 2 l 1) : ℂ) *
        rootedHeadProduct (B := B) L M K h rank f (J i) l a z) =
      ∑ e ∈ P.network.testedArrows (fluxVertexWindow W),
        (fderiv ℝ (ψ i) (ε • vertexPosition (P.network.tail e)) (PiLp.single 2 l 1) : ℂ) *
        (((P.edgeCurrent (fun a => J i a (observePositiveSigns rank z)) e * P.displacement l e : ℝ) : ℂ) *
          P.groundedValue f ref (P.network.head e)) := by
    let F a := (fderiv ℝ (ψ i) (ε • rootedDartPosition a) (PiLp.single 2 l 1) : ℂ) *
      rootedHeadProduct (B := B) L M K h rank f (J i) l a z
    have hF a (ha : namedCurrentVertex a ∉ fluxVertexWindow W) : F a = 0 := by
      unfold F
      rw [← vertexPosition_namedCurrentVertex a,hW i _ ha l,Complex.ofReal_zero,zero_mul]
    have h0 a (ha : ¬ rootedInfiniteArrowName (B := B) L M K h rank z a) : F a = 0 := by
      simp only [F,rootedHeadProduct,if_neg ha,mul_zero]
    rw [← P.testedArrows_tailReadout_sum_eq W F hF h0]
    apply Finset.sum_congr rfl
    intro e _
    unfold F
    rw [P.rootedHeadProduct_at_tail f ref hf hpair (J i) l e]
    change _ = (fderiv ℝ (ψ i) (ε • vertexPosition (namedCurrentVertex e.val.val))
      (PiLp.single 2 l 1) : ℂ) * _
    rw [vertexPosition_namedCurrentVertex]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

end LorentzMirror.Homogenization
