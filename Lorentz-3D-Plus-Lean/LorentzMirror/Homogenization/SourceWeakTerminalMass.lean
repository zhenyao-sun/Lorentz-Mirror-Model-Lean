import LorentzMirror.Homogenization.SourceTerminalMassMatching
import LorentzMirror.Homogenization.TerminalMassFinal

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical NNReal ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

variable {n B b : ℕ} [NeZero B] [NeZero b]

/-- The tested terminal term in the complex-dual weak flux equation has
exactly the conjugate of the physical terminal mass limit. -/
theorem sourceWeakTerminalMass_tendsto
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16*(3^(n+3)+2) ≤ b)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*(n+3)*N + (2*(M+1))*K ≤ B/3+1)
    (h c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hcap : 2*(K:ℝ) < B) (hsize : (K:ℝ)+1 < B) (hpos : 0 < h)
    (hsmallκ : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c+Real.log ((((3*b)^(n+3)+1)^(3^(n+3)) : ℕ) : ℝ) ≤
      (flagLowerMass (n+3) p).toReal*N)
    (w : ∀ (q : Site (n+3)) top, FullBoxWitnessBound q B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))))
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (boxes : ℕ → Finset (Site (n+3))) (hex : ∀ x, ∀ᶠ j in atTop, x ∈ boxes j)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hle : ∀ j, ε j ≤ 1) (hlim : Tendsto ε atTop (𝓝 0))
    (v ref : Port (n+3)) (hθv : 0 < terminalEscapeDensity p v) (k : Space (n+3))
    (φ : Space (n+3) → ℝ) {Cφ : ℝ≥0} (hφ : LipschitzWith Cφ φ)
    (hφ₁ : ∀ x, |φ x| ≤ 1) (R : ℝ) (hR : 0 ≤ R) (hsupp : ∀ x, R < ‖x‖ → φ x = 0)
    (hφI : Integrable (fun x => (φ x : ℂ)))
    (W : ℕ → Finset (Site (n+3)))
    (hW : ∀ j (v : NamedCurrentVertex (n+3)), ‖ε j • RootedFluxPairing.vertexPosition v‖ ≤ R →
      v ∈ fluxVertexWindow (W j))
    (Z : ℕ → RootedSignedSample b (n+3) → ℂ) (hZ : ∀ j, Measurable (Z j))
    (hZ₁ : ∀ j z, ‖Z j z‖ ≤ 1) (z₀ : ℂ) (anchorLimit : Space (n+3) → ℂ) :
    let l : Space (n+3) := WithLp.toLp 2 (fun _ => -(R+2))
    let u : Space (n+3) := WithLp.toLp 2 (fun _ => R+2)
    let μ j := rootedSignedLaw b (n+3) p (quadraticTerminalCutRate (ε j) (hε j) (hle j))
    let f j := midpointFourierPayoff k (ε j)
    let E j := spatialAnchorExpectation (B := B) L M K h rank (μ j) (f j) ref (ε j*(B:ℝ)) (Z j)
    Tendsto (fun j => ∫ z, Z j z ∂μ j) atTop (𝓝 z₀) →
    Tendsto (fun j => ∫ x in terminalMassBox l u, star (E j x)*(φ x:ℂ)) atTop
      (𝓝 (∫ x in terminalMassBox l u, star (anchorLimit x)*(φ x:ℂ))) →
    Tendsto (fun j => star (∫ z, Z j z * rootedTestedTerminalMass (B := B) L M K h rank
      (W j) (ε j) (f j) φ z ∂μ j)) atTop
      (𝓝 (star ((((n+3 : ℕ):ℝ)*terminalEscapeDensity p v) •
        (z₀ * (∫ x in terminalMassBox l u, (φ x:ℂ)*terminalMassPlaneWave k x) -
          ∫ x in terminalMassBox l u, (φ x:ℂ)*anchorLimit x)))) := by
  intro l u μ f E hZ₀ hE
  have hφBox : ∀ x ∉ terminalMassBox l u, φ x = 0 := by
    intro x hx
    apply hsupp
    by_contra! hx'
    apply hx
    intro i
    have hi : |x i| ≤ R := (PiLp.norm_apply_le x i).trans hx'
    change -(R+2) ≤ x i ∧ x i < R+2
    exact ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2]⟩
  have hlu : ∀ i, l i < u i := by
    intro i
    change -(R+2) < R+2
    linarith
  have hMass := rootedPhysicalTerminalBoxMass_tendsto (B := B) p hp hB hb transverse hne
    L K M N hbudget h c κ hc hκ hcap hsize hpos hsmallκ hcost w rank hr boxes hex ε hε hle hlim
    v ref hθv k l u hlu φ hφ hφ₁ hφBox R hsupp hφI Z hZ hZ₁ z₀ anchorLimit hZ₀ hE
  apply (continuous_star.tendsto _ |>.comp hMass).congr
  intro j
  apply congrArg (star : ℂ → ℂ)
  apply integral_congr_ae
  exact ae_of_all _ fun z => congrArg (fun y => Z j z * y)
    (rootedTestedTerminalMass_eq_paddedBox (B := B) L M K h rank (ε j) (hε j) (hle j)
      k φ (W j) R hsupp (hW j) z).symm

end LorentzMirror.Homogenization
