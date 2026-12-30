import LorentzMirror.Homogenization.TerminalMassPalmLimit
import LorentzMirror.Homogenization.TerminalMassPairingLimit

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal NNReal Topology unitInterval InnerProductSpace

namespace LorentzMirror.Homogenization
open Moments Retention
noncomputable section
set_option maxHeartbeats 1000000
variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- Equation (33) on the original physical signed law along the common
weak-anchor subsequence. Its deterministic and random pairings use the
same multiplier and the actual plane wave on physical midpoints. -/
theorem rootedPhysicalTerminalBoxMass_tendsto {n : ℕ}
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
    (l u : Space (n+3)) (hlu : ∀ i, l i < u i)
    (φ : Space (n+3) → ℝ) {Cφ : ℝ≥0} (hφ : LipschitzWith Cφ φ)
    (hφ₁ : ∀ x, |φ x| ≤ 1) (hφBox : ∀ x ∉ terminalMassBox l u, φ x = 0)
    (R : ℝ) (hsupp : ∀ x, R < ‖x‖ → φ x = 0)
    (hφI : Integrable (fun x => (φ x : ℂ)))
    (Z : ℕ → RootedSignedSample b (n+3) → ℂ) (hZ : ∀ j, Measurable (Z j))
    (hZ₁ : ∀ j z, ‖Z j z‖ ≤ 1) (z₀ : ℂ) (anchorLimit : Space (n+3) → ℂ) :
    let μ j := rootedSignedLaw b (n+3) p (quadraticTerminalCutRate (ε j) (hε j) (hle j))
    let F := terminalMassPlaneWave k
    let f j := midpointFourierPayoff k (ε j)
    let U j (a : State (n+3)) (z : RootedSignedSample b (n+3)) :=
      reportedWalkMean a (f j) (rootedGraphReport (B := B) L M K h rank z)
    let E j := spatialAnchorExpectation (B := B) L M K h rank (μ j) (f j) ref (ε j*(B:ℝ)) (Z j)
    let T j := rootedPhysicalTerminalBoxMass (ε j) l u rank
      (fun r => φ (ε j • terminalMassBondMidpoint r)) (fun r => F (ε j • terminalMassBondMidpoint r)) (U j)
    Tendsto (fun j => ∫ z, Z j z ∂μ j) atTop (𝓝 z₀) →
    Tendsto (fun j => ∫ x in terminalMassBox l u, star (E j x)*(φ x:ℂ)) atTop
      (𝓝 (∫ x in terminalMassBox l u, star (anchorLimit x)*(φ x:ℂ))) →
    Tendsto (fun j => ∫ z, Z j z*T j z ∂μ j) atTop
      (𝓝 ((((n+3 : ℕ):ℝ)*terminalEscapeDensity p v) •
        (z₀ * (∫ x in terminalMassBox l u, (φ x:ℂ)*F x) -
          ∫ x in terminalMassBox l u, (φ x:ℂ)*anchorLimit x))) := by
  intro μ F f U E T hZ₀ hE
  have hθ (r : PositiveRootSlot (n+3)) (_ : r.1 ∈ CutVolume.cellSites 0 B) :
      environmentLaw (n+3) p {ω | Nonreturning ω r.state} ≠ 0 := by
    change environmentLaw (n+3) p {ω | Nonreturning ω (r.1,(r.2,true))} ≠ 0
    rw [nonreturning_mass_start_independent,LatticeSymmetry.nonreturning_mass_direction_independent p _ v]
    intro hz
    simp [terminalEscapeDensity,Measure.real,hz] at hθv
  have hP := terminalBoxPalmError_fourier_ordered_zero (B := B) p hp hB hb transverse hne
    L K M N hbudget h c κ hc hκ hcap hsize hpos hsmallκ hcost w hθ rank hr boxes hex k ref l u
    (fun i => (hlu i).le) ε hε hle hlim
  have hb₁ : 1 < b := by
    have hb₂ := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  have hT := rootedPhysicalTerminalBoxMass_pairing_convergence (B := B) (by omega : 2 < n+3)
    hb₁ p v L M K h rank hr boxes hex ε hε hle hlim l u hlu k ref φ hφ hφ₁ hφBox
    R hsupp hφI Z hZ hZ₁ hP
  let C := (((n+3:ℕ):ℝ)*terminalEscapeDensity p v : ℝ)
  have hE' := terminalMass_realTest_tendsto_of_weak_pairing atTop
    (volume.restrict (terminalMassBox l u)) E anchorLimit φ hE
  have hL := ((hZ₀.mul_const (∫ x in terminalMassBox l u, (φ x:ℂ)*F x)).sub hE').const_smul C
  have H := hT.add hL
  rw [zero_add] at H
  refine H.congr fun j => ?_
  change _ - _ + _ = _
  abel

end
end LorentzMirror.Homogenization
