import LorentzMirror.Homogenization.PhysicalFluxExpectationReadouts
import LorentzMirror.Homogenization.PhysicalFluxErrorConvergence

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- Exact equation (32) in the complex-dual convention of the
common weak extraction. All finite expectations refer to the
same physical signed law, multiplier and cut-rate subsequence. -/
theorem tendsto_rootedTestedTerminalMass_commonField (L M K h p : ℝ) (rank : State d → ℕ)
    (rates : ℕ → I) (ε : ℕ → ℝ) (k : Space d) (W : ℕ → Finset (Site d))
    (φ : Space d → ℝ) (ψ : Fin d → Space d → ℝ)
    (J : ℕ → Fin d → State d → RootedSignedSample b d → ℝ)
    (J₀ : Fin d → State d → RootedZeroSignedSample b d → ℝ)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZb : ∀ l z, ‖Z l z‖ ≤ 1)
    (τ : Measure (Space d)) :
    let ν := τ.prod (zeroObservedLaw b d p rank)
    let μ l := rootedSignedLaw b d p (rates l)
    let f l := midpointFourierPayoff k (ε l)
    let T l := rootedTestedTerminalMass (B := B) L M K h rank (W l) (ε l) (f l) φ
    let G l := rootedFluxLeadingSum (B := B) L M K h rank (W l) (ε l) (f l) ψ (J l)
    let H l := rootedHessianHeadSum (B := B) L M K h rank (W l) (ε l) (f l) ψ (J l)
    let S l := W l ×ˢ (Finset.univ : Finset (Port d))
    let c (i j : Fin d) (l : ℕ) (a : PhysicalDart d) :=
      (fderiv ℝ (ψ i) (ε l • rootedDartPosition a) (PiLp.single 2 j 1) : ℂ)
    let A (i j : Fin d) (l : ℕ) (a : PhysicalDart d) :=
      rootedHeadProduct (B := B) L M K h rank (f l) (J l i) j a
    ∀ w : PhysicalDart d → Lp ℂ 2 ν,
    let lim (i : Fin d) (t : WalkCellPort d B) :=
      ∫ z, star (w (.inl (walkCellState 0 t)) z) *
        ((ψ i z.1 : ℂ) * star
          (zeroObservedAffineCoreCoefficient (B := B) L M K h (walkCellState 0 t) i
            (J₀ i (walkCellState 0 t)) z.2 : ℂ)) ∂ν
    (∀ᶠ l in atTop, Integrable (fun z => Z l z * T l z) (μ l) ∧
      (∀ i a, Integrable (fun z => Z l z * (rootedLeadingAffineCoefficient (B := B) L M K h rank (J l i) i a z : ℂ) *
        (rootedGroundedWalkGradient (B := B) L M K h rank (f l) a z / (ε l : ℂ))) (μ l)) ∧
      (∀ i j a, Integrable (fun z => Z l z * A i j l a z) (μ l))) →
    Tendsto (fun l => ∫⁻ z, ENNReal.ofReal ‖2*T l z-G l z-H l z‖ ∂μ l) atTop (𝓝 0) →
    (∀ i, Tendsto (fun l => physicalFluxLeadingExpectation (B := B) L M K h p rank (rates l)
        (ε l) k i (W l) (J l i) (Z l) (fun x => (ψ i x : ℂ))) atTop
          (𝓝 ((((B : ℝ)^d)⁻¹ : ℝ) • ∑ t, lim i t))) →
    (∀ i j, Tendsto (fun l => ((ε l)^d : ℝ) • ∫ z, Z l z * ∑ a ∈ S l,
      c i j l (.inl a) * A i j l (.inl a) z ∂μ l) atTop (𝓝 0)) →
    (∀ i j, Tendsto (fun l => ((ε l)^d : ℝ) • ∫ z, Z l z * ∑ a ∈ S l,
      c i j l (.inr a) * A i j l (.inr a) z ∂μ l) atTop (𝓝 0)) →
    Tendsto (fun l => star (∫ z, Z l z * T l z ∂μ l)) atTop
      (𝓝 ((2:ℂ)⁻¹ * ((((B : ℝ)^d)⁻¹ : ℝ) • ∑ i, ∑ t, lim i t))) := by
  intro ν μ f T G H S c A w lim hI hE hG hCore hTerm
  apply tendsto_rootedTestedTerminalMass_of_physicalLimits (B := B) L M K h p rank rates ε k W φ ψ J Z hZb
  · filter_upwards [hI] with l hl
    refine ⟨hl.1,?_,?_⟩
    · unfold rootedFluxLeadingSum
      simp only [Complex.real_smul,← mul_assoc,Finset.mul_sum]
      apply integrable_finsetSum _
      intro i _
      apply integrable_finsetSum _
      intro a _
      have hi := (hl.2.1 i a).const_mul
        (((ε l)^d : ℝ) * ψ i (ε l • rootedDartPosition a) : ℂ)
      refine hi.congr (Eventually.of_forall fun z => ?_)
      push_cast
      ring
    · unfold rootedHessianHeadSum
      simp only [Complex.real_smul,← mul_assoc,Finset.mul_sum]
      apply integrable_finsetSum _
      intro i _
      apply integrable_finsetSum _
      intro j _
      apply integrable_finsetSum _
      intro a _
      have hi := (hl.2.2 i j a).const_mul ((ε l : ℂ)^d * c i j l a)
      refine hi.congr (Eventually.of_forall fun z => ?_)
      simp only [c,A,f,Complex.ofReal_pow]
      ring
  · exact hE
  · rw [Finset.smul_sum]
    refine (tendsto_finsetSum _ (fun i _ => hG i)).congr' ?_
    filter_upwards [hI] with l hl
    exact (rootedFluxLeading_expectation_eq (B := B) L M K h p rank (rates l) (ε l) k (W l) ψ
      (J l) (Z l) hl.2.1).symm
  · have hBoth := tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ (fun j _ =>
      (hCore i j).add (hTerm i j)))
    simp only [add_zero,Finset.sum_const_zero] at hBoth
    refine hBoth.congr' ?_
    filter_upwards [hI] with l hl
    exact (rootedHessianHead_expectation_eq (B := B) L M K h p rank (rates l) (ε l) k (W l) ψ
      (J l) (Z l) hl.2.2).symm

end LorentzMirror.Homogenization
