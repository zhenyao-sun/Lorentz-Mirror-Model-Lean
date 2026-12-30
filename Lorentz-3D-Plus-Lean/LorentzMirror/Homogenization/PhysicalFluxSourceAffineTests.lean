import LorentzMirror.Homogenization.PhysicalFluxJointCoefficient
import LorentzMirror.Homogenization.PhysicalFluxObservedDisplacementNorm

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- Joint observed affine tests for all coordinates and genuine
base ports. This is the countable set to include in the common
slope extraction before taking any limit. -/
theorem exists_physicalFluxSourceAffineTests
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (S : ℕ → Finset (State d)) (hS : ∀ q, ∀ᶠ n in atTop, q ∈ S n)
    (N : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (hClip : ∀ j, 0 ≤ clip j)
    (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (J₀ : State d → Fin d → Lp ℝ 2 (rootedZeroSignedLaw b d p))
    (J : (n : ℕ) → State d → Fin d → Lp ℝ 2 (rootedSignedLaw b d p (rates n)))
    (h₀ : ∀ a i, Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (clip j) ∘
      rootedZeroPolynomialAt (B := B) L M K h rank a i (N j) (c j)) - (J₀ a i : _ → ℝ))
        2 (rootedZeroSignedLaw b d p)) atTop (𝓝 0))
    (hR : ∀ n j a i, eLpNorm ((J n a i : _ → ℝ) - clipIncidenceCurrent (clip j) ∘
      rootedInfinitePolynomialAt (B := B) L M K h rank a i (N j) (c j))
        2 (rootedSignedLaw b d p (rates n)) ≤ δ j)
    (H₀ : State d → Fin d → Lp ℝ 2 (zeroObservedLaw b d p rank))
    (H : (n : ℕ) → State d → Fin d → Lp ℝ 2 (positiveObservedLaw b d p (rates n) rank))
    (hH₀ : ∀ a i, H₀ a i ∘ observeZeroSigns rank =ᵐ[rootedZeroSignedLaw b d p] J₀ a i)
    (hH : ∀ n a i, H n a i ∘ observePositiveSigns rank =ᵐ[rootedSignedLaw b d p (rates n)] J n a i)
    (A : ℝ≥0∞) (hA : A ≠ ∞) (hFourth : ∀ n a i,
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inl a) i 4 z)
        ∂rootedSignedLaw b d p (rates n)) ≤ A) :
    let Q := Fin d × WalkCellPort d B
    let F (q : Q) n := observedAffineCoreCoefficient (B := B) L M K h
      (walkCellState 0 q.2) q.1 (H n (walkCellState 0 q.2) q.1)
    let F₀ (q : Q) := zeroObservedAffineCoreCoefficient (B := B) L M K h
      (walkCellState 0 q.2) q.1 (H₀ (walkCellState 0 q.2) q.1)
    ∃ (g : Q → ℕ → RootedZeroSignedSample b d → ℤ) (V : Q → ℕ → Finset ℤ)
      (T : Set (Set (RootedZeroSignedSample b d))),
      T.Countable ∧ T ⊆ observedSignCylinders ∧
      (∀ q j z, g q j z ∈ V q j) ∧ (∀ q j v, {z | g q j z = v} ∈ T) ∧
      (∀ q (j : ℕ), ∀ᶠ n in atTop, eLpNorm (fun z => F q n z - (1/((j:ℝ)+1)) *
        (g q j (forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) : ℝ))
        2 (positiveObservedLaw b d p (rates n) rank) ≤ ENNReal.ofReal (2 * (1/((j:ℝ)+1)))) ∧
      (∀ q (j : ℕ), eLpNorm (fun z => F₀ q z - (1/((j:ℝ)+1)) *
        (g q j (zeroDepartureView (B := B) L M K h z) : ℝ)) 2 (zeroObservedLaw b d p rank) ≤
        ENNReal.ofReal (2 * (1/((j:ℝ)+1)))) := by
  intro Q F F₀
  apply exists_commonRoundedDepartureFamily (B := B) L M K h p rank rates F F₀
  intro q ρ hρ
  let a := walkCellState (B := B) 0 q.2
  let i := q.1
  obtain ⟨C,hC₀,hC⟩ := exists_observedAffineSourceCylinder_near (B := B)
    L M K h p rank hr hb hmiss a i S hS rates hpos hlim N c clip hClip δ hδ
    (J₀ a i) (fun n => J n a i) (h₀ a i) (fun n j => hR n j a i)
    (fun n => H n a i) (H₀ a i) (fun n => (Lp.stronglyMeasurable (H n a i)).measurable)
    (Lp.stronglyMeasurable (H₀ a i)).measurable (fun n => hH n a i) (hH₀ a i)
    A hA (fun n => hFourth n a i) (ρ/4) (by positivity)
  rw [show 4*(ρ/4) = ρ by ring] at hC₀ hC
  exact ⟨C,hC₀,hC⟩

end LorentzMirror.Homogenization
