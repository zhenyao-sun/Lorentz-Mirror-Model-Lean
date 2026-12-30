import LorentzMirror.Homogenization.PhysicalFluxCylinderLevels
import LorentzMirror.Homogenization.PhysicalFluxSlotStability

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]
variable {P : ℕ → Type*} [∀ j, Fintype (P j)]

/-- A bounded quantized coefficient seen in the common observation
family passes to the full weak slot test on the same subsequence.
The positive and zero atom weights use the same value of the
coefficient on every chart fiber. -/
theorem flux_quantizedSlot_tested_tendsto
    (D : ∀ j, DeparturePartition b d (P j) (Fin j → Bool))
    (E : ℕ → Set (RootedZeroSignedSample b d)) (L M K h : ℝ)
    (hplus : ∀ j (z : RootedSignedSample b d) (l : Fin j),
      (D j).positive (B := B) L M K h z l =
        decide ((forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E l))
    (hzero : ∀ j (z : RootedZeroSignedSample b d) (l : Fin j),
      (D j).zero (B := B) L M K h z l =
        decide (zeroDepartureView (B := B) L M K h z ∈ E l))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (r m : ℕ → ℕ) (hm : StrictMono m)
    (hnull : Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K h rank p (rates (r n)))
      atTop (𝓝 0))
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (k : Space d) (a : PhysicalDart d)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1)
    (g : RootedZeroSignedSample b d → ℤ) (L₀ : Finset ℤ) (hg : ∀ x, g x ∈ L₀)
    (hE : ∀ v ∈ L₀, {x | g x = v} ∈ Set.range E) (η : ℝ) :
    let ν := zeroObservedLaw b d p rank
    let W n := normalizedDepartureSlotField (B := B) (D (m n)) L M K h rank p
      (rates (r n)) (ε (r n)) k a (Z (r n))
    let F (z : RootedSignedSample b d) := ((η *
      (g (forgetRootedCuts z,fun t => positiveObservedOutgoing (B := B) L M K h t z) : ℝ) : ℝ) : ℂ)
    let F₀ (z : RootedZeroSignedSample b d) :=
      ((η * (g (zeroDepartureView (B := B) L M K h z) : ℝ) : ℝ) : ℂ)
    ∀ (w : Lp ℂ 2 (τ.prod ν)),
      (∀ f : Lp ℂ 2 (τ.prod ν), Tendsto (fun n => ∫ z, star (W n z) * f z ∂τ.prod ν)
        atTop (𝓝 (inner ℂ w f))) →
      ∀ (ψ : Space d → ℂ) (hψ : Measurable ψ) (Mψ : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ),
      Tendsto (fun n => fluxObservedSpatialPairing (B := B) L M K h rank p
        (rates (r n)) (ε (r n)) k a (Z (r n)) F τ ψ) atTop
        (𝓝 (∫ z, star (w z) * (ψ z.1 * star (F₀ z.2)) ∂τ.prod ν)) := by
  intro ν W F F₀ w hw ψ hψ Mψ hψb
  obtain ⟨j,c,hc,hb'⟩ := exists_coarse_cylinder_coefficient g L₀ hg E hE η
  let forget (u : ℕ) (hu : j ≤ u) (f : Fin u → Bool) (t : Fin j) :=
    f ⟨t.val,t.isLt.trans_le hu⟩
  have hP (u : ℕ) (hu : j ≤ u) (z : RootedSignedSample b d) :
      forget u hu ((D u).positive (B := B) L M K h z) = (D j).positive (B := B) L M K h z := by
    funext t
    exact (hplus u z _).trans (hplus j z t).symm
  have hQ (u : ℕ) (hu : j ≤ u) (z : RootedZeroSignedSample b d) :
      forget u hu ((D u).zero (B := B) L M K h z) = (D j).zero (B := B) L M K h z := by
    funext t
    exact (hzero u z _).trans (hzero j z t).symm
  have hF (z : RootedSignedSample b d) : F z = c ((D j).positive (B := B) L M K h z) := by
    rw [show (D j).positive (B := B) L M K h z = (fun t : Fin j => decide
      ((forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E t))
      from funext (hplus j z)]
    exact (hc _).symm
  have hF₀ (z : RootedZeroSignedSample b d) : F₀ z = c ((D j).zero (B := B) L M K h z) := by
    rw [show (D j).zero (B := B) L M K h z = (fun t : Fin j => decide
      (zeroDepartureView (B := B) L M K h z ∈ E t)) from funext (hzero j z)]
    exact (hc _).symm
  exact fluxObservedSlotTest_tendsto (B := B) D j forget L M K h hP hQ rank hr hb p rates ε hε hrate r m
    hm hnull τ k a Z hZ hZb c _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hb' F F₀ hF hF₀ w hw ψ hψ Mψ hψb

end LorentzMirror.Homogenization
