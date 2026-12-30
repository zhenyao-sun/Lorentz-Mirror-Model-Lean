import LorentzMirror.Homogenization.RefinedDeparturePairing
import LorentzMirror.Homogenization.ObservedSpatialWindows
import LorentzMirror.Homogenization.ObservedSpatialPairing

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- One bounded physical observation of the finite departure chart,
with the original multiplier and physical mesh chosen by the weak
extraction. -/
noncomputable def fluxObservedSlotTest (L M K h : ℝ) (rank : State d → ℕ)
    (ε : ℝ) (k : Space d) (a : PhysicalDart d) (Z : RootedSignedSample b d → ℂ)
    (F : RootedSignedSample b d → ℂ) (x : Space d) (z : RootedSignedSample b d) : ℂ :=
  let q : Site d := fun i => ⌊x i / (ε * B)⌋
  Z z * F (shiftPositiveObserved (B := B) q (observePositiveSigns rank z)) *
    (rootedGroundedWalkGradient (B := B) L M K h rank (midpointFourierPayoff k ε)
      (shiftDart (cellOffset B q) a) z / (ε : ℂ))

/-- A uniform mixed L² bound for any original observed coefficient,
including the difference between the full current and a bounded
cylinder. The multiplier stays on its original sample. -/
theorem norm_integral_fluxObservedSlotTest_le (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I) (ε : ℝ)
    (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space d) (a : PhysicalDart d)
    (Z : RootedSignedSample b d → ℂ) (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (F : RootedSignedSample b d → ℂ) (hF : Measurable F)
    (hFi : MemLp F 2 (positiveObservedLaw b d p rate rank)) (x : Space d) :
    ‖∫ z, fluxObservedSlotTest (B := B) L M K h rank ε k a Z F x z
      ∂rootedSignedLaw b d p rate‖ ≤
    Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1) *
      Real.sqrt (∫ z, ‖F z‖^2 ∂positiveObservedLaw b d p rate rank) := by
  let q : Site d := fun i => ⌊x i / (ε * B)⌋
  have hp : 0 < (rate : ℝ) := by rw [hrate]; positivity
  let obs := shiftPositiveObserved (B := B) q ∘ observePositiveSigns (b := b) rank
  have ho : MeasurePreserving obs (rootedSignedLaw b d p rate) (positiveObservedLaw b d p rate rank) :=
    (shiftPositiveObserved_preserves (B := B) p rate hp hb q rank hr).comp
      (observePositiveSigns_preserves (b := b) p rate rank)
  have he : (∫ z, ‖F (obs z)‖^2 ∂rootedSignedLaw b d p rate) =
      ∫ z, ‖F z‖^2 ∂positiveObservedLaw b d p rate rank := by
    rw [← ho.map_eq]
    exact (integral_map ho.measurable.aemeasurable (hF.norm.pow_const 2).aestronglyMeasurable).symm
  have hh := rootedGroundedFourierScaledSlot_pairing_le (B := B) L M K h rank hr hb p rate ε hε hrate
    k (shiftDart (cellOffset B q) a) Z (F ∘ obs) hZ hZb (hFi.comp_measurePreserving ho)
  change ‖∫ z, fluxObservedSlotTest (B := B) L M K h rank ε k a Z F x z ∂rootedSignedLaw b d p rate‖ ≤
    Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1) *
      Real.sqrt (∫ z, ‖F (obs z)‖^2 ∂rootedSignedLaw b d p rate) at hh
  rwa [he] at hh

variable {P A : ℕ → Type*} [∀ j, Fintype (P j)] [∀ j, Fintype (A j)]
variable [∀ j, MeasurableSpace (A j)] [∀ j, MeasurableSingletonClass (A j)]

set_option maxHeartbeats 600000 in
/-- Bounded coefficients read by a coarse departure partition pass
to the common weak slot, with the same original signed law, refined
partitions, spatial tests, and original multipliers. -/
theorem fluxObservedSlotTest_tendsto
    (D : ∀ j, DeparturePartition b d (P j) (A j)) (j : ℕ)
    (forget : ∀ m, j ≤ m → A m → A j) (L M K h : ℝ)
    (hplus : ∀ m (hm : j ≤ m) z, forget m hm ((D m).positive (B := B) L M K h z) =
      (D j).positive (B := B) L M K h z)
    (hzero : ∀ m (hm : j ≤ m) z, forget m hm ((D m).zero (B := B) L M K h z) =
      (D j).zero (B := B) L M K h z)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (r m : ℕ → ℕ) (hm : StrictMono m)
    (hnull : Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K h rank p (rates (r n)))
      atTop (𝓝 0))
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (k : Space d) (a : PhysicalDart d)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1)
    (c : A j → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ u, ‖c u‖ ≤ C)
    (F : RootedSignedSample b d → ℂ) (F₀ : RootedZeroSignedSample b d → ℂ)
    (hF : ∀ z, F z = c ((D j).positive (B := B) L M K h z))
    (hF₀ : ∀ z, F₀ z = c ((D j).zero (B := B) L M K h z)) :
    let μ₀ := zeroObservedLaw b d p rank
    let W n := normalizedDepartureSlotField (B := B) (D (m n)) L M K h rank p
      (rates (r n)) (ε (r n)) k a (Z (r n))
    ∀ (w : Lp ℂ 2 (τ.prod μ₀)),
      (∀ g : Lp ℂ 2 (τ.prod μ₀), Tendsto (fun n => ∫ v, star (W n v) * g v ∂τ.prod μ₀)
        atTop (𝓝 (inner ℂ w g))) →
      ∀ (ψ : Space d → ℂ) (hψ : Measurable ψ) (Mψ : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ),
      Tendsto (fun n => ∫ x, ψ x * star (∫ z, fluxObservedSlotTest (B := B) L M K h rank
        (ε (r n)) k a (Z (r n)) F x z ∂rootedSignedLaw b d p (rates (r n))) ∂τ) atTop
        (𝓝 (∫ v, star (w v) * (ψ v.1 * star (F₀ v.2)) ∂τ.prod μ₀)) := by
  intro μ₀ W w hw ψ hψ Mψ hψb
  have ht := refinedDeparture_tested_limit (B := B) D j forget L M K h hplus hzero rank hr hb p rates ε
    hε hrate r m hm hnull τ k a Z hZ hZb w hw ψ hψ Mψ hψb (fun u => star (c u)) C hC
    (fun u => by simpa only [norm_star] using hc u)
  simp only [star_star,← hF₀] at ht
  refine ht.congr fun n => ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    have hp := spatialDepartureAtomExpectation_pairing (B := B) (D j) L M K h rank p
      (rates (r n)) (ε (r n)) (hε (r n)) k a (Z (r n)) (hZ (r n)) (hZb (r n)) x c
    dsimp only at hp ⊢
    rw [hp]
    simp [fluxObservedSlotTest,hF]

end LorentzMirror.Homogenization
