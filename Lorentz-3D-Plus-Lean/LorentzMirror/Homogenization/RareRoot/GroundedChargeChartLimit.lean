import LorentzMirror.Homogenization.RareRoot.ChartAbsorptionReachability
import LorentzMirror.Homogenization.RareRoot.HarmonicPhaseRebase
import LorentzMirror.Homogenization.RootedWalkAbsorption

open Filter MeasureTheory
open scoped Classical Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d B b : ℕ} [NeZero B] [NeZero b]

/-- At a fixed positive cut rate all finite retained chart means have
the prescribed infinite chart limit at each named starting dart whose
actual infinite walk is absorbed. The theorem covers both names of a
jump at once and all names can be read on the same full-law cut slice. -/
theorem rootedGroundedChartValue_tendsto_slice
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (f : State d → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (digits : Fin d × ℕ → Fin b) (η : Site d → Bool × Matching d)
    (bits : State d → Bool) (rate : I) (hpos : 0 < (rate : ℝ))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (fun j k => digits (j,k)) n) :
    ∀ᵐ cut ∂latticeCutLaw d rate,
      let z : RootedSignedSample b d := ((digits,η,cut),bits)
      let A := rootedInfiniteChart (B := B) L M K h rank z
      let Aₙ (n : ℕ) :=
        let V := CutVolume.mk (digitRootBox B (sampleDigits z.1) n) cut
        let core := finiteMarkedGridCore (B := B) L M K h (sampleMark z.1)
          (sampleMatching z.1) (sampleDigits z.1) cut n
        physicalPortWalkChart V (sampleMatching z.1) core
          (V.orientationFromSigns (sampleMatching z.1) core
            (sharedPhysicalPathSigns V (sampleMatching z.1) rank hr bits))
      ∀ a : PhysicalDart d,
        (∀ᵐ coins ∂walkCoinLaw d, ∃ (m : ℕ) (t : State d), A.headAt a coins m = .inr t) →
        Tendsto (fun n => groundedChartValue (Aₙ n) f a) atTop (𝓝 (groundedChartValue A f a)) := by
  let D := fun j k => digits (j,k)
  let boxes := digitRootBox B D
  let ω := fun x => (η x).2
  let mark := fun x => (η x).1
  let cores cut n := finiteMarkedGridCore (B := B) L M K h mark ω D cut n
  let core cut := infiniteMarkedGridCore (B := B) L M K h mark ω D cut
  have hCore := markedGridCore_eventually_ae (B := B) L M K h
    mark ω D (NeZero.pos b) rate hpos hex
  filter_upwards [physicalPortWalkChart_eventually_ae ω rate hpos rank hr bits
    boxes cores core hex hCore] with cut hchart
  dsimp only
  intro a ha
  let z : RootedSignedSample b d := ((digits,η,cut),bits)
  let A := rootedInfiniteChart (B := B) L M K h rank z
  let Aₙ (n : ℕ) :=
    let V : CutVolume d := ⟨boxes n,cut⟩
    physicalPortWalkChart V ω (cores cut n) (V.orientationFromSigns ω (cores cut n)
      (sharedPhysicalPathSigns V ω rank hr bits))
  change Tendsto (fun n => groundedChartValue (Aₙ n) f a) atTop (𝓝 (groundedChartValue A f a))
  have hA : A = infinitePhysicalPortWalkChart ω cut (core cut) (sharedInfiniteForward ω cut rank bits) :=
    rootedInfiniteChart_eq_shared (B := B) L M K h rank z hr hex
  cases a with
  | inr t => exact tendsto_const_nhds
  | inl q =>
    apply chartWalkMean_tendsto_of_stabilizes A Aₙ (.inl q) (fun _ => .inl q)
      (Eventually.of_forall fun _ => rfl) _ _ ha f (by norm_num) hf
    · intro x
      rw [hA]
      exact hchart.1 x
    · intro x v hv
      rw [hA] at hv ⊢
      exact hchart.2 x v hv

/-- Absorption of the actual positive-rate rooted walk extends to
every named head reachable from a genuine source, simultaneously on
the true signed sample. No independence of the route or start choices
from the graph is needed. -/
theorem ae_rootedWalk_absorbs_reachable_from_source
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      let A := rootedInfiniteChart (B := B) L M K h rank z
      ∀ a : State d, rootedOutgoingCutSource rank a z →
        ∀ (coins : ℕ → PortCoin d) (m : ℕ),
          chartAbsorbs A (A.headAt (rootedWalkSourceHead (B := B) L M K h a z) coins m) := by
  filter_upwards [ae_rootedWalk_conditionalAbsorption (B := B)
    L M K h rank hr hb p rate hpos] with z hz
  intro A a ha coins m
  exact chartAbsorbs_headAt A _ (hz a ha) coins m

end LorentzMirror.Homogenization
