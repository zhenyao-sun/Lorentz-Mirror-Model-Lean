import LorentzMirror.Homogenization.SpatialPrefixHarmonic
import LorentzMirror.Homogenization.RootedWalkAbsorption

open MeasureTheory Filter
open scoped Classical Topology BigOperators unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (L M K slope : ℝ) (rank : State d → ℕ)

/-- The original finite physical chart that exhausts the fixed-rate
rooted signed sample. It uses the same path-sign tapes as the reported
infinite chart. -/
noncomputable def rootedSpatialFiniteChart (hr : Function.Injective rank)
    (n : ℕ) (z : RootedSignedSample b d) : PortWalkChart d :=
  let digits := sampleDigits z.1
  let cut := sampleCut z.1
  let V := CutVolume.mk (digitRootBox B digits n) cut
  let ω := sampleMatching z.1
  let core := finiteMarkedGridCore (B := B) L M K slope (sampleMark z.1) ω digits cut n
  physicalPortWalkChart V ω core (V.orientationFromSigns ω core
    (sharedPhysicalPathSigns V ω rank hr z.2))

/-- At fixed positive cut rate every named interior prefix has its
actual infinite-chart limit under the finite exhausting coupling. -/
theorem rootedSpatialPrefix_tendsto_exhaustion_slice (hr : Function.Injective rank)
    (digits : Fin d × ℕ → Fin b) (η : Site d → Bool × Matching d)
    (bits : State d → Bool) (rate : I) (hpos : 0 < (rate : ℝ))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (fun j k => digits (j,k)) n)
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    ∀ᵐ cut ∂latticeCutLaw d rate,
      let z : RootedSignedSample b d := ((digits,η,cut),bits)
      ∀ (a : PhysicalDart d) (aₙ : ℕ → PhysicalDart d),
        (∀ᶠ n in atTop, aₙ n = a) → ∀ k,
        Tendsto (fun n => chartPrefixMean
          (rootedSpatialFiniteChart (B := B) L M K slope rank hr n z) f k (aₙ n))
          atTop (𝓝 (chartPrefixMean (rootedInfiniteChart (B := B) L M K slope rank z) f k a)) := by
  let D := fun j k => digits (j,k)
  let boxes := digitRootBox B D
  let ω := fun x => (η x).2
  let mark := fun x => (η x).1
  let Kₙ cut n := finiteMarkedGridCore (B := B) L M K slope mark ω D cut n
  let Kinf cut := infiniteMarkedGridCore (B := B) L M K slope mark ω D cut
  have hCore := markedGridCore_eventually_ae (B := B) L M K slope
    mark ω D (NeZero.pos b) rate hpos hex
  filter_upwards [physicalPortWalkChart_eventually_ae ω rate hpos rank hr bits boxes Kₙ Kinf hex hCore]
    with cut hchart
  let z : RootedSignedSample b d := ((digits,η,cut),bits)
  have hA : rootedInfiniteChart (B := B) L M K slope rank z =
      infinitePhysicalPortWalkChart ω cut (Kinf cut) (sharedInfiniteForward ω cut rank bits) :=
    rootedInfiniteChart_eq_shared (B := B) L M K slope rank z hr hex
  dsimp only
  intro a aₙ ha k
  rw [hA]
  exact chartPrefixMean_tendsto_stabilizes _ _ _ _ ha hchart.1 hchart.2 f hR hf k

/-- The finite-height limit commutes with any fixed finite time average.
The subsequent time-average limit is the true infinite stopped walk. -/
theorem rootedSpatialCesaro_tendsto_exhaustion_slice (hr : Function.Injective rank)
    (digits : Fin d × ℕ → Fin b) (η : Site d → Bool × Matching d)
    (bits : State d → Bool) (rate : I) (hpos : 0 < (rate : ℝ))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (fun j k => digits (j,k)) n)
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    ∀ᵐ cut ∂latticeCutLaw d rate,
      let z : RootedSignedSample b d := ((digits,η,cut),bits)
      ∀ (a : PhysicalDart d) (aₙ : ℕ → PhysicalDart d),
        (∀ᶠ n in atTop, aₙ n = a) → ∀ N,
        Tendsto (fun n => chartCesaroMean
          (rootedSpatialFiniteChart (B := B) L M K slope rank hr n z) f N (aₙ n))
          atTop (𝓝 (chartCesaroMean (rootedInfiniteChart (B := B) L M K slope rank z) f N a)) := by
  filter_upwards [rootedSpatialPrefix_tendsto_exhaustion_slice (B := B) L M K slope rank hr
    digits η bits rate hpos hex f hR hf] with cut h
  dsimp only
  intro a aₙ ha N
  exact (tendsto_finsetSum (Finset.range N) fun k _ => h a aₙ ha k).div_const _

end LorentzMirror.Homogenization
