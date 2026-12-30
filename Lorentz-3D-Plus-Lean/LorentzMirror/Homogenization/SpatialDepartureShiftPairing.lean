import LorentzMirror.Homogenization.SpatialShiftCylinders
import LorentzMirror.Homogenization.SpatialDepartureShift

open Filter MeasureTheory Set
open scoped Classical ENNReal unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]
variable {P A : Type*} [Fintype P] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- A translated physical departure test at the shifted mesh point is
exactly the pulled-back cylinder test at the current mesh point.
The original multiplier is evaluated once at the same sample. -/
theorem spatialDepartureCylinder_pairing_shift
    (D : DeparturePartition b d P A) (L M K h p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (ε : ℝ) (hε : 0 < ε) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (k : Space d) (a : PhysicalDart d) (r : Site d) (x : Space d)
    (Z : RootedSignedSample b d → ℂ) (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (E : Set (RootedZeroSignedSample b d)) (c c' : A → ℂ)
    (hc : ∀ z, c (D.positive (B := B) L M K h z) =
      if (forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E then 1 else 0)
    (hc' : ∀ z, c' (D.positive (B := B) L M K h z) =
      if shiftZeroObserved (B := B) r
        (forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E then 1 else 0) :
    (∑ s, c s * spatialDepartureAtomExpectation (B := B) D L M K h rank p rate ε k a Z
      (x + (ε * B) • realSite r,s)) =
      ∑ s, c' s * spatialDepartureAtomExpectation (B := B) D L M K h rank p rate ε k
        (shiftDart (cellOffset B r) a) Z (x,s) := by
  let q : Site d := fun j => ⌊x j / (ε * B)⌋
  rw [spatialDeparturePairing_reindex (B := B) D L M K h rank p rate ε hε k a Z hZ hZb x r c,
    spatialDepartureAtomExpectation_pairing (B := B) D L M K h rank p rate ε hε k
      (shiftDart (cellOffset B r) a) Z hZ hZb x c']
  let obs (z : RootedSignedSample b d) := shiftPositiveObserved (B := B) q (observePositiveSigns rank z)
  have hpres : MeasurePreserving obs (rootedSignedLaw b d p rate) (positiveObservedLaw b d p rate rank) :=
    (shiftPositiveObserved_preserves (B := B) p rate hpos hb q rank hr).comp
      (observePositiveSigns_preserves (b := b) (d := d) p rate rank)
  apply integral_congr_ae
  filter_upwards [hpres.quasiMeasurePreserving.ae (ae_positiveDepartureView_shift (B := B) L M K h
    p rate hpos rank hr hb)] with z hz
  change Z z * c (D.positive (B := B) L M K h (shiftPositiveObserved (B := B) r (obs z))) * _ =
    Z z * c' (D.positive (B := B) L M K h (obs z)) * _
  rw [hc,hc',hz r]

end LorentzMirror.Homogenization
