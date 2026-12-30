import LorentzMirror.Homogenization.NormalizedDepartureAtom

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- Whole-cell re-rooting of the actual positive observed sample is
a group action, with cuts indexed by unoriented physical bonds. -/
theorem shiftPositiveObserved_add (q r : Site d) (z : RootedSignedSample b d) :
    shiftPositiveObserved (B := B) q (shiftPositiveObserved (B := B) r z) =
      shiftPositiveObserved (B := B) (r+q) z := by
  have hstate : shiftState (cellOffset B r) ∘ shiftState (cellOffset B q) =
      shiftState (cellOffset B (r+q)) := by
    funext a
    simp [shiftState,cellOffset_add,add_assoc]
  have hbond (e : PhysicalBond d) : shiftBond (cellOffset B r) (shiftBond (cellOffset B q) e) =
      shiftBond (cellOffset B (r+q)) e := by
    cases e using Sym2.ind
    simp [shiftBond,Sym2.map_mk,cellOffset_add,add_assoc]
  simp only [shiftPositiveObserved,translateMarkedCutSample,translateGridDigits_add,Function.comp_assoc,hstate]
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext x
        simp [cellOffset_add,add_assoc]
      · funext e
        simp only [Function.comp_apply,hbond]
  · rfl

/-- Moving the spatial point by an integer number of cells changes
the floor cell index by exactly that offset. -/
theorem spatialFloorCell_add_offset (x : Space d) (q : Site d) (scale : ℝ) (hscale : 0 < scale) :
    (fun i => ⌊(x + scale • realSite q) i / scale⌋) =
      (fun i => ⌊x i / scale⌋) + q := by
  funext i
  change ⌊(x i + scale * (q i : ℝ)) / scale⌋ = ⌊x i / scale⌋ + q i
  rw [add_div,mul_comm scale, mul_div_cancel_right₀ _ hscale.ne', Int.floor_add_intCast]

variable {P A : Type*} [Fintype P] [Fintype A]
variable [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Exact reindexing of a translated physical slot and its original
departure test. The whole-sample multiplier is evaluated at the same
sample on the two sides. -/
theorem spatialDeparturePairing_reindex
    (D : DeparturePartition b d P A) (L M K slope : ℝ)
    (rank : State d → ℕ) (p : ℝ) (rate : I) (ε : ℝ) (hε : 0 < ε)
    (k : Space d) (a : PhysicalDart d) (Z : RootedSignedSample b d → ℂ)
    (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (x : Space d) (r : Site d) (c : A → ℂ) :
    let q : Site d := fun j => ⌊x j / (ε * B)⌋
    (∑ i, c i * spatialDepartureAtomExpectation (B := B) D L M K slope rank p rate ε k a Z
      (x + (ε * B) • realSite r,i)) =
      ∫ z, Z z * c (D.positive (B := B) L M K slope
        (shiftPositiveObserved (B := B) r
          (shiftPositiveObserved (B := B) q (observePositiveSigns rank z)))) *
        (rootedGroundedWalkGradient (B := B) L M K slope rank (midpointFourierPayoff k ε)
          (shiftDart (cellOffset B q) (shiftDart (cellOffset B r) a)) z / (ε : ℂ))
            ∂rootedSignedLaw b d p rate := by
  intro q
  have hscale : 0 < ε * (B : ℝ) := mul_pos hε (by exact_mod_cast NeZero.pos B)
  rw [spatialDepartureAtomExpectation_pairing (B := B) D L M K slope rank p rate ε hε k a Z hZ hZb
    (x + (ε * B) • realSite r) c]
  dsimp only
  rw [spatialFloorCell_add_offset x r (ε * B) hscale]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [shiftPositiveObserved_add]
    have hh : shiftDart (cellOffset B (q+r)) a =
        shiftDart (cellOffset B q) (shiftDart (cellOffset B r) a) := by
      cases a <;> simp [shiftDart,shiftState,cellOffset_add,add_assoc]
    rw [hh]

end LorentzMirror.Homogenization
