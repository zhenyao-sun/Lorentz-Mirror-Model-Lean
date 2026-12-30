import LorentzMirror.Affine.FixedStageTrailTape

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ} (V : CutVolume d) (s : SearchState d)

/-- Data fixed before sampling any sign. A valid frame records the actual
successful registered port system. A failed report can be represented by
absence of a frame, without affecting the fixed ideal tape space. -/
structure StageCoinFrame where
  window : Finset (Site d)
  environment : Environment d
  edge : StagePort s → StagePort s → Prop
  labels : StagePort s ≃ registeredPorts V window
  matching : Fin s.idealSize → Matching d
  turn : ∀ a, labels (stageTurn matching a) = registeredTurn V environment window (labels a)
  routes : ∀ a b, edge a b → ErasedRoute V environment window (labels a).val (labels b).val
  exterior : selectedExteriorPorts V environment window (fun x y => ¬ stageRegistration labels edge x y) = none
  active : ∀ a : registeredPorts V window, V.Active environment (.inl a.val)

variable {V s}

noncomputable def tapeIndexForFrame (rank : StagePort s ↪ ℕ) (embed : V.Dart ↪ ℕ) :
    Option (StageCoinFrame V s) → StagePort s → ℕ ⊕ StagePort s
  | none => Sum.inr
  | some f => stageTapeIndex f.labels f.edge f.environment f.matching f.turn f.routes
      f.exterior f.active rank embed

noncomputable def tapeFlipForFrame (rank : StagePort s ↪ ℕ) :
    Option (StageCoinFrame V s) → StagePort s → Bool
  | none => fun _ => false
  | some f => stageTapeFlip f.labels f.edge f.environment f.matching f.turn f.routes f.exterior f.active rank

noncomputable def stageTapeForFrame (rank : StagePort s ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (f : Option (StageCoinFrame V s)) (z : (ℕ ⊕ StagePort s) → Bool) (a : StagePort s) : Bool :=
  orientCoin (tapeFlipForFrame rank f a) (z (tapeIndexForFrame rank embed f a))

theorem stageTapeForFrame_law (rank : StagePort s ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (f : Option (StageCoinFrame V s)) :
    (Measure.infinitePi (fun _ : ℕ ⊕ StagePort s => fairCoin)).map (stageTapeForFrame rank embed f) =
      localCoinLaw (StagePort s) := by
  cases f with
  | none => exact iid_restrict_map fairCoin Sum.inr Sum.inr_injective
  | some f =>
    exact fixedStageTrailTape_law f.labels f.edge f.environment f.matching f.turn f.routes
      f.exterior f.active rank embed

local instance stageTapeIndexMeasurable : MeasurableSpace (ℕ ⊕ StagePort s) := ⊤
local instance stageTapeIndexSingleton : MeasurableSingletonClass (ℕ ⊕ StagePort s) := ⟨fun _ => trivial⟩

/-- The complete ideal trail tape is independent of the pre-sign
observation, even when that observation selects the successful frame
using all matching, retention and exterior measurements. On a failed
frame every ideal slot uses its private fallback coordinate. -/
theorem stageTape_joint_law {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (rank : StagePort s ↪ ℕ) (embed : V.Dart ↪ ℕ) (frame : X → Option (StageCoinFrame V s))
    (hidx : ∀ a, Measurable (fun x => tapeIndexForFrame rank embed (frame x) a))
    (hflip : ∀ a, Measurable (fun x => tapeFlipForFrame rank (frame x) a)) :
    MeasurePreserving
      (fun q : X × ((ℕ ⊕ StagePort s) → Bool) => (q.1,stageTapeForFrame rank embed (frame q.1) q.2))
      (μ.prod (Measure.infinitePi (fun _ : ℕ ⊕ StagePort s => fairCoin)))
      (μ.prod (localCoinLaw (StagePort s))) := by
  refine (MeasurePreserving.id μ).skew_product (g := fun x => stageTapeForFrame rank embed (frame x)) ?_ ?_
  · apply measurable_pi_iff.2
    intro a
    have hm := measurable_read_at (A := Bool) (fun x => tapeIndexForFrame rank embed (frame x) a) (hidx a)
    exact (measurable_of_countable (fun z : Bool × Bool => orientCoin z.1 z.2)).comp
      (((hflip a).comp measurable_fst).prodMk hm)
  · exact ae_of_all _ fun x => stageTapeForFrame_law rank embed (frame x)

/-- For the finite pre-sign report tables, the coordinate and flip
selectors are measurable without further hypotheses on their definitions. -/
theorem stageTape_joint_law_of_countable {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (rank : StagePort s ↪ ℕ) (embed : V.Dart ↪ ℕ) (frame : X → Option (StageCoinFrame V s)) :
    MeasurePreserving
      (fun q : X × ((ℕ ⊕ StagePort s) → Bool) => (q.1,stageTapeForFrame rank embed (frame q.1) q.2))
      (μ.prod (Measure.infinitePi (fun _ : ℕ ⊕ StagePort s => fairCoin)))
      (μ.prod (localCoinLaw (StagePort s))) :=
  stageTape_joint_law μ rank embed frame
    (fun a => measurable_of_countable (fun x => tapeIndexForFrame rank embed (frame x) a))
    (fun a => measurable_of_countable (fun x => tapeFlipForFrame rank (frame x) a))

end LorentzMirror.Affine.Raw
