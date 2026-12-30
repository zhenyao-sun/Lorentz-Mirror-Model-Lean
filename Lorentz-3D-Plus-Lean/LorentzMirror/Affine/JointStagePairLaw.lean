import LorentzMirror.Affine.StageLocalPairReadout
import LorentzMirror.Affine.StageWaitingIdentification
import LorentzMirror.Affine.JointStageTrailTape
import LorentzMirror.Affine.IdealTwoWalk
import LorentzMirror.Affine.IdealStageCoupling

open MeasureTheory ProbabilityTheory
open scoped Classical unitInterval

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ} {V : CutVolume d} {s : SearchState d}

abbrev StageLocalSource (s : SearchState d) :=
  ((ℕ ⊕ StagePort s) → Bool) × (StagePort s → Bool)

noncomputable def stageLocalSourceLaw (s : SearchState d) : Measure (StageLocalSource s) :=
  (Measure.infinitePi (fun _ : ℕ ⊕ StagePort s => fairCoin)).prod (localCoinLaw (StagePort s))

instance (s : SearchState d) : IsProbabilityMeasure (stageLocalSourceLaw s) := by
  unfold stageLocalSourceLaw
  infer_instance

/-- A successful frame with its actual order of discoveries. -/
abbrev OrderedStageFrame (V : CutVolume d) (s : SearchState d) :=
  {f : StageCoinFrame V s // StageParentOrder f.edge}

noncomputable def stagePairTapeForFrame (rank : StagePort s ↪ ℕ) (embed : V.Dart ↪ ℕ) :
    Option (OrderedStageFrame V s) → StageLocalSource s → (StagePort s → Bool)
  | none => Prod.snd
  | some ⟨f, _⟩ => fun z => freshPairCoinTape f.edge f.matching rank
      (goodLocalCoinInput f.labels f.edge f.environment f.matching f.turn f.routes
        f.exterior f.active rank embed z.1 z.2)

private theorem measurable_fixedStageTrailTape (rank : StagePort s ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (f : StageCoinFrame V s) :
    Measurable (fixedStageTrailTape f.labels f.edge f.environment f.matching f.turn f.routes
      f.exterior f.active rank embed) :=
  measurable_pi_iff.2 fun a =>
    (measurable_of_countable (orientCoin (stageTapeFlip f.labels f.edge f.environment f.matching
      f.turn f.routes f.exterior f.active rank a))).comp (measurable_pi_apply
        (stageTapeIndex f.labels f.edge f.environment f.matching f.turn f.routes f.exterior f.active rank embed a))

theorem measurable_stagePairTapeForFrame (rank : StagePort s ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (frame : Option (OrderedStageFrame V s)) :
    Measurable (stagePairTapeForFrame rank embed frame) := by
  cases frame with
  | none => exact measurable_snd
  | some f =>
    let E := (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : StagePort s ⊕ StagePort s => Bool)).symm
    exact (measurable_of_countable (freshPairCoinTape f.val.edge f.val.matching rank)).comp
      (E.measurable.comp ((measurable_fixedStageTrailTape rank embed f.val).prodMap measurable_id))

theorem stagePairTapeForFrame_law (rank : StagePort s ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (frame : Option (OrderedStageFrame V s)) :
    (stageLocalSourceLaw s).map (stagePairTapeForFrame rank embed frame) = localCoinLaw (StagePort s) := by
  cases frame with
  | none =>
    exact (measurePreserving_snd (ν := localCoinLaw (StagePort s))
      (μ := Measure.infinitePi (fun _ : ℕ ⊕ StagePort s => fairCoin))).map_eq
  | some ordered =>
    obtain ⟨f, hOrder⟩ := ordered
    let T := fixedStageTrailTape f.labels f.edge f.environment f.matching f.turn f.routes
      f.exterior f.active rank embed
    let A := freshPairCoinTape f.edge f.matching rank
    let E := (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : StagePort s ⊕ StagePort s => Bool)).symm
    have hT : Measurable T := measurable_fixedStageTrailTape rank embed f
    have hA : Measurable A := measurable_of_countable _
    have hsplit := (measurePreserving_sumPiEquivProdPi_symm
      (fun _ : StagePort s ⊕ StagePort s => fairCoin)).map_eq
    change (stageLocalSourceLaw s).map (A ∘ E ∘ Prod.map T id) = _
    rw [← Measure.map_map hA (E.measurable.comp (hT.prodMap measurable_id)),
      ← Measure.map_map E.measurable (hT.prodMap measurable_id), stageLocalSourceLaw,
      ← Measure.map_prod_map _ _ hT measurable_id, Measure.map_id,
      fixedStageTrailTape_law]
    change (((localCoinLaw (StagePort s)).prod (localCoinLaw (StagePort s))).map E).map A = _
    unfold localCoinLaw
    rw [hsplit, ← Measure.infinitePi_eq_pi]
    exact freshPairCoinTape_law f.labels f.edge f.environment f.matching f.turn f.routes
      f.exterior f.active rank hOrder

/-- The conditional product law at each frame also gives the joint
law on arbitrary pre-sign sample spaces with measurable readout. -/
theorem stagePairTape_joint_law_of_measurable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (rank : StagePort s ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (frame : X → Option (OrderedStageFrame V s))
    (hm : Measurable (fun z : X × StageLocalSource s => stagePairTapeForFrame rank embed (frame z.1) z.2)) :
    MeasurePreserving
      (fun z : X × StageLocalSource s => (z.1, stagePairTapeForFrame rank embed (frame z.1) z.2))
      (μ.prod (stageLocalSourceLaw s)) (μ.prod (localCoinLaw (StagePort s))) :=
  (MeasurePreserving.id μ).skew_product (g := fun x => stagePairTapeForFrame rank embed (frame x))
    hm (ae_of_all _ fun x => stagePairTapeForFrame_law rank embed (frame x))

/-- All pair coins stay independent of the pre-sign report. In
particular that report may include the entire matching and wait array
and the indicator of the physical coupling event. -/
theorem stagePairTape_joint_law {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    (μ : Measure X) [IsFiniteMeasure μ] (rank : StagePort s ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (frame : X → Option (OrderedStageFrame V s)) :
    MeasurePreserving
      (fun z : X × StageLocalSource s => (z.1, stagePairTapeForFrame rank embed (frame z.1) z.2))
      (μ.prod (stageLocalSourceLaw s)) (μ.prod (localCoinLaw (StagePort s))) :=
  stagePairTape_joint_law_of_measurable μ rank embed frame
    (measurable_from_prod_countable_right fun x => measurable_stagePairTapeForFrame rank embed (frame x))

/-- Push the actual pair coupling through a measurable observation
of the pre-sign data, such as the joint geometric waits and matching
field. The observation keeps its own marginal law and acquires an
independent product of fair local coins. -/
theorem stagePairTape_observed_law {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (rank : StagePort s ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (frame : X → Option (OrderedStageFrame V s)) {observe : X → Y} (ho : Measurable observe) :
    (μ.prod (stageLocalSourceLaw s)).map
      (fun z : X × StageLocalSource s => (observe z.1, stagePairTapeForFrame rank embed (frame z.1) z.2)) =
        (μ.map observe).prod (localCoinLaw (StagePort s)) := by
  have h := stagePairTape_joint_law μ rank embed frame
  change (μ.prod (stageLocalSourceLaw s)).map
    (Prod.map observe id ∘ fun z => (z.1, stagePairTapeForFrame rank embed (frame z.1) z.2)) = _
  rw [← Measure.map_map (ho.prodMap measurable_id) h.measurable, h.map_eq,
    ← Measure.map_prod_map _ _ ho measurable_id, Measure.map_id]

/-- Regroup local pair coordinates by stage, without changing their
independent law. -/
theorem groupStageCoins_law :
    (localCoinLaw (StagePort s)).map (fun c (j : Fin s.idealSize) (v : Port d) => c (j,v)) =
      Measure.pi (fun _ : Fin s.idealSize => localCoinLaw (Port d)) := by
  let G (c : StagePort s → Bool) (j : Fin s.idealSize) (v : Port d) := c (j,v)
  apply Measure.ext_of_singleton
  intro g
  have hp : G ⁻¹' {g} = {fun a : StagePort s => g a.1 a.2} := by
    ext c
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      funext a
      exact congrFun (congrFun h a.1) a.2
    · intro h
      funext j v
      exact congrFun h (j,v)
  change ((localCoinLaw (StagePort s)).map G) {g} = _
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton g), hp]
  simp only [localCoinLaw, Measure.pi_singleton]
  exact Fintype.prod_prod_type _

/-- The fixed stage array has the exact independent ideal seed law,
jointly with any independent numbered waiting array. -/
theorem zipStageSeeds_law {W : Type*} [MeasurableSpace W] (ν : Measure W)
    [IsFiniteMeasure ν] :
    ((ν.prod (idealMatchingLaw d (Fin s.idealSize))).prod (localCoinLaw (StagePort s))).map
      (fun z => (z.1.1, fun j : Fin s.idealSize => (z.1.2 j, fun v : Port d => z.2 (j,v)))) =
        ν.prod (Measure.pi (fun _ : Fin s.idealSize => portSeedLaw d)) := by
  let M := idealMatchingLaw d (Fin s.idealSize)
  let C := localCoinLaw (StagePort s)
  let P := Measure.pi (fun _ : Fin s.idealSize => localCoinLaw (Port d))
  let G (c : StagePort s → Bool) (j : Fin s.idealSize) (v : Port d) := c (j,v)
  let E := (MeasurableEquiv.arrowProdEquivProdArrow (Matching d)
    (Port d → Bool) (Fin s.idealSize)).symm
  have hG : MeasurePreserving G C P := ⟨measurable_of_countable _, groupStageCoins_law⟩
  have hE : MeasurePreserving E (M.prod P)
      (Measure.pi (fun _ : Fin s.idealSize => portSeedLaw d)) :=
    (measurePreserving_arrowProdEquivProdArrow (Matching d) (Port d → Bool)
      (Fin s.idealSize) (fun _ => uniformMatching d) (fun _ => localCoinLaw (Port d))).symm
  have h := ((MeasurePreserving.id ν).prod hE).comp
    (((MeasurePreserving.id ν).prod ((MeasurePreserving.id M).prod hG)).comp
      (measurePreserving_prodAssoc ν M C))
  exact h.map_eq

/-- Combine the exact chronological waits, the shared matching
selection, and the fresh matching-pair tape on one fixed stage sample
space. The seed grouping uses the same stage labels as the physical
root/child readout. -/
theorem joint_geometric_stageSeed_law (cutoff : ℕ) (p : I) (hp : p ≠ 0)
    (rank : StagePort s ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (good : Set (Site d ⊕ ℕ → Bool)) (hg : MeasurableSet good)
    (pick : (Site d ⊕ ℕ → Bool) → Fin s.idealSize → Site d)
    (hPick : ∀ a, Measurable (fun x => pick x a))
    (hInj : ∀ x ∈ good, Function.Injective (pick x))
    (frame : ((Site d ⊕ ℕ → Bool) × MatchingDraw d (Site d) (Fin s.idealSize)) →
      Option (OrderedStageFrame V s))
    (hFrame : Measurable (fun z :
      ((Site d ⊕ ℕ → Bool) × MatchingDraw d (Site d) (Fin s.idealSize)) × StageLocalSource s =>
        stagePairTapeForFrame rank embed (frame z.1) z.2)) :
    let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))
    let draw := (Measure.infinitePi (fun _ : Site d => uniformMatching d)).prod
      (idealMatchingLaw d (Fin s.idealSize))
    ((μ.prod draw).prod (stageLocalSourceLaw s)).map (fun z =>
      (waitingPrefix (forestPlan s.discoveries.length s.idealRoots).length
          (Adaptive.answer (query cutoff s) z.1.1),
        fun j : Fin s.idealSize =>
          (shareSeeds good pick z.1.1 z.1.2 j, fun v : Port d =>
            stagePairTapeForFrame rank embed (frame z.1) z.2 (j,v)))) =
      (Measure.pi (fun _ : StageScans s => geometricMeasure p)).prod
        (Measure.pi (fun _ : Fin s.idealSize => portSeedLaw d)) := by
  let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))
  let draw := (Measure.infinitePi (fun _ : Site d => uniformMatching d)).prod
    (idealMatchingLaw d (Fin s.idealSize))
  let _ : IsProbabilityMeasure draw := by dsimp [draw,idealMatchingLaw]; infer_instance
  let ν := Measure.pi (fun _ : StageScans s => geometricMeasure p)
  let M := idealMatchingLaw d (Fin s.idealSize)
  let C := localCoinLaw (StagePort s)
  have hShare := shareSeeds_preserves_joint_law (uniformMatching d) μ good hg pick hPick hInj
  have hWait := ideal_stage_lengths_law cutoff s p hp (forestPlan s.discoveries.length s.idealRoots).length
  have hData := (hWait.prod (MeasurePreserving.id M)).comp hShare
  have hCoins := stagePairTape_joint_law_of_measurable (μ.prod draw) rank embed frame hFrame
  have hStage := (hData.prod (MeasurePreserving.id C)).comp hCoins
  let zip (z : ((StageScans s → ℕ) × (Fin s.idealSize → Matching d)) × (StagePort s → Bool)) :=
    (z.1.1, fun j : Fin s.idealSize => (z.1.2 j, fun v : Port d => z.2 (j,v)))
  have hz : Measurable zip := measurable_of_countable _
  have h := Measure.map_map (μ := (μ.prod draw).prod (stageLocalSourceLaw s)) hz hStage.measurable
  rw [hStage.map_eq, zipStageSeeds_law (s := s) ν] at h
  exact h.symm

section ActualHistory

local instance : MeasurableSpace (List Bool) := ⊤
local instance : MeasurableSingletonClass (List Bool) := ⟨fun _ => trivial⟩

theorem measurable_numbered_history (cutoff n : ℕ) :
    Measurable (fun f => Adaptive.history (query cutoff s) f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have ha := (measurable_pi_apply n).comp (Adaptive.measurable_answer_stream (query cutoff s))
    exact (measurable_of_countable (fun z : List Bool × Bool => z.1 ++ [z.2])).comp (ih.prodMk ha)

/-- Use exactly the completed chronological history and its discovered
sites for matching sharing. There is no separate choice of an ideal
matching selector or injectivity event. -/
theorem joint_geometric_discoverySeed_law (cutoff n : ℕ) (p : I) (hp : p ≠ 0)
    (hs : s.discoveries.Nodup) (rank : StagePort s ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (frame : ((Site d ⊕ ℕ → Bool) × MatchingDraw d (Site d) (Fin s.idealSize)) →
      Option (OrderedStageFrame V s))
    (hFrame : Measurable (fun z :
      ((Site d ⊕ ℕ → Bool) × MatchingDraw d (Site d) (Fin s.idealSize)) × StageLocalSource s =>
        stagePairTapeForFrame rank embed (frame z.1) z.2)) :
    let hist := fun f => Adaptive.history (query cutoff s) f n
    let good := {f | CompleteFlags cutoff s (hist f)}
    let pick := fun f => forestSite cutoff s (hist f)
    let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))
    let draw := (Measure.infinitePi (fun _ : Site d => uniformMatching d)).prod
      (idealMatchingLaw d (Fin s.idealSize))
    ((μ.prod draw).prod (stageLocalSourceLaw s)).map (fun z =>
      (waitingPrefix (forestPlan s.discoveries.length s.idealRoots).length
          (Adaptive.answer (query cutoff s) z.1.1),
        fun j : Fin s.idealSize =>
          (shareSeeds good pick z.1.1 z.1.2 j, fun v : Port d =>
            stagePairTapeForFrame rank embed (frame z.1) z.2 (j,v)))) =
      (Measure.pi (fun _ : StageScans s => geometricMeasure p)).prod
        (Measure.pi (fun _ : Fin s.idealSize => portSeedLaw d)) := by
  let hist := fun f => Adaptive.history (query cutoff s) f n
  have hh : Measurable hist := measurable_numbered_history cutoff n
  exact joint_geometric_stageSeed_law cutoff p hp rank embed
    {f | CompleteFlags cutoff s (hist f)} (hh (show MeasurableSet {l : List Bool | CompleteFlags cutoff s l} from MeasurableSet.of_discrete))
    (fun f => forestSite cutoff s (hist f))
    (fun a => (measurable_of_countable (fun l : List Bool => forestSite cutoff s l a)).comp hh)
    (fun f hf => forestSite_injective cutoff s (hist f) hs hf) frame hFrame

end ActualHistory

end LorentzMirror.Affine.Raw
