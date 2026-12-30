import LorentzMirror.Affine.FiniteMidpointFrame
import LorentzMirror.Affine.DecoratedOrientation

open MeasureTheory ProbabilityTheory
open scoped Classical unitInterval

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

abbrev MidpointRawDraw (s : SearchState d) :=
  ((Site d ⊕ ℕ → Bool) × MatchingDraw d (Site d) (Fin s.idealSize)) × StageLocalSource s

noncomputable def midpointRawLaw (s : SearchState d) (p : I) : Measure (MidpointRawDraw s) :=
  ((Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))).prod
    ((Measure.infinitePi (fun _ : Site d => uniformMatching d)).prod
      (idealMatchingLaw d (Fin s.idealSize)))).prod (stageLocalSourceLaw s)

instance (s : SearchState d) (p : I) : IsProbabilityMeasure (midpointRawLaw s p) := by
  unfold midpointRawLaw idealMatchingLaw
  infer_instance

noncomputable def midpointStageData (V : CutVolume d) (cutoff n : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (rank : StagePort (initial lo₁ lo₂ normal K) ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (z : MidpointRawDraw (initial lo₁ lo₂ normal K)) :
    (StageScans (initial lo₁ lo₂ normal K) → ℕ) ×
      (Fin (initial lo₁ lo₂ normal K).idealSize → PortSeed d) :=
  let s := initial lo₁ lo₂ normal K
  let q := midpointReportOfDraw V cutoff n lo₁ lo₂ normal K z.1
  let coins := stagePairTapeForFrame rank embed (midpointFrameFromReport V cutoff lo₁ lo₂ normal K q) z.2
  (waitingPrefix (forestPlan s.discoveries.length s.idealRoots).length (Adaptive.answer (query cutoff s) z.1.1),
    fun j => (q.2.2 j, fun v => coins (j,v)))

theorem midpointStageData_measurePreserving (V : CutVolume d) (cutoff n : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (p : I) (hp : p ≠ 0)
    (rank : StagePort (initial lo₁ lo₂ normal K) ↪ ℕ) (embed : V.Dart ↪ ℕ) :
    let s := initial lo₁ lo₂ normal K
    MeasurePreserving (midpointStageData V cutoff n lo₁ lo₂ normal K rank embed) (midpointRawLaw s p)
      ((Measure.pi (fun _ : StageScans s => geometricMeasure p)).prod
        (Measure.pi fun _ : Fin s.idealSize => portSeedLaw d)) := by
  intro s
  let report := midpointReportOfDraw V cutoff n lo₁ lo₂ normal K
  let frame := midpointFrameFromReport V cutoff lo₁ lo₂ normal K ∘ report
  have hr := measurable_midpointReportOfDraw V cutoff n lo₁ lo₂ normal K
  have hf := measurable_midpointFrameReadout cutoff lo₁ lo₂ normal K report hr rank embed
  refine ⟨?_,joint_geometric_discoverySeed_law cutoff n p hp (by simp [s,initial]) rank embed frame hf⟩
  apply ((ideal_stage_lengths_law cutoff s p hp
    (forestPlan s.discoveries.length s.idealRoots).length).measurable.comp
      (measurable_fst.comp measurable_fst)).prodMk
  apply measurable_pi_iff.2
  intro j
  exact ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp
    (hr.comp measurable_fst)))).prodMk
    (measurable_pi_iff.2 fun v => (measurable_pi_apply (j,v)).comp hf)

theorem midpointDiscoverySeeds_measurePreserving (s : SearchState d) :
    MeasurePreserving (fun (z : Fin s.idealSize → PortSeed d) (j : StageScans s) => z (discoveryLabel s j))
      (Measure.pi fun _ : Fin s.idealSize => portSeedLaw d)
      (Measure.pi fun _ : StageScans s => portSeedLaw d) := by
  have : IsProbabilityMeasure (portSeedLaw d) := by unfold portSeedLaw; infer_instance
  refine ⟨measurable_of_countable _, ?_⟩
  rw [← Measure.infinitePi_eq_pi]
  exact iid_restrict_map (portSeedLaw d) _ (discoveryLabel_injective s)

/-- Joint law of all four actual adaptive midpoint half-scans with
independent padding at every unoccupied branch. -/
theorem actualMidpointForest_measurePreserving (V : CutVolume d) (cutoff n : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K N : ℕ) (p : I) (hp : p ≠ 0)
    (rank : StagePort (initial lo₁ lo₂ normal K) ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (hN : ∀ i : StageScans (initial lo₁ lo₂ normal K),
      (stageTreeAddress (initial lo₁ lo₂ normal K) i).2.length ≤ N) :
    let s := initial lo₁ lo₂ normal K
    MeasurePreserving (fun z : MidpointRawDraw s × StageForestTape s N =>
      let actual := midpointStageData V cutoff n lo₁ lo₂ normal K rank embed z.1
      paddedStageForest N hN (actual.1, fun j => actual.2 (discoveryLabel s j)) z.2)
      ((midpointRawLaw s p).prod (stageForestTapeLaw s p N))
      (Measure.pi fun _ : Fin s.pending.length => (geometricMeasure p).prod (idealDecoratedLaw d p N)) := by
  intro s
  let ν := Measure.pi (fun _ : StageScans s => geometricMeasure p)
  have hr := midpointStageData_measurePreserving V cutoff n lo₁ lo₂ normal K p hp rank embed
  have h := ((MeasurePreserving.id ν).prod (midpointDiscoverySeeds_measurePreserving s)).comp hr
  exact (paddedStageForest_measurePreserving p N hN).comp
    (h.prod (MeasurePreserving.id (stageForestTapeLaw s p N)))

end LorentzMirror.Affine.Raw
