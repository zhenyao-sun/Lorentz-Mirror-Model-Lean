import LorentzMirror.Affine.PaddedTapeMatched
import LorentzMirror.Affine.FinitePathLocality
import LorentzMirror.Affine.MidpointStagePairReadout

open scoped Classical unitInterval

namespace LorentzMirror.Affine.Raw

open Moments DirectedNetwork Affine.CutVolume

variable {d : ℕ}
variable (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ)
    (flags : List Bool) (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (hfit : transcriptErased cutoff (initial lo₁ lo₂ normal K) flags ⊆ V.sites)
    (η : Site d → Bool × Matching d) (retained : Finset (Site d))
    (hretain : transcriptErased cutoff (initial lo₁ lo₂ normal K) flags ⊆ retained)
    (hactive : ∀ a : registeredPorts V (transcriptErased cutoff (initial lo₁ lo₂ normal K) flags),
      V.Active (fun x => (η x).2) (.inl a.val)) (axis : Fin d)

set_option quotPrecheck false
local notation "s₀" => initial lo₁ lo₂ normal K
local notation "ω₀" => fun x => (η x).2
local notation "E₀" => stagePortEquiv V cutoff (initial lo₁ lo₂ normal K) flags (by simp [initial]) h hfit

variable (f : OrderedStageFrame V (initial lo₁ lo₂ normal K))
    (hEdge : f.val.edge = midpointForestEdge cutoff lo₁ lo₂ normal K flags h)
    (hLabels : ∀ a, (f.val.labels a).val =
      (stagePortEquiv V cutoff (initial lo₁ lo₂ normal K) flags (by simp [initial]) h hfit a).val)
    (hScatter : V.scatter f.val.environment = V.scatter (fun x => (η x).2))
    (hturn : ∀ a, stagePortEquiv V cutoff (initial lo₁ lo₂ normal K) flags (by simp [initial]) h hfit
      (stageTurn f.val.matching a) =
        registeredTurn V (fun x => (η x).2) (transcriptErased cutoff (initial lo₁ lo₂ normal K) flags)
          (stagePortEquiv V cutoff (initial lo₁ lo₂ normal K) flags (by simp [initial]) h hfit a))
    (hcert : ∀ a b, f.val.edge a b → ErasedRoute V (fun x => (η x).2)
      (transcriptErased cutoff (initial lo₁ lo₂ normal K) flags)
      (stagePortEquiv V cutoff (initial lo₁ lo₂ normal K) flags (by simp [initial]) h hfit a).val
      (stagePortEquiv V cutoff (initial lo₁ lo₂ normal K) flags (by simp [initial]) h hfit b).val)
    (hreport : selectedExteriorPorts V (fun x => (η x).2)
      (transcriptErased cutoff (initial lo₁ lo₂ normal K) flags)
      (fun x y => ¬ stageRegistration
        (stagePortEquiv V cutoff (initial lo₁ lo₂ normal K) flags (by simp [initial]) h hfit) f.val.edge x y) = none)
    (rank : StagePort (initial lo₁ lo₂ normal K) ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (source : StageLocalSource (initial lo₁ lo₂ normal K))

local notation "S₀" => V.signsOfCoins (fun x => (η x).2) (fun q => source.1 (.inl (embed q.val.val.val)))
local notation "X₀" => stageRetainedVertex V cutoff (initial lo₁ lo₂ normal K) flags (by simp [initial])
  h hfit η retained hretain hactive axis
local notation "B₀" => fixedStageTrailTape E₀ f.val.edge (fun x => (η x).2) f.val.matching
  hturn hcert hreport hactive rank embed source.1
local notation "T₀" => fixedStageTrailTape f.val.labels f.val.edge f.val.environment f.val.matching
  f.val.turn f.val.routes f.val.exterior f.val.active rank embed source.1

include hLabels hScatter in
/-- The finite table and the original field read the same directed
coin at every registered physical port. -/
theorem midpointStageTape_out_original (a : StagePort s₀) :
    stageOutFromTape f.val.edge f.val.matching rank T₀ a =
      stageOutFromTape f.val.edge f.val.matching rank B₀ a := by
  rw [stageOutFromTape_eq_physical,stageOutFromTape_eq_physical]
  exact V.ambientForward_eq_of_scatter_eq hScatter (fun a => source.1 (.inl (embed a))) _ _
    (congrArg Sum.inl (hLabels a))

include hEdge hLabels hScatter hturn hcert hreport in
/-- Transport the actual midpoint face score through the recursively
padded tree, while the physical score uses the original environment. -/
theorem paddedMidpointScore_original
    (p : I) (wait : StageScans s₀ → ℕ) (unused : StageForestTape s₀ K)
    (hwait : ∀ i, (stageRay s₀ i).depth < K →
      (acceptedStageTask cutoff s₀ flags h i).distance = wait i + 1)
    (hscans : ∀ i, (stageRay s₀ i).depth < K →
      PhysicalTranscriptChild V η retained S₀ axis (p : ℝ) (acceptedStageTask cutoff s₀ flags h i))
    (i : StageScans s₀) (n k : ℕ) (hn : n+1 ≤ (stageRay s₀ i).depth) (hk : k ≤ n+1)
    (mid : Site d) (b : Bool) (l r : ℕ)
    (hdir : (stageRay s₀ i).direction = (normal,b))
    (z : Crossing V ω₀ retained (V.orientationFromSigns ω₀ retained S₀))
    (left : V.PortAt) (hl : left.1.val = midpointRay mid normal (!b) l)
    (hr : (X₀ i).val.val = midpointRay mid normal b r)
    (htail : z.1.val.val.val.val = .inl left)
    (hhead : (V.reverseJump ω₀ retained z.1.val.val).val.val = .inl ((X₀ i).val,(normal,!b)))
    (hSign : crossingSign V ω₀ retained (V.orientationFromSigns ω₀ retained S₀) z = if b then 1 else -1) :
    let hN := midpointStage_address_length_le lo₁ lo₂ normal K
    let actual := (wait, fun j : StageScans s₀ =>
      (f.val.matching (discoveryLabel s₀ j),fun v => stagePairTapeForFrame rank embed (some f) source (discoveryLabel s₀ j,v)))
    let tape := encodeStageForest K (paddedStageForest K hN actual unused)
    let hn' : (stageTreeWord i).length+n ≤ K := by
      have hh := stageTreeAddress_length_depth s₀ K (fun t ht => (initial_task_data lo₁ lo₂ normal K ht).1) i
      simp only [stageTreeWord,List.length_reverse]; omega
    let O := V.orientationFromSigns ω₀ retained S₀
    let G := V.directed ω₀ retained O
    let a := increment V ω₀ retained S₀ axis (p : ℝ)
    bondScore V ω₀ retained O (G.fluxWeight a (trial G a k)) (positiveBond V ω₀ retained O z) =
      idealDecoratedMidpointScore p axis normal b n k hk l r (tapeStageTree tape i n hn') := by
  intro hN actual tape hn' O G a
  have hports (j : StageScans s₀)
      (hj : stageOutFromTape f.val.edge f.val.matching rank B₀
        (discoveryLabel s₀ j,(stageRay s₀ j).direction.opposite) = false) (v : Port d) :
      childOut (actual.2 j).1 (actual.2 j).2 (stageRay s₀ j).direction.opposite v =
        stageOutFromTape f.val.edge f.val.matching rank B₀ (discoveryLabel s₀ j,v) := by
    let hEq := midpointStageTape_out_original V cutoff lo₁ lo₂ normal K flags h hfit η hactive
      f hLabels hScatter hturn hcert hreport rank embed source
    exact (midpointStage_childOut_tape V cutoff lo₁ lo₂ normal K flags h f hEdge rank embed source j
      ((hEq _).trans hj) v).trans (hEq _)
  let right : V.PortAt := ((X₀ i).val,(normal,!b))
  have hin : stageOutFromTape f.val.edge f.val.matching rank B₀
      (discoveryLabel s₀ i,(stageRay s₀ i).direction.opposite) = false := by
    rw [hdir]
    rw [stageOutFromTape_eq_physical]
    let jump := coreJumpAt (ω := ω₀) retained right
      (hretain (E₀ (discoveryLabel s₀ i,(normal,!b))).property)
      (stageRetainedVertex_active V cutoff s₀ flags (by simp [initial]) h hfit η retained hretain hactive axis i (normal,!b))
    have he : V.reverseJump ω₀ retained z.1.val.val = jump := Subtype.ext (Subtype.ext hhead)
    change O.forward jump = false
    rw [← he,O.reverse_forward,z.1.val.property]
    rfl
  have hDepthN (j : StageScans s₀) : (stageTreeWord j).length + (stageRay s₀ j).depth ≤ K+1 := by
    have hh := stageTreeAddress_length_depth s₀ K (fun t ht => (initial_task_data lo₁ lo₂ normal K ht).1) j
    simp only [stageTreeWord,List.length_reverse]; omega
  have hm := paddedTapeStage_matched V cutoff s₀ flags (by simp [initial]) h hfit η retained hretain hactive
    axis f.val.edge f.val.matching hturn hcert hreport rank embed source.1 K K
    (fun t ht => (initial_task_data lo₁ lo₂ normal K ht).1) hN hDepthN p actual unused hwait hscans hports n i hn hin
  rw [hdir] at hm
  exact bondScore_matched_midpoint V ω₀ retained S₀ p axis mid normal l r b z left right (X₀ i)
    hl hr htail hhead rfl hSign n k hk _ hm

/-- At a midpoint half-root the recursively matched score is
literally the score of the full independent decorated tree. -/
theorem idealMidpointScore_tapeStageTree_root {d N : ℕ} {s : SearchState d}
    (t : DecoratedStageForest s N) (i : StageScans s)
    (hi : (stageRay s i).parent = none) (p : I) (axis normal : Fin d) (b : Bool)
    (n k : ℕ) (hn : (stageTreeWord i).length+n ≤ N) (hk : k ≤ n+1) (l r : ℕ) :
    idealDecoratedMidpointScore p axis normal b n k hk l r
      (tapeStageTree (encodeStageForest N t) i n hn) =
      idealDecoratedMidpointScore p axis normal b N k (by omega) l r (t (stageTreeRoot i)).2 := by
  unfold idealDecoratedMidpointScore
  rw [tapeStageTree_root_corrector t i hi p axis n k hn hk]

/-- The exact wait used by the joint adaptive law gives the physical
child length, including the outgoing step from the preceding mark. -/
theorem midpointStage_child_geometric_distance {d : ℕ} (cutoff : ℕ) (hc : 1 < cutoff)
    (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) (field : Site d ⊕ ℕ → Bool) (N : ℕ)
    (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K)
      (Adaptive.history (query cutoff (initial lo₁ lo₂ normal K)) field N))
    (i : StageScans (initial lo₁ lo₂ normal K))
    (hi : (stageRay (initial lo₁ lo₂ normal K) i).depth < K) :
    (acceptedStageTask cutoff (initial lo₁ lo₂ normal K) _ h i).distance =
      waitingPrefix _ (Adaptive.answer (query cutoff (initial lo₁ lo₂ normal K)) field) i + 1 := by
  have hdep := initial_plan_atDepth K (initial lo₁ lo₂ normal K)
    (fun t ht => (initial_task_data lo₁ lo₂ normal K ht).1) _ (List.get_mem _ i)
  have he : (stageRay (initial lo₁ lo₂ normal K) i).parent ≠ none := fun hh => hi.ne (hdep.2.mp hh)
  simpa only [he,ite_false] using midpointStage_geometric_distance cutoff hc lo₁ lo₂ normal K field N h i

end LorentzMirror.Affine.Raw
