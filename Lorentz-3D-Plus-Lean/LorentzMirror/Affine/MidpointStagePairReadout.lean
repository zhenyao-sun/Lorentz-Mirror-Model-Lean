import LorentzMirror.Affine.StageForestReadout

open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

theorem midpointStage_direction (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d)
    (K : ℕ) (flags : List Bool) (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (second upper : Bool) :
    (stageRay (initial lo₁ lo₂ normal K) (midpointStage cutoff lo₁ lo₂ normal K flags h second upper)).direction =
      (normal,upper) := by
  have hb := (midpointStage_birth cutoff lo₁ lo₂ normal K flags h second upper).2.1
  have ha := congrArg ForestRay.direction (acceptedStageTask_aligned cutoff
    (initial lo₁ lo₂ normal K) flags h (midpointStage cutoff lo₁ lo₂ normal K flags h second upper))
  exact ha.symm.trans hb.symm

/-- Every midpoint scan is either a lower half-root with no earlier
edge into it, or has exactly the port prescribed by its incoming
scan as the target of an actual registered edge. -/
theorem midpointStage_arrival_cases (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d)
    (K : ℕ) (flags : List Bool) (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (i : StageScans (initial lo₁ lo₂ normal K)) :
    let s := initial lo₁ lo₂ normal K
    let edge := midpointForestEdge cutoff lo₁ lo₂ normal K flags h
    (∀ a b, edge a b → b.1 ≠ discoveryLabel s i) ∨
      ∃ a, edge a (discoveryLabel s i,(stageRay s i).direction.opposite) := by
  intro s edge
  cases hp : (stageRay s i).parent with
  | some q =>
    let j := stageParentScan s i q hp
    exact Or.inr ⟨(discoveryLabel s j,(stageRay s i).direction),
      Or.inl ⟨i,discoveryLabel s j,(stageParentScan_label s i q hp).symm ▸ hp,rfl,rfl⟩⟩
  | none =>
    have hi := (initial_plan_none_iff s _ i.isLt).mp hp
    have hi' : i.val < 4 := hi
    have hh : ∃ a b, i = midpointStage cutoff lo₁ lo₂ normal K flags h a b := by
      have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases hcases with ho | ho | ho | ho
      · exact ⟨false,false,Fin.ext ho⟩
      · exact ⟨false,true,Fin.ext ho⟩
      · exact ⟨true,false,Fin.ext ho⟩
      · exact ⟨true,true,Fin.ext ho⟩
    obtain ⟨second,upper,rfl⟩ := hh
    cases upper with
    | false => exact Or.inl (midpointLower_has_no_incoming cutoff lo₁ lo₂ normal K flags h second)
    | true =>
      apply Or.inr
      rw [midpointStage_direction]
      exact ⟨_,Or.inr ⟨second,rfl,rfl⟩⟩

/-- On either physical arrival direction, the exact shared local
matching-pair tape reads all the physical outgoing ports. -/
theorem midpointStage_childOut_tape (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (flags : List Bool)
    (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (f : OrderedStageFrame V (initial lo₁ lo₂ normal K))
    (he : f.val.edge = midpointForestEdge cutoff lo₁ lo₂ normal K flags h)
    (rank : StagePort (initial lo₁ lo₂ normal K) ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (source : StageLocalSource (initial lo₁ lo₂ normal K))
    (i : StageScans (initial lo₁ lo₂ normal K)) :
    let s := initial lo₁ lo₂ normal K
    let j := discoveryLabel s i
    let entry := (stageRay s i).direction.opposite
    let tape := fixedStageTrailTape f.val.labels f.val.edge f.val.environment f.val.matching
      f.val.turn f.val.routes f.val.exterior f.val.active rank embed source.1
    stageOutFromTape f.val.edge f.val.matching rank tape (j,entry) = false →
    ∀ v, childOut (f.val.matching j) (fun w => stagePairTapeForFrame rank embed (some f) source (j,w)) entry v =
      stageOutFromTape f.val.edge f.val.matching rank tape (j,v) := by
  intro s j entry tape hin v
  rcases midpointStage_arrival_cases cutoff lo₁ lo₂ normal K flags h i with hroot | ⟨parent,hparent⟩
  · have hr := freshPairCoinTape_rootOut f.val.labels f.val.edge f.val.environment f.val.matching
      f.val.turn f.val.routes f.val.exterior f.val.active rank embed source.1 source.2 (j,entry)
      (by rw [he]; exact hroot)
    have hV := freshPairCoinTape_rootOut f.val.labels f.val.edge f.val.environment f.val.matching
      f.val.turn f.val.routes f.val.exterior f.val.active rank embed source.1 source.2 (j,v)
      (by rw [he]; exact hroot)
    change rootOut (f.val.matching j) (fun w => stagePairTapeForFrame rank embed (some f) source (j,w)) entry = _ at hr
    rw [← rootOut_eq_childOut_of_inward _ _ _ (hr.trans hin)]
    exact hV
  · exact freshPairCoinTape_childOut f.val.labels f.val.edge f.val.environment f.val.matching
      f.val.turn f.val.routes f.val.exterior f.val.active rank f.property embed source.1 source.2
      (parent := parent) (incoming := (j,entry)) (a := (j,v))
      (he.symm ▸ hparent) rfl hin

end LorentzMirror.Affine.Raw
