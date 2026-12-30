import LorentzMirror.Affine.OriginalMidpointScore
import LorentzMirror.Affine.DecoratedOrientation

open scoped Classical unitInterval

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

/-- The four half-roots are indexed before any flags or path signs
have been sampled. -/
def midpointRootSlot (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) (second upper : Bool) :
    Fin (initial lo₁ lo₂ normal K).pending.length :=
  ⟨midpointSlot second upper, by cases second <;> cases upper <;> simp [midpointSlot,initial]⟩

theorem midpointStage_parent_none (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d)
    (K : ℕ) (flags : List Bool) (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (second upper : Bool) :
    (stageRay (initial lo₁ lo₂ normal K)
      (midpointStage cutoff lo₁ lo₂ normal K flags h second upper)).parent = none :=
  (initial_plan_none_iff _ _ (midpointStage cutoff lo₁ lo₂ normal K flags h second upper).isLt).mpr
    (midpointRootSlot lo₁ lo₂ normal K second upper).isLt

theorem midpointStage_treeRoot (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d)
    (K : ℕ) (flags : List Bool) (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (second upper : Bool) :
    stageTreeRoot (midpointStage cutoff lo₁ lo₂ normal K flags h second upper) =
      midpointRootSlot lo₁ lo₂ normal K second upper := by
  apply Fin.ext
  change (stageTreeAddress _ _).1 = _
  rw [stageTreeAddress_root _ _ (midpointStage_parent_none cutoff lo₁ lo₂ normal K flags h second upper)]
  rfl

theorem paddedStageForest_wait_at_root {s : SearchState d} (N : ℕ)
    (hN : ∀ i : StageScans s, (stageTreeAddress s i).2.length ≤ N)
    (actual : (StageScans s → ℕ) × (StageScans s → PortSeed d)) (unused : StageForestTape s N)
    (i : StageScans s) (hi : (stageRay s i).parent = none) :
    (paddedStageForest N hN actual unused (stageTreeRoot i)).1 = actual.1 i := by
  have he : stageForestWaitSlot s N (fun j => (hN j).trans (Nat.le_succ N)) i =
      (stageTreeRoot i, .inl ()) := by
    change (stageTreeRoot i, if h : stageTreeWord i = [] then Sum.inl ()
      else Sum.inr (waitSlotOfWord N (stageTreeWord i) h _)) = _
    have hn : stageTreeWord i = [] := by simp [stageTreeWord,stageTreeAddress_root s i hi]
    rw [dite_eq_left hn]
  have h := (paddedStageForest_stage_readout N hN actual unused i).2
  rw [he] at h
  exact h

/-- The lower half-root supplies the direction of the central arrow.
The upper tree's artificial incoming coin is unused. -/
noncomputable def idealFaceMidpointScore (p : I) (axis normal : Fin d) (N k : ℕ) (hk : k ≤ N+1)
    (lower upper : ℕ × IdealDecoratedTree d N) : ℝ :=
  if centralTreeDirection N (normal,true) lower.2 then
    idealDecoratedMidpointScore p axis normal true N k hk lower.1 upper.1 upper.2
  else
    idealDecoratedMidpointScore p axis normal false N k hk upper.1 lower.1 lower.2

end LorentzMirror.Affine.Raw
