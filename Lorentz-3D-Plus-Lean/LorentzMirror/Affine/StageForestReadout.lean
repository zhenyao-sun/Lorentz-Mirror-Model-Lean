import LorentzMirror.Affine.ActualMidpointForest

open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ} {s : SearchState d}

def decoratedRootSlot (d : ℕ) : (n : ℕ) → DecoratedSeedSlot d n
  | 0 => ()
  | _+1 => .inl ()

theorem decodeDecoratedTape_seed (n : ℕ) (z : DecoratedTape d n) :
    IdealDecoratedTree.seed n (decodeDecoratedTape n z) = z.1 (decoratedRootSlot d n) := by
  cases n <;> rfl

theorem stageForestSeedSlot_root (s : SearchState d) (n : ℕ)
    (hN : ∀ i : StageScans s, (stageTreeAddress s i).2.length ≤ n)
    (i : StageScans s) (hi : (stageRay s i).parent = none) :
    stageForestSeedSlot s n hN i =
      (⟨i.val, (initial_plan_none_iff s i.val i.isLt).mp hi⟩, decoratedRootSlot d n) := by
  have ha := stageTreeAddress_root s i hi
  apply Prod.ext
  · exact Fin.ext (congrArg Prod.fst ha)
  · change seedSlotOfWord n (stageTreeAddress s i).2.reverse _ = decoratedRootSlot d n
    apply seedSlotWord_injective n
    rw [seedSlotWord_ofWord,ha]
    cases n <;> rfl

theorem paddedStageForest_seed_at_root (n : ℕ)
    (hN : ∀ i : StageScans s, (stageTreeAddress s i).2.length ≤ n)
    (draw : (StageScans s → ℕ) × (StageScans s → PortSeed d)) (unused : StageForestTape s n)
    (i : StageScans s) (hi : (stageRay s i).parent = none) :
    IdealDecoratedTree.seed n
      ((paddedStageForest n hN draw unused ⟨i.val,(initial_plan_none_iff s i.val i.isLt).mp hi⟩).2) =
      draw.2 i := by
  unfold paddedStageForest decodeStageForest
  rw [decodeDecoratedTape_seed]
  change padStageField (stageForestSeedSlot s n hN) (draw.2,unused.1)
    (⟨i.val,(initial_plan_none_iff s i.val i.isLt).mp hi⟩, decoratedRootSlot d n) = _
  rw [← stageForestSeedSlot_root s n hN i hi]
  exact padStageField_at _ _ i

/-- At every occupied full-tree slot, including an internal node, the
padding preserves the actual shared matching-pair seed and scan wait. -/
theorem paddedStageForest_stage_readout (n : ℕ)
    (hN : ∀ i : StageScans s, (stageTreeAddress s i).2.length ≤ n)
    (actual : (StageScans s → ℕ) × (StageScans s → PortSeed d)) (unused : StageForestTape s n)
    (i : StageScans s) :
    let tape := encodeStageForest n (paddedStageForest n hN actual unused)
    tape.1 (stageForestSeedSlot s n hN i) = actual.2 i ∧
      tape.2 (stageForestWaitSlot s n (fun j => (hN j).trans (Nat.le_succ n)) i) = actual.1 i := by
  dsimp only
  unfold paddedStageForest
  rw [encode_decodeStageForest]
  exact ⟨padStageField_at _ _ i,padStageField_at _ _ i⟩

/-- Child readout follows the indicated port in the same tree,
whereas each missing port still has its own padding slots. -/
theorem stageTreeAddress_follow (s : SearchState d) {i j : StageScans s} {v : Port d}
    (h : StageChildAt s i v j) :
    stageTreeAddress s j = ((stageTreeAddress s i).1,v :: (stageTreeAddress s i).2) := by
  have hp : stageParentScan s j (discoveryLabel s i).val h.1 = i := by
    apply discoveryLabel_injective s
    apply Fin.ext
    exact stageParentScan_label s j _ h.1
  rw [stageTreeAddress_child s j _ h.1, hp, h.2.1]

theorem midpointLower_has_no_incoming (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ)
    (flags : List Bool) (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (second : Bool) :
    let s := initial lo₁ lo₂ normal K
    let i := midpointStage cutoff lo₁ lo₂ normal K flags h second false
    ∀ a b, midpointForestEdge cutoff lo₁ lo₂ normal K flags h a b → b.1 ≠ discoveryLabel s i := by
  intro s i a b hb he
  rcases hb with hb | hb
  · obtain ⟨j,k,hp,_,rfl⟩ := hb
    have hij := discoveryLabel_injective s he
    subst j
    have hp' : (stageRay s i).parent = none := (initial_plan_none_iff s i.val i.isLt).mpr
      (show midpointSlot second false < s.pending.length by
        cases second <;> simp [s,initial,midpointSlot])
    rw [hp'] at hp
    contradiction
  · obtain ⟨other,_,rfl⟩ := hb
    have hh := congrArg Fin.val (discoveryLabel_injective s he)
    change midpointSlot other true = midpointSlot second false at hh
    cases other <;> cases second <;> simp [midpointSlot] at hh

/-- The direction used by the padded forest at its lower half-root is
the exact root-pair orientation from the successful finite stage frame. -/
theorem midpointPadded_direction (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d)
    (K n : ℕ) (flags : List Bool)
    (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (f : OrderedStageFrame V (initial lo₁ lo₂ normal K))
    (he : f.val.edge = midpointForestEdge cutoff lo₁ lo₂ normal K flags h)
    (rank : StagePort (initial lo₁ lo₂ normal K) ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (source : StageLocalSource (initial lo₁ lo₂ normal K))
    (unused : StageForestTape (initial lo₁ lo₂ normal K) n)
    (wait : StageScans (initial lo₁ lo₂ normal K) → ℕ)
    (hN : ∀ i : StageScans (initial lo₁ lo₂ normal K),
      (stageTreeAddress (initial lo₁ lo₂ normal K) i).2.length ≤ n)
    (second : Bool) :
    let s := initial lo₁ lo₂ normal K
    let i := midpointStage cutoff lo₁ lo₂ normal K flags h second false
    let draw := (wait, fun j : StageScans s => (f.val.matching (discoveryLabel s j),
      fun v => stagePairTapeForFrame rank embed (some f) source (discoveryLabel s j,v)))
    let j : Fin s.pending.length := ⟨midpointSlot second false,
      by cases second <;> simp [s,initial,midpointSlot]⟩
    centralTreeDirection n (normal,true) ((paddedStageForest n hN draw unused j).2) =
      (V.orientationFromSigns f.val.environment f.val.window
        (V.signsOfCoins f.val.environment (fun q => source.1 (.inl (embed q.val.val.val))))).forward
          (stageJump f.val.labels f.val.environment f.val.active (discoveryLabel s i,(normal,true))) := by
  intro s i draw j
  have hi : (stageRay s i).parent = none := (initial_plan_none_iff s i.val i.isLt).mpr j.isLt
  have hj : j = ⟨i.val,(initial_plan_none_iff s i.val i.isLt).mp hi⟩ := rfl
  unfold centralTreeDirection
  rw [hj,paddedStageForest_seed_at_root n hN draw unused i hi]
  let a : StagePort s := (discoveryLabel s i,(normal,true))
  have hroot : ∀ b c, f.val.edge b c → c.1 ≠ a.1 := by
    rw [he]
    exact midpointLower_has_no_incoming cutoff lo₁ lo₂ normal K flags h second
  rw [← stageOutFromTape_eq_physical f.val.labels f.val.edge f.val.environment f.val.matching
    f.val.turn f.val.routes f.val.exterior f.val.active rank embed source.1 a]
  exact freshPairCoinTape_rootOut f.val.labels f.val.edge f.val.environment f.val.matching f.val.turn
    f.val.routes f.val.exterior f.val.active rank embed source.1 source.2 a hroot

end LorentzMirror.Affine.Raw
