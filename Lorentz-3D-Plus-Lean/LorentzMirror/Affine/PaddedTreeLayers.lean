import LorentzMirror.Affine.StageForestReadout
import LorentzMirror.Affine.StageWitnessDepth

open scoped unitInterval

open scoped Classical

namespace LorentzMirror.Affine

variable {d N : ℕ}

/-- Recover any truncated subtree from the full independent tape. Its
address is a forward word, and each outgoing wait is the last edge of
that word extended by the indicated port. -/
def tapeTreeAt (z : DecoratedTape d N) (w : List (Port d)) :
    (n : ℕ) → w.length + n ≤ N → IdealDecoratedTree d n
  | 0, h =>
    (z.1 (seedSlotOfWord N w (by omega)), fun v =>
      z.2 (waitSlotOfWord N (w ++ [v]) (by simp) (by simp; omega)))
  | n+1, h =>
    ((z.1 (seedSlotOfWord N w (by omega)), fun v =>
      z.2 (waitSlotOfWord N (w ++ [v]) (by simp) (by simp; omega))),
      fun v => tapeTreeAt z (w ++ [v]) n (by simp; omega))
termination_by structural n => n

theorem tapeTreeAt_seed (z : DecoratedTape d N) (w : List (Port d)) (n : ℕ) (h : w.length+n ≤ N) :
    IdealDecoratedTree.seed n (tapeTreeAt z w n h) = z.1 (seedSlotOfWord N w (by omega)) := by
  cases n <;> rfl

def restrictTape (z : DecoratedTape d (N+1)) (v : Port d) : DecoratedTape d N :=
  (fun a => z.1 (.inr (v,a)),fun a => z.2 (.inr (v,a)))

theorem tapeTreeAt_cons (z : DecoratedTape d (N+1)) (v : Port d)
    (w : List (Port d)) (n : ℕ) (h : w.length+n ≤ N) :
    tapeTreeAt z (v::w) n (by simp only [List.length_cons]; omega) =
      tapeTreeAt (restrictTape z v) w n h := by
  induction n generalizing w with
  | zero => cases w <;> rfl
  | succ n ih =>
    change (tapeTreeAt z (v::w) 0 _,fun u =>
        tapeTreeAt z (v::(w++[u])) n _) =
      (tapeTreeAt (restrictTape z v) w 0 _, fun u =>
        tapeTreeAt (restrictTape z v) (w++[u]) n _)
    exact Prod.ext (by cases w <;> rfl) (funext fun u => ih _ _)

theorem tapeTreeAt_root (z : DecoratedTape d N) :
    tapeTreeAt z [] N (by simp) = decodeDecoratedTape N z := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change (tapeTreeAt z [] 0 _,fun v => tapeTreeAt z [v] N _) =
      ((z.1 (.inl ()),fun v => z.2 (.inl v)),fun v => decodeDecoratedTape N (restrictTape z v))
    exact Prod.ext rfl (funext fun v => (tapeTreeAt_cons z v [] N (by simp)).trans (ih _))

theorem tapeTreeAt_level (z : DecoratedTape d N) (w : List (Port d)) (n k : ℕ)
    (hn : w.length+n ≤ N) (hk : k ≤ n) :
    IdealDecoratedTree.level n k hk (tapeTreeAt z w n hn) =
      IdealDecoratedTree.level k k le_rfl (tapeTreeAt z w k (by omega)) := by
  induction n generalizing w k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (_,fun v => IdealDecoratedTree.level n k _ (tapeTreeAt z (w ++ [v]) n _)) =
        (_,fun v => IdealDecoratedTree.level k k _ (tapeTreeAt z (w ++ [v]) k _))
      exact Prod.ext rfl (funext fun v => ih _ _ _ _)

namespace Raw

variable {s : SearchState d}

noncomputable def stageTreeRoot (i : StageScans s) : Fin s.pending.length :=
  ⟨(stageTreeAddress s i).1,(stageTreeAddress_bounds s i).1⟩

noncomputable def stageTreeWord (i : StageScans s) : List (Port d) := (stageTreeAddress s i).2.reverse

theorem stageTreeWord_follow {i j : StageScans s} {v : Port d}
    (h : StageChildAt s i v j) :
    stageTreeRoot j = stageTreeRoot i ∧ stageTreeWord j = stageTreeWord i ++ [v] := by
  have had := stageTreeAddress_follow s h
  have hr := congrArg Prod.fst had
  exact ⟨Fin.ext hr, by simp [stageTreeWord,had]⟩

def windowTape (z : StageForestTape s N) (j : Fin s.pending.length) : DecoratedTape d N :=
  (fun a => z.1 (j,a),fun a => z.2 (j,.inr a))

noncomputable def tapeStageTree (z : StageForestTape s N) (i : StageScans s) (n : ℕ)
    (h : (stageTreeWord i).length+n ≤ N) : IdealDecoratedTree d n :=
  tapeTreeAt (windowTape z (stageTreeRoot i)) (stageTreeWord i) n h

theorem tapeStageTree_child (z : StageForestTape s N) {i j : StageScans s} {v : Port d}
    (h : StageChildAt s i v j) (n : ℕ) (hn : (stageTreeWord i).length+(n+1) ≤ N) :
    let hj : (stageTreeWord j).length+n ≤ N := by rw [(stageTreeWord_follow h).2]; simp; omega
    (tapeStageTree z i (n+1) hn).2 v = tapeStageTree z j n hj := by
  obtain ⟨hr,hw⟩ := stageTreeWord_follow h
  unfold tapeStageTree
  change tapeTreeAt (windowTape z (stageTreeRoot i)) (stageTreeWord i ++ [v]) n _ =
    tapeTreeAt (windowTape z (stageTreeRoot j)) (stageTreeWord j) n _
  simp only [hr,hw]

theorem tapeStageTree_padded_seed
    (hN : ∀ i : StageScans s, (stageTreeAddress s i).2.length ≤ N)
    (actual : (StageScans s → ℕ) × (StageScans s → PortSeed d)) (unused : StageForestTape s N)
    (i : StageScans s) (n : ℕ) (h : (stageTreeWord i).length+n ≤ N) :
    let z := encodeStageForest N (paddedStageForest N hN actual unused)
    IdealDecoratedTree.seed n (tapeStageTree z i n h) = actual.2 i := by
  intro z
  rw [tapeStageTree,tapeTreeAt_seed]
  exact (paddedStageForest_stage_readout N hN actual unused i).1

theorem tapeStageTree_padded_wait
    (hN : ∀ i : StageScans s, (stageTreeAddress s i).2.length ≤ N)
    (actual : (StageScans s → ℕ) × (StageScans s → PortSeed d)) (unused : StageForestTape s N)
    {i j : StageScans s} {v : Port d} (h : StageChildAt s i v j)
    (h0 : (stageTreeWord i).length+0 ≤ N) :
    let z := encodeStageForest N (paddedStageForest N hN actual unused)
    (tapeStageTree z i 0 h0).2 v = actual.1 j := by
  intro z
  have ⟨hr,hw⟩ := stageTreeWord_follow h
  have hnil : (stageTreeWord j) ≠ [] := by rw [hw]; simp
  have he : stageForestWaitSlot s N (fun t => (hN t).trans (Nat.le_succ N)) j =
      (stageTreeRoot i,.inr (waitSlotOfWord N (stageTreeWord i ++ [v]) (by simp) (by simp; omega))) := by
    change (stageTreeRoot j, if h : stageTreeWord j = [] then Sum.inl ()
      else Sum.inr (waitSlotOfWord N (stageTreeWord j) h _)) = _
    rw [dite_eq_right hnil]
    apply Prod.ext hr
    simp only [hw]
  have hread := (paddedStageForest_stage_readout N hN actual unused j).2
  rw [he] at hread
  exact hread

/-- At a midpoint half-root the finite score layers come from the
same full padded tree that has the independent decorated law. -/
theorem tapeStageTree_root_level (t : DecoratedStageForest s N) (i : StageScans s)
    (hi : (stageRay s i).parent = none) (n k : ℕ)
    (hn : (stageTreeWord i).length+n ≤ N) (hk : k ≤ n) :
    IdealDecoratedTree.level n k hk (tapeStageTree (encodeStageForest N t) i n hn) =
      IdealDecoratedTree.level N k (by omega) (t (stageTreeRoot i)).2 := by
  have hw : stageTreeWord i = [] := by simp [stageTreeWord,stageTreeAddress_root s i hi]
  let z := windowTape (encodeStageForest N t) (stageTreeRoot i)
  have hdec : decodeDecoratedTape N z = (t (stageTreeRoot i)).2 := by
    exact decode_encodeDecoratedTape N (t (stageTreeRoot i)).2
  unfold tapeStageTree
  change IdealDecoratedTree.level n k hk (tapeTreeAt z (stageTreeWord i) n hn) = _
  rw [← hdec,← tapeTreeAt_root z]
  have hleft := tapeTreeAt_level z (stageTreeWord i) n k hn hk
  have hright := tapeTreeAt_level z [] N k (by simp) (by omega : k ≤ N)
  rw [hleft,hright]
  simp only [hw]

theorem tapeStageTree_root_corrector (t : DecoratedStageForest s N) (i : StageScans s)
    (hi : (stageRay s i).parent = none) (p : I) (axis : Fin d) (n k : ℕ)
    (hn : (stageTreeWord i).length+n ≤ N) (hk : k ≤ n+1) (entry : Option (Port d)) :
    idealDecoratedCorrector p axis n k hk entry (tapeStageTree (encodeStageForest N t) i n hn) =
      idealDecoratedCorrector p axis N k (by omega) entry (t (stageTreeRoot i)).2 := by
  unfold idealDecoratedCorrector
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [tapeStageTree_root_level t i hi n j.val hn (by omega)]

end Raw
end LorentzMirror.Affine
