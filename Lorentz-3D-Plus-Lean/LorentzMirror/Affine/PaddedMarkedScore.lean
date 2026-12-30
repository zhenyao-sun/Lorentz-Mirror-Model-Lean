import LorentzMirror.Affine.ActualMarkedForest
import LorentzMirror.Affine.PaddedTapeMatched
import LorentzMirror.Affine.FinitePathLocality

open scoped Classical unitInterval

namespace LorentzMirror.Affine.Raw

open Moments DirectedNetwork Affine.CutVolume

noncomputable section

variable {d : ℕ} {s : SearchState d}

private theorem paddedRoot_wait (N : ℕ)
    (hN : ∀ j : StageScans s, (stageTreeAddress s j).2.length ≤ N)
    (actual : (StageScans s → ℕ) × (StageScans s → PortSeed d)) (unused : StageForestTape s N)
    (i : StageScans s) (hi : (stageRay s i).parent = none) :
    (paddedStageForest N hN actual unused (stageTreeRoot i)).1 = actual.1 i := by
  have hs : stageForestWaitSlot s N (fun j => (hN j).trans (Nat.le_succ N)) i =
      (stageTreeRoot i,Sum.inl ()) := by
    change (stageTreeRoot i, if h : stageTreeWord i = [] then Sum.inl ()
      else Sum.inr (waitSlotOfWord N (stageTreeWord i) h _)) = _
    have hw : stageTreeWord i = [] := by simp [stageTreeWord,stageTreeAddress_root s i hi]
    rw [dite_eq_left hw]
  have h := (paddedStageForest_stage_readout N hN actual unused i).2
  rw [hs] at h
  exact h

private theorem idealCorrector_congr_layers (p : I) (axis : Fin d) {m n k : ℕ}
    (hm : k ≤ m+1) (hn : k ≤ n+1) (entry : Option (Port d))
    (t : IdealDecoratedTree d m) (u : IdealDecoratedTree d n)
    (h : ∀ j : Fin k, IdealDecoratedTree.level m j.val (by omega) t =
      IdealDecoratedTree.level n j.val (by omega) u) :
    idealDecoratedCorrector p axis m k hm entry t =
      idealDecoratedCorrector p axis n k hn entry u := by
  unfold idealDecoratedCorrector
  apply Finset.sum_congr rfl
  intro j _
  simp only [h j]

/-- The physically observed layers of the marked-root score are
exactly the corresponding layers of the full padded tree. -/
theorem paddedMarkedScore_original
    (V : CutVolume d) (cutoff : ℕ) (root : Site d) (K : ℕ) (flags : List Bool)
    (h : CompleteFlags cutoff (initialMarked root K) flags)
    (hfit : transcriptErased cutoff (initialMarked root K) flags ⊆ V.sites)
    (η : Site d → Bool × Matching d) (retained : Finset (Site d))
    (hretain : transcriptErased cutoff (initialMarked root K) flags ⊆ retained)
    (hactive : ∀ a : registeredPorts V (transcriptErased cutoff (initialMarked root K) flags),
      V.Active (fun x => (η x).2) (.inl a.val))
    (axis : Fin d) (p : I)
    (f : OrderedStageFrame V (initialMarked root K))
    (he : f.val.edge = markedStageEdge root K)
    (hl : ∀ a, (f.val.labels a).val = (stagePortEquiv V cutoff (initialMarked root K) flags
      (by simp [initialMarked]) h hfit a).val)
    (hs : V.scatter f.val.environment = V.scatter (fun x => (η x).2))
    (rank : StagePort (initialMarked root K) ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (source : StageLocalSource (initialMarked root K))
    (wait : StageScans (initialMarked root K) → ℕ)
    (unused : StageForestTape (initialMarked root K) K)
    (fallback : StageScans (initialMarked root K))
    (hwait : ∀ i, (acceptedStageTask cutoff (initialMarked root K) flags h i).distance = wait i + 1)
    (n : ℕ) (hn : n+1 ≤ K) (k : ℕ) (hk : k ≤ n+1) :
    let Q := initialMarked root K
    let C := transcriptErased cutoff Q flags
    let E := stagePortEquiv V cutoff Q flags (by simp [Q,initialMarked]) h hfit
    let ω := fun x => (η x).2
    let S := V.signsOfCoins ω (fun q => source.1 (.inl (embed q.val.val.val)))
    let m := f.val.matching
    let edge := markedStageEdge root K
    let coin := stagePairTapeForFrame rank embed (some f) source
    let actual := (wait,fun j : StageScans Q => (m (discoveryLabel Q j),fun v => coin (discoveryLabel Q j,v)))
    let t := decodeMarkedForest root K K ((m (markedRootLabel root K),fun v => coin (markedRootLabel root K,v)),
      paddedStageForest K (markedStage_address_length_le root K) actual unused)
    let G := V.directed ω retained (V.orientationFromSigns ω retained S)
    (∀ a, E (stageTurn m a) = registeredTurn V ω C (E a)) →
    (∀ a b, edge a b → ErasedRoute V ω C (E a).val (E b).val) →
    selectedExteriorPorts V ω C (fun a b => ¬stageRegistration E edge a b) = none →
    (∀ i, PhysicalTranscriptChild V η retained S axis (p : ℝ) (acceptedStageTask cutoff Q flags h i)) →
    ∀ (x : V.Interior ω retained), x.val.val = root →
      bulkTrialAt V ω retained S axis (p : ℝ) k x.val = idealDecoratedEnergy p axis K k (by omega) t ∧
      remaining G (increment V ω retained S axis (p : ℝ)) k x =
        (d : ℝ) * idealRootScore p axis k (IdealDecoratedTree.level (K+1) k (by omega) t) := by
  intro Q C E ω S m edge coin actual t G ht hc hr hscans x hx
  let hN := markedStage_address_length_le root K
  let forest := paddedStageForest K hN actual unused
  let z := encodeStageForest K forest
  let tape := fixedStageTrailTape E edge ω m ht hc hr hactive rank embed source.1
  let tapeF := fixedStageTrailTape f.val.labels f.val.edge f.val.environment f.val.matching
    f.val.turn f.val.routes f.val.exterior f.val.active rank embed source.1
  let j := fun v => markedRootChildChoice root K v fallback
  have hj (v) : MarkedRootChildAt root K v (j v) := markedRootChildChoice_spec cutoff root K flags h v fallback
  have hroot (v) : stageTreeRoot (j v) = (markedRootPortSlots root K).symm v :=
    Fin.ext (congrArg Prod.fst (markedRootChildChoice_address cutoff root K flags h v fallback))
  have hdepth (r) (hy : r ∈ Q.pending) : r.depth = K := (initialMarked_task_data root K hy).2.2
  have hdep (i : StageScans Q) : (stageTreeWord i).length + (stageRay Q i).depth = K := by
    simpa [stageTreeWord] using stageTreeAddress_length_depth Q K hdepth i
  have hdj (v) : (stageRay Q (j v)).depth = K :=
    (markedRootChildAt_task cutoff root K flags h v (j v) (hj v)).2.2
  have hlen (v) : (stageTreeWord (j v)).length+n ≤ K := by have := hdep (j v); rw [hdj] at this; omega
  let u : IdealDecoratedTree d (n+1) := (t.1,fun v => tapeStageTree z (j v) n (hlen v))
  have hsame (a : StagePort Q) : stageOutFromTape f.val.edge f.val.matching rank tapeF a =
      stageOutFromTape edge m rank tape a := by
    rw [stageOutFromTape_eq_physical,stageOutFromTape_eq_physical]
    exact V.ambientForward_eq_of_scatter_eq hs (fun a => source.1 (.inl (embed a))) _ _
      (congrArg Sum.inl (hl a))
  have hmatched : MatchedDecorated G (increment V ω retained S axis (p : ℝ)) p axis (n+1) x none u := by
    refine markedStage_match_root V cutoff root K flags h hfit η retained hretain hactive axis m rank embed source.1
      ht hc hr p fallback hscans n x hx u ?_ ?_ ?_
    · intro v
      exact (markedFrame_rootOut_tape V root K f he rank embed source v).trans (hsame _)
    · intro v
      change _ = (forest ((markedRootPortSlots root K).symm v)).1 + 1
      rw [← hroot v,paddedRoot_wait K hN actual unused (j v) (hj v).1]
      exact hwait _
    · intro v i hin
      have hports (i' : StageScans Q)
          (hy : stageOutFromTape edge m rank tape (discoveryLabel Q i',(stageRay Q i').direction.opposite) = false)
          (v' : Port d) :
          childOut (actual.2 i').1 (actual.2 i').2 (stageRay Q i').direction.opposite v' =
            stageOutFromTape edge m rank tape (discoveryLabel Q i',v') :=
        (markedFrame_childOut_tape V root K f he rank embed source i' ((hsame _).trans hy) v').trans (hsame _)
      exact paddedTapeStage_matched V cutoff Q flags (by simp [Q,initialMarked]) h hfit η retained hretain hactive
        axis edge m ht hc hr rank embed source.1 K K hdepth hN
        (fun i' => (hdep i').le.trans (Nat.le_succ K)) p actual unused (fun i' _ => hwait i')
        (fun i' _ => hscans i') hports n (j v) (by rw [hdj]; exact hn) hin
  have hchild (v : Port d) (l : ℕ) (hl' : l ≤ n) :
      IdealDecoratedTree.level n l hl' (u.2 v) = IdealDecoratedTree.level K l (by omega) (t.2 v) := by
    have hy := tapeStageTree_root_level forest (j v) (hj v).1 n l (hlen v) hl'
    rw [hroot v] at hy
    exact hy
  have hlevels (l : ℕ) (hl' : l ≤ n+1) :
      IdealDecoratedTree.level (n+1) l hl' u = IdealDecoratedTree.level (K+1) l (by omega) t := by
    cases l with
    | zero => rfl
    | succ l =>
      exact Prod.ext rfl (funext fun v => hchild v l (by omega))
  have hEnergy : idealDecoratedEnergy p axis n k hk u = idealDecoratedEnergy p axis K k (by omega) t := by
    unfold idealDecoratedEnergy
    apply Finset.sum_congr rfl
    intro v _
    rw [idealCorrector_congr_layers p axis hk (by omega) (some v) _ _ (fun l => hchild v l.val (by omega)),
      idealCorrector_congr_layers p axis (by omega : k ≤ n+1+1) (by omega) none _ _ (fun l => hlevels l.val (by omega))]
    rfl
  obtain ⟨henergy,hres⟩ := bulkTrialAt_eq_decorated V η retained S axis p n k hk x u hmatched
  exact ⟨henergy.trans hEnergy,hres.trans (congrArg (fun a => (d : ℝ) * idealRootScore p axis k a) (hlevels k hk))⟩

end
end LorentzMirror.Affine.Raw
