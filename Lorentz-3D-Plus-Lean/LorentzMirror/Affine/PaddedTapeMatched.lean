import LorentzMirror.Affine.PaddedTreeLayers
import LorentzMirror.Affine.StageDecoratedScores

open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine.Raw

open Moments DirectedNetwork Affine.CutVolume

variable {d : ℕ}
variable (V : CutVolume d) (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (hs : s.discoveries.Nodup) (h : CompleteFlags cutoff s flags)
    (hfit : transcriptErased cutoff s flags ⊆ V.sites)
    (η : Site d → Bool × Matching d) (retained : Finset (Site d))
    (hretain : transcriptErased cutoff s flags ⊆ retained)
variable (hactive : ∀ a : registeredPorts V (transcriptErased cutoff s flags),
    V.Active (fun x => (η x).2) (.inl a.val)) (axis : Fin d)

local notation "F" => stagePortEquiv V cutoff s flags hs h hfit
set_option quotPrecheck false in
local notation "M" => (fun x => (η x).2)
local notation "X" => stageRetainedVertex V cutoff s flags hs h hfit η retained hretain hactive axis
local notation "A" => stageRetainedVertex_active V cutoff s flags hs h hfit η retained hretain hactive axis

variable (edge : StagePort s → StagePort s → Prop) (m : Fin s.idealSize → Matching d)
    (hturn : ∀ a, stagePortEquiv V cutoff s flags hs h hfit (stageTurn m a) =
      registeredTurn V (fun x => (η x).2) (transcriptErased cutoff s flags)
        (stagePortEquiv V cutoff s flags hs h hfit a))
    (hcert : ∀ a b, edge a b → ErasedRoute V (fun x => (η x).2) (transcriptErased cutoff s flags)
      (stagePortEquiv V cutoff s flags hs h hfit a).val (stagePortEquiv V cutoff s flags hs h hfit b).val)
    (hreport : selectedExteriorPorts V (fun x => (η x).2) (transcriptErased cutoff s flags)
      (fun x y => ¬ stageRegistration (stagePortEquiv V cutoff s flags hs h hfit) edge x y) = none)
    (rank : StagePort s ↪ ℕ) (embed : V.Dart ↪ ℕ) (ambient : (ℕ ⊕ StagePort s) → Bool)

set_option quotPrecheck false in
local notation "S" => V.signsOfCoins (fun x => (η x).2) (fun q => ambient (.inl (embed q.val.val.val)))
set_option quotPrecheck false in
local notation "B" => fixedStageTrailTape (stagePortEquiv V cutoff s flags hs h hfit) edge
  (fun x => (η x).2) m hturn hcert hreport hactive rank embed ambient
set_option quotPrecheck false in
local notation "O" => stageOutFromTape edge m rank (fixedStageTrailTape
  (stagePortEquiv V cutoff s flags hs h hfit) edge (fun x => (η x).2) m hturn hcert hreport hactive rank embed ambient)

/-- Padding leaves the entire physically observed outgoing layer
matched. The recursion uses occupied child addresses; no step reads
a branch behind the inward port. -/
theorem paddedTapeStage_matched (K N : ℕ) (hdepth : ∀ t ∈ s.pending, t.depth = K)
    (hN : ∀ i : StageScans s, (stageTreeAddress s i).2.length ≤ N)
    (hDepthN : ∀ i : StageScans s, (stageTreeWord i).length + (stageRay s i).depth ≤ N+1)
    (p : I) (actual : (StageScans s → ℕ) × (StageScans s → PortSeed d)) (unused : StageForestTape s N)
    (hwait : ∀ i, (stageRay s i).depth < K →
      (acceptedStageTask cutoff s flags h i).distance = actual.1 i + 1)
    (hscans : ∀ i, (stageRay s i).depth < K →
      PhysicalTranscriptChild V η retained S axis (p : ℝ) (acceptedStageTask cutoff s flags h i))
    (hports : ∀ i : StageScans s, O (discoveryLabel s i,(stageRay s i).direction.opposite) = false →
      ∀ v, childOut (actual.2 i).1 (actual.2 i).2 (stageRay s i).direction.opposite v =
        O (discoveryLabel s i,v))
    (n : ℕ) (i : StageScans s) (hn : n+1 ≤ (stageRay s i).depth)
    (hin : O (discoveryLabel s i,(stageRay s i).direction.opposite) = false) :
    let z := encodeStageForest N (paddedStageForest N hN actual unused)
    let G := V.directed M retained (V.orientationFromSigns M retained S)
    let hn' : (stageTreeWord i).length+n ≤ N := by have := hDepthN i; omega
    MatchedDecorated G (increment V M retained S axis (p : ℝ)) p axis n (X i)
      (some (stageRay s i).direction) (tapeStageTree z i n hn') := by
  intro z G
  have hread (i : StageScans s) (v : Port d) :
      O (discoveryLabel s i,v) =
        physicalPortOut V M retained S (X i).val (hretain (F (discoveryLabel s i,v)).property) (A i) v :=
    stageSceneSeed_out V cutoff s flags hs h hfit η retained hretain hactive axis
      edge m hturn hcert hreport rank embed ambient i v
  have hports' (i : StageScans s) (hi : O (discoveryLabel s i,(stageRay s i).direction.opposite) = false)
      (v : Port d) :
      v ∈ sceneOutPorts (some (stageRay s i).direction) (actual.2 i) ↔
        physicalPortOut V M retained S (X i).val (hretain (F (discoveryLabel s i,v)).property) (A i) v = true := by
    simp only [sceneOutPorts,forwardPorts,Finset.mem_filter,Finset.mem_univ,true_and,
      hports i hi v,hread i v]
  have hchild (i : StageScans s) (hi : 0 < (stageRay s i).depth)
      (hin : O (discoveryLabel s i,(stageRay s i).direction.opposite) = false)
      (v : Port d) (hv : v ∈ sceneOutPorts (some (stageRay s i).direction) (actual.2 i)) :
      let j := stageChildChoice s i v
      StageChildAt s i v j ∧ (stageRay s j).depth < K ∧ O (discoveryLabel s i,v) = true := by
    intro j
    have hout := (hread i v).trans ((hports' i hin v).mp hv)
    have hvne : v ≠ (stageRay s i).direction.opposite := by
      intro he
      rw [he,hin] at hout
      contradiction
    have hc := stageChildChoice_spec s i v (stageChildAt_exists cutoff s flags K hdepth hs h i hi v hvne)
    have hle := (initial_plan_atDepth K s hdepth (stageRay s i) (List.get_mem _ _)).1
    have hd : (stageRay s j).depth + 1 = (stageRay s i).depth := hc.2.2
    exact ⟨hc,by omega,hout⟩
  have hdata (i j : StageScans s) (v : Port d) (hc : StageChildAt s i v j) :
      let t := acceptedStageTask cutoff s flags h j
      t.anchor = (X i).val.val ∧ t.direction = v ∧ t.site = (X j).val.val := by
    intro t
    obtain ⟨ha,hv,_,_⟩ := stageParent_ports V cutoff s flags hs h hfit j.val
      ((List.Forall₂.length_eq (completed_initial_linked cutoff flags s h).alignment).symm ▸ j.isLt)
      j.isLt (discoveryLabel s i) hc.1
    exact ⟨ha.symm,hv.symm.trans hc.2.1,
      (stageRetainedVertex_site V cutoff s flags hs h hfit η retained hretain hactive axis j).symm⟩
  induction n generalizing i with
  | zero =>
    intro hn'
    let T := tapeStageTree z i 0 hn'
    have hSeed : T.1 = actual.2 i := tapeStageTree_padded_seed hN actual unused i 0 hn'
    refine matchedDecorated_last_of_scans V η retained S axis p (X i)
      (hretain (F (discoveryLabel s i,(axis,true))).property) (A i) _ T
      (by rw [hSeed]; exact hports' i hin) ?_
    intro v
    let j := stageChildChoice s i v.val
    obtain ⟨hc,hj,_⟩ := hchild i (by omega) hin v.val (hSeed ▸ v.property)
    obtain ⟨ha,hv,_⟩ := hdata i j v.val hc
    have hw := tapeStageTree_padded_wait hN actual unused hc hn'
    exact ⟨_, hscans j hj,ha,hv,(hwait j hj).trans (congrArg (·+1) hw.symm)⟩
  | succ n ih =>
    intro hn'
    let T := tapeStageTree z i (n+1) hn'
    have hSeed : T.1.1 = actual.2 i := tapeStageTree_padded_seed hN actual unused i (n+1) hn'
    refine matchedDecorated_succ_of_scans V η retained S axis p n (X i)
      (hretain (F (discoveryLabel s i,(axis,true))).property) (A i) _ T
      (by rw [hSeed]; exact hports' i hin) ?_
    intro v
    let j := stageChildChoice s i v.val
    obtain ⟨hc,hj,hout⟩ := hchild i (by omega) hin v.val (hSeed ▸ v.property)
    obtain ⟨ha,hv,hb⟩ := hdata i j v.val hc
    have hv' := hc.2.1
    have hnext := staged_child_arrival_inward V cutoff s flags hs h hfit η retained hretain hactive
      axis edge m hturn hcert hreport rank embed ambient i j v.val p _ (hscans j hj) ha hv hb hout
    have hdep : (stageRay s j).depth + 1 = (stageRay s i).depth := hc.2.2
    have hw := tapeStageTree_padded_wait hN actual unused hc (by omega)
    have hcase := ih j (by omega) (hv'.symm ▸ hnext)
    rw [hv'] at hcase
    have ht := tapeStageTree_child z hc n hn'
    refine ⟨_,X j,hscans j hj,ha,hv,(hwait j hj).trans (congrArg (·+1) hw.symm),hb,?_⟩
    rw [ht]
    exact hcase

end LorentzMirror.Affine.Raw
