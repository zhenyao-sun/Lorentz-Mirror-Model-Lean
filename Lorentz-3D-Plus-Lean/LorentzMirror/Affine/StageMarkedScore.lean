import LorentzMirror.Affine.StageDecoratedScores

open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine.Raw

open Moments DirectedNetwork Affine.CutVolume

variable {d : ℕ}

def markedRootLabel (root : Site d) (K : ℕ) : Fin (initialMarked root K).idealSize :=
  ⟨0, by simp [SearchState.idealSize,initialMarked]⟩

/-- Read the marked-root tree from the same fixed tape as the descendant
trees, using the full set of initial port scans. -/
noncomputable def markedStageDecorated (root : Site d) (K : ℕ)
    (m : Fin (initialMarked root K).idealSize → Matching d) (rank : StagePort (initialMarked root K) ↪ ℕ)
    (tape : StagePort (initialMarked root K) → Bool) (wait : StageScans (initialMarked root K) → ℕ)
    (fallback : StageScans (initialMarked root K)) (n : ℕ) : IdealDecoratedTree d (n+1) :=
  let edge := markedStageEdge root K
  let i := markedRootLabel root K
  (((m i,fun v => stageOutFromTape edge m rank tape (i,v)), fun v => wait (markedRootChildChoice root K v fallback)),
    fun v => stageDecoratedTree edge m rank tape wait n (markedRootChildChoice root K v fallback))

variable (V : CutVolume d) (cutoff : ℕ) (root : Site d) (K : ℕ) (flags : List Bool)
    (h : CompleteFlags cutoff (initialMarked root K) flags)
    (hfit : transcriptErased cutoff (initialMarked root K) flags ⊆ V.sites)
    (η : Site d → Bool × Matching d) (retained : Finset (Site d))
    (hretain : transcriptErased cutoff (initialMarked root K) flags ⊆ retained)
    (hactive : ∀ a : registeredPorts V (transcriptErased cutoff (initialMarked root K) flags),
      V.Active (fun x => (η x).2) (.inl a.val))
    (axis : Fin d)
    (m : Fin (initialMarked root K).idealSize → Matching d)
    (rank : StagePort (initialMarked root K) ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (ambient : (ℕ ⊕ StagePort (initialMarked root K)) → Bool)

local notation "Q" => initialMarked root K
set_option quotPrecheck false in
local notation "F" => stagePortEquiv V cutoff (initialMarked root K) flags (by simp [initialMarked]) h hfit
local notation "C" => transcriptErased cutoff (initialMarked root K) flags
set_option quotPrecheck false in
local notation "M" => (fun x => (η x).2)
set_option quotPrecheck false in
local notation "S" => V.signsOfCoins (fun x => (η x).2) (fun q => ambient (.inl (embed q.val.val.val)))

include hretain in
set_option maxHeartbeats 1000000 in
/-- Attach matched subtrees to the registered departures at the tagged root. -/
theorem markedStage_match_root
    (hturn : ∀ a, F (stageTurn m a) = registeredTurn V M C (F a))
    (hcert : ∀ a b, markedStageEdge root K a b → ErasedRoute V M C (F a).val (F b).val)
    (hreport : selectedExteriorPorts V M C (fun x y => ¬ stageRegistration F (markedStageEdge root K) x y) = none)
    (p : I) (fallback : StageScans Q)
    (hscans : ∀ i, PhysicalTranscriptChild V η retained S axis (p : ℝ) (acceptedStageTask cutoff Q flags h i))
    (n : ℕ) (x : V.Interior M retained) (hx : x.val.val = root)
    (tree : IdealDecoratedTree d (n+1)) :
    let tape := fixedStageTrailTape F (markedStageEdge root K) M m hturn hcert hreport hactive rank embed ambient
    let G := V.directed M retained (V.orientationFromSigns M retained S)
    (∀ v, rootOut tree.1.1.1 tree.1.1.2 v =
      stageOutFromTape (markedStageEdge root K) m rank tape (markedRootLabel root K,v)) →
    (∀ v, (acceptedStageTask cutoff Q flags h (markedRootChildChoice root K v fallback)).distance = tree.1.2 v + 1) →
    (∀ v, let j := markedRootChildChoice root K v fallback
      stageOutFromTape (markedStageEdge root K) m rank tape (discoveryLabel Q j,(stageRay Q j).direction.opposite) = false →
      MatchedDecorated G (increment V M retained S axis (p : ℝ)) p axis n
        (stageRetainedVertex V cutoff Q flags (by simp [initialMarked]) h hfit η retained hretain hactive axis j)
        (some (stageRay Q j).direction) (tree.2 v)) →
    MatchedDecorated G (increment V M retained S axis (p : ℝ)) p axis (n+1) x none tree := by
  intro tape G hroot hwait hchild
  let edge := markedStageEdge root K
  let i₀ := markedRootLabel root K
  let rootSeed : PortSeed d := (m i₀,fun v => stageOutFromTape edge m rank tape (i₀,v))
  let vertex := stageRetainedVertex V cutoff Q flags (by simp [initialMarked]) h hfit η retained hretain hactive axis
  let active := stageRetainedVertex_active V cutoff Q flags (by simp [initialMarked]) h hfit η retained hretain hactive axis
  have hs0 : forestSite cutoff Q flags i₀ = root := by
    simp [i₀,markedRootLabel,forestSite,replay_discoveries_eq_acceptedRays,initialMarked]
  have hport (v : Port d) : (F (i₀,v)).val = (x.val,v) :=
    Prod.ext (Subtype.ext (hs0.trans hx.symm)) rfl
  have hxCore : x.val.val ∈ retained := by rw [hx, ← hs0]; exact hretain (F (i₀,(axis,true))).property
  have hxa (v : Port d) : V.Active M (.inl (x.val,v)) := by rw [← hport]; exact hactive (F (i₀,v))
  have hsRoot (v : Port d) : rootSeed.2 v = physicalPortOut V M retained S x.val hxCore hxa v := by
    have he := stageOutFromTape_eq_physical F edge M m hturn hcert hreport hactive rank embed ambient (i₀,v)
    have he' : rootSeed.2 v =
        (V.orientationFromSigns M C S).forward (stageJump F M hactive (i₀,v)) := he
    refine he'.trans ?_
    have hd : (stageJump F M hactive (i₀,v)).val =
        (coreJumpAt (ω := M) retained (x.val,v) hxCore (hxa v)).val :=
      Subtype.ext (congrArg (fun a : V.PortAt => (Sum.inl a : V.Dart)) (hport v))
    exact congrArg ((S).forward ∘ V.pathEntry M) hd
  have hsel (v : Port d) : v ∈ sceneOutPorts none tree.1.1 ↔
      physicalPortOut V M retained S x.val hxCore hxa v = true := by
    change v ∈ rootPorts _ ↔ _
    simp only [rootPorts, Finset.mem_filter, Finset.mem_univ,true_and,hroot v]
    rw [← hsRoot v]
  refine matchedDecorated_succ_of_scans V η retained S axis p n x hxCore hxa none
    tree hsel ?_
  intro v
  let j := markedRootChildChoice root K v.val fallback
  have hj := markedRootChildChoice_spec cutoff root K flags h v.val fallback
  obtain ⟨hta,htv,hK⟩ := markedRootChildAt_task cutoff root K flags h v.val j hj
  let t := acceptedStageTask cutoff Q flags h j
  have ht := hscans j
  have hsite : t.site = (vertex j).val.val :=
    (stageRetainedVertex_site V cutoff Q flags (by simp [initialMarked]) h hfit η retained hretain hactive axis j).symm
  have hout := (hsel v.val).mp v.property
  have hIn : (stageSceneSeed edge m rank tape j).2 (stageRay Q j).direction.opposite = false := by
    rw [hj.2]
    let O := V.orientationFromSigns M retained S
    let e₁ := coreJumpAt (ω := M) retained (x.val,v.val) hxCore (hxa v.val)
    let e₂ := coreJumpAt (ω := M) retained ((vertex j).val,v.val.opposite)
      (hretain (F (discoveryLabel Q j,v.val.opposite)).property) (active j v.val.opposite)
    have ho : O.forward e₁ = true := hout
    have he := stageSceneSeed_out V cutoff Q flags (by simp [initialMarked]) h hfit η retained hretain hactive
      axis edge m hturn hcert hreport rank embed ambient j v.val.opposite
    have he' : (stageSceneSeed edge m rank tape j).2 v.val.opposite =
        physicalPortOut V M retained S (vertex j).val
          (hretain (F (discoveryLabel Q j,v.val.opposite)).property) (active j) v.val.opposite := he
    rw [he']
    change O.forward e₂ = false
    obtain ⟨a,b,ha,ha',hb,hb',e,_,he⟩ := ht
    have ha'': a = (x.val,v.val) := Prod.ext (Subtype.ext (ha.trans (hta.trans hx.symm))) (ha'.trans htv)
    have hb'': b = ((vertex j).val,v.val.opposite) :=
      Prod.ext (Subtype.ext (hb.trans hsite)) (hb'.trans (congrArg Port.opposite htv))
    rcases he with ⟨hl,hr,_⟩ | ⟨hl,hr,_⟩
    · have hh : V.reverseJump M retained e.val = e₂ := Subtype.ext (Subtype.ext (hr.trans (congrArg Sum.inl hb'')))
      rw [← hh, O.reverse_forward, e.property]
      rfl
    · have hh : V.reverseJump M retained e.val = e₁ := Subtype.ext (Subtype.ext (hr.trans (congrArg Sum.inl ha'')))
      rw [← hh, O.reverse_forward, e.property] at ho
      contradiction
  have hmatched := hchild v.val hIn
  rw [hj.2] at hmatched
  exact ⟨t, vertex j, ht, hta.trans hx.symm, htv, hwait v.val, hsite, hmatched⟩

include hretain in
set_option maxHeartbeats 1000000 in
/-- Both the marked-root level and every selected descendant level are
matched at their true stage depth. The root is not treated as an
arriving scan and reads all the appropriate outgoing pairs. -/
theorem markedStageDecorated_matched
    (hturn : ∀ a, F (stageTurn m a) = registeredTurn V M C (F a))
    (hcert : ∀ a b, markedStageEdge root K a b → ErasedRoute V M C (F a).val (F b).val)
    (hreport : selectedExteriorPorts V M C (fun x y => ¬ stageRegistration F (markedStageEdge root K) x y) = none)
    (p : I) (wait : StageScans Q → ℕ) (fallback : StageScans Q)
    (hwait : ∀ i, (acceptedStageTask cutoff Q flags h i).distance = wait i + 1)
    (hscans : ∀ i, PhysicalTranscriptChild V η retained S axis (p : ℝ) (acceptedStageTask cutoff Q flags h i))
    (hm : ∀ j, m j = M (forestSite cutoff Q flags j))
    (n : ℕ) (hn : n + 1 ≤ K) (x : V.Interior M retained) (hx : x.val.val = root) :
    let tape := fixedStageTrailTape F (markedStageEdge root K) M m hturn hcert hreport hactive rank embed ambient
    let G := V.directed M retained (V.orientationFromSigns M retained S)
    MatchedDecorated G (increment V M retained S axis (p : ℝ)) p axis (n+1) x none
      (markedStageDecorated root K m rank tape wait fallback n) := by
  intro tape G
  let edge := markedStageEdge root K
  let i := markedRootLabel root K
  let seed := (m i,fun v => stageOutFromTape edge m rank tape (i,v))
  have hop (v : Port d) : seed.2 (seed.1 v) = !seed.2 v := by
    change stageOutFromTape edge m rank tape (stageTurn m (i,v)) =
      !stageOutFromTape edge m rank tape (i,v)
    rw [stageOutFromTape_eq_physical,stageOutFromTape_eq_physical]
    exact stageTurn_forward_not F M m hturn hactive S (i,v)
  refine markedStage_match_root V cutoff root K flags h hfit η retained hretain hactive axis m rank embed ambient
    hturn hcert hreport p fallback hscans n x hx _ ?_ (fun v => hwait _) ?_
  · intro v
    change rootOut seed.1 seed.2 v = seed.2 v
    exact congrFun (rootOut_of_mateSigns _ _ hop) v
  · intro v j hIn
    have hr (t) (ht : t ∈ (Q).pending) : t.depth = K := (initialMarked_task_data root K ht).2.2
    have hK := (markedRootChildAt_task cutoff root K flags h v j
      (markedRootChildChoice_spec cutoff root K flags h v fallback)).2.2
    exact stageDecoratedTree_matched V cutoff Q flags (by simp [initialMarked]) h hfit η retained hretain
      hactive axis edge m hturn hcert hreport rank embed ambient K hr p wait (fun j _ => hwait j)
      (fun j _ => hscans j) hm n j (hK.symm ▸ hn) hIn

include hretain in
set_option maxHeartbeats 1000000 in
/-- The actual marked-root trial energy and residual are the existing
decorated observables of the same coupled tree at each admissible cutoff. -/
theorem markedStageDecorated_scores
    (hturn : ∀ a, F (stageTurn m a) = registeredTurn V M C (F a))
    (hcert : ∀ a b, markedStageEdge root K a b → ErasedRoute V M C (F a).val (F b).val)
    (hreport : selectedExteriorPorts V M C (fun x y => ¬ stageRegistration F (markedStageEdge root K) x y) = none)
    (p : I) (wait : StageScans Q → ℕ) (fallback : StageScans Q)
    (hwait : ∀ i, (acceptedStageTask cutoff Q flags h i).distance = wait i + 1)
    (hscans : ∀ i, PhysicalTranscriptChild V η retained S axis (p : ℝ) (acceptedStageTask cutoff Q flags h i))
    (hm : ∀ j, m j = M (forestSite cutoff Q flags j))
    (n : ℕ) (hn : n + 1 ≤ K) (x : V.Interior M retained) (hx : x.val.val = root)
    (k : ℕ) (hk : k ≤ n+1) :
    let tape := fixedStageTrailTape F (markedStageEdge root K) M m hturn hcert hreport hactive rank embed ambient
    let t := markedStageDecorated root K m rank tape wait fallback n
    let G := V.directed M retained (V.orientationFromSigns M retained S)
    bulkTrialAt V M retained S axis (p : ℝ) k x.val = idealDecoratedEnergy p axis n k hk t ∧
    remaining G (increment V M retained S axis (p : ℝ)) k x = (d : ℝ) *
      idealRootScore p axis k (IdealDecoratedTree.level (n+1) k hk t) := by
  intro tape t G
  exact bulkTrialAt_eq_decorated V η retained S axis p n k hk x t
    (markedStageDecorated_matched V cutoff root K flags h hfit η retained hretain hactive axis m rank embed ambient
      hturn hcert hreport p wait fallback hwait hscans hm n hn x hx)

end LorentzMirror.Affine.Raw
