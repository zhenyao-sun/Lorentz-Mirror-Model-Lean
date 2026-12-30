import LorentzMirror.Affine.StageTreeChildren
import LorentzMirror.Affine.MatchedMidpointScore

open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine.Raw

open Moments DirectedNetwork Affine.CutVolume

variable {d : ℕ}

noncomputable def stageSceneSeed {s : SearchState d} (edge : StagePort s → StagePort s → Prop)
    (m : Fin s.idealSize → Matching d) (rank : StagePort s ↪ ℕ) (tape : StagePort s → Bool)
    (i : StageScans s) : PortSeed d :=
  (m (discoveryLabel s i), fun v => stageOutFromTape edge m rank tape (discoveryLabel s i,v))

/-- Read the existing decorated ideal tree from the fixed stage tape.
The branch function refers to the registered child stage and no physical
score or field occurs in the recursion. -/
noncomputable def stageDecoratedTree {s : SearchState d} (edge : StagePort s → StagePort s → Prop)
    (m : Fin s.idealSize → Matching d) (rank : StagePort s ↪ ℕ) (tape : StagePort s → Bool)
    (wait : StageScans s → ℕ) : (n : ℕ) → StageScans s → IdealDecoratedTree d n
  | 0, i => (stageSceneSeed edge m rank tape i, fun v => wait (stageChildChoice s i v))
  | n+1, i =>
    ((stageSceneSeed edge m rank tape i, fun v => wait (stageChildChoice s i v)),
      fun v => stageDecoratedTree edge m rank tape wait n (stageChildChoice s i v))

variable (V : CutVolume d) (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (hs : s.discoveries.Nodup) (h : CompleteFlags cutoff s flags)
    (hfit : transcriptErased cutoff s flags ⊆ V.sites)
    (η : Site d → Bool × Matching d) (retained : Finset (Site d))
    (hretain : transcriptErased cutoff s flags ⊆ retained)

local notation "C" => transcriptErased cutoff s flags
local notation "F" => stagePortEquiv V cutoff s flags hs h hfit
set_option quotPrecheck false in
local notation "M" => (fun x => (η x).2)

variable (hactive : ∀ a : registeredPorts V (transcriptErased cutoff s flags),
    V.Active (fun x => (η x).2) (.inl a.val))
    (axis : Fin d)

noncomputable def stageRetainedVertex (i : StageScans s) : V.Interior M retained := by
  let q : StagePort s := (discoveryLabel s i,(axis,true))
  let a := F q
  let j := coreJumpAt (ω := M) retained a.val (hretain a.property) (hactive a)
  exact ⟨a.val.1,⟨j,rfl⟩⟩

theorem stageRetainedVertex_site (i : StageScans s) :
    (stageRetainedVertex V cutoff s flags hs h hfit η retained hretain hactive axis i).val.val =
      (acceptedStageTask cutoff s flags h i).site :=
  acceptedStageTask_site cutoff s flags h i

theorem stageRetainedVertex_active (i : StageScans s) (v : Port d) :
    V.Active M (.inl ((stageRetainedVertex V cutoff s flags hs h hfit η retained hretain hactive axis i).val,v)) :=
  hactive (F (discoveryLabel s i,v))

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
local notation "B" => fixedStageTrailTape (stagePortEquiv V cutoff s flags hs h hfit) edge
  (fun x => (η x).2) m hturn hcert hreport hactive rank embed ambient
set_option quotPrecheck false in
local notation "S" => V.signsOfCoins (fun x => (η x).2) (fun q => ambient (.inl (embed q.val.val.val)))
local notation "X" => stageRetainedVertex V cutoff s flags hs h hfit η retained hretain hactive axis
local notation "A" => stageRetainedVertex_active V cutoff s flags hs h hfit η retained hretain hactive axis
set_option quotPrecheck false in
local notation "nodeSeed" => stageSceneSeed edge m rank (fixedStageTrailTape
  (stagePortEquiv V cutoff s flags hs h hfit) edge (fun x => (η x).2) m hturn hcert hreport hactive rank embed ambient)

theorem stageSceneSeed_out (i : StageScans s) (v : Port d) :
    (nodeSeed i).2 v =
      physicalPortOut V M retained S (X i).val (hretain (F (discoveryLabel s i,v)).property) (A i) v :=
  stageOutFromTape_eq_physical F edge M m hturn hcert hreport hactive rank embed ambient _

include hretain hactive axis in
theorem staged_child_arrival_inward (i j : StageScans s) (v : Port d) (p : I)
    (t : RayTask d) (ht : PhysicalTranscriptChild V η retained S axis (p : ℝ) t)
    (ha : t.anchor = (X i).val.val) (hv : t.direction = v) (hb : t.site = (X j).val.val)
    (hout : (nodeSeed i).2 v = true) :
    (nodeSeed j).2 v.opposite = false := by
  let O := V.orientationFromSigns M retained S
  let e₁ := coreJumpAt (ω := M) retained ((X i).val,v)
    (hretain (F (discoveryLabel s i,v)).property) (A i v)
  let e₂ := coreJumpAt (ω := M) retained ((X j).val,v.opposite)
    (hretain (F (discoveryLabel s j,v.opposite)).property) (A j v.opposite)
  have hforward : O.forward e₁ = true := (stageSceneSeed_out V cutoff s flags hs h hfit η retained
    hretain hactive axis edge m hturn hcert hreport rank embed ambient i v).symm.trans hout
  suffices O.forward e₂ = false from
    (stageSceneSeed_out V cutoff s flags hs h hfit η retained hretain hactive axis edge m hturn
      hcert hreport rank embed ambient j v.opposite).trans this
  obtain ⟨a,b,ha₁,ha₂,hb₁,hb₂,e,_,he⟩ := ht
  have he₁ : a = ((X i).val,v) := Prod.ext (Subtype.ext (ha₁.trans ha)) (ha₂.trans hv)
  have he₂ : b = ((X j).val,v.opposite) := Prod.ext (Subtype.ext (hb₁.trans hb)) (hb₂.trans (congrArg Port.opposite hv))
  rcases he with ⟨hl,hr,_⟩ | ⟨hl,hr,_⟩
  · have ht₂ : V.reverseJump M retained e.val = e₂ := Subtype.ext (Subtype.ext (hr.trans (congrArg Sum.inl he₂)))
    rw [← ht₂, O.reverse_forward, e.property]
    rfl
  · have ht₁ : V.reverseJump M retained e.val = e₁ := Subtype.ext (Subtype.ext (hr.trans (congrArg Sum.inl he₁)))
    rw [← ht₁, O.reverse_forward, e.property] at hforward
    contradiction

/-- The entire outgoing decorated score tree below an arriving scan is
matched recursively. The stage depth bounds the requested score depth,
and the same fixed coin tape is used in every recursive call. -/
theorem stageDecoratedTree_matched
    (K : ℕ) (hdepth : ∀ t ∈ s.pending, t.depth = K)
    (p : I) (wait : StageScans s → ℕ)
    (hwait : ∀ i, (stageRay s i).depth < K →
      (acceptedStageTask cutoff s flags h i).distance = wait i + 1)
    (hscans : ∀ i, (stageRay s i).depth < K →
      PhysicalTranscriptChild V η retained S axis (p : ℝ) (acceptedStageTask cutoff s flags h i))
    (hm : ∀ j, m j = M (forestSite cutoff s flags j))
    (n : ℕ) (i : StageScans s) (hn : n + 1 ≤ (stageRay s i).depth)
    (hin : (nodeSeed i).2 (stageRay s i).direction.opposite = false) :
    let G := V.directed M retained (V.orientationFromSigns M retained S)
    MatchedDecorated G (increment V M retained S axis (p : ℝ)) p axis n (X i)
      (some (stageRay s i).direction) (stageDecoratedTree edge m rank B wait n i) := by
  dsimp only
  have hsel (i : StageScans s) (hi : (nodeSeed i).2 (stageRay s i).direction.opposite = false)
      (v : Port d) :
      v ∈ sceneOutPorts (some (stageRay s i).direction) (nodeSeed i) ↔
        physicalPortOut V M retained S (X i).val (hretain (F (discoveryLabel s i,v)).property) (A i) v = true := by
    have he : nodeSeed i = (M (X i).val.val,
        physicalPortOut V M retained S (X i).val
          (hretain (F (discoveryLabel s i,((stageRay s i).direction))).property) (A i)) := by
      apply Prod.ext
      · exact hm (discoveryLabel s i)
      · funext u
        exact stageSceneSeed_out V cutoff s flags hs h hfit η retained hretain hactive axis
          edge m hturn hcert hreport rank embed ambient i u
    have hin' : (nodeSeed i).2 = _ := congrArg Prod.snd he
    rw [hin'] at hi
    rw [he]
    change v ∈ forwardPorts _ _ ↔ _
    simp only [forwardPorts, Finset.mem_filter, Finset.mem_univ, true_and]
    let hx := hretain (F (discoveryLabel s i,(stageRay s i).direction)).property
    have hArr := physicalPortOut_arrival V M retained S (X i).val hx (A i)
      (stageRay s i).direction hi
    exact iff_of_eq (congrArg (fun f : Port d → Bool => f v = true) hArr)
  have hchild (i : StageScans s) (hi : 0 < (stageRay s i).depth)
      (hin : (nodeSeed i).2 (stageRay s i).direction.opposite = false)
      (v : ↥(sceneOutPorts (some (stageRay s i).direction) (nodeSeed i))) :
      let j := stageChildChoice s i v.val
      StageChildAt s i v.val j ∧ (stageRay s j).depth < K ∧ (nodeSeed i).2 v.val = true := by
    intro j
    have hout := (hsel i hin v.val).mp v.property
    have hout' := (stageSceneSeed_out V cutoff s flags hs h hfit η retained hretain hactive
      axis edge m hturn hcert hreport rank embed ambient i v.val).trans hout
    have hv : v.val ≠ (stageRay s i).direction.opposite := by
      intro he
      rw [he, hin] at hout'
      contradiction
    have hc := stageChildChoice_spec s i v.val (stageChildAt_exists cutoff s flags K hdepth hs h i hi v.val hv)
    have hle := (initial_plan_atDepth K s hdepth (stageRay s i) (List.get_mem _ _)).1
    have hd := hc.2.2
    change (stageRay s j).depth + 1 = (stageRay s i).depth at hd
    exact ⟨hc, by omega, hout'⟩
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
    refine matchedDecorated_last_of_scans V η retained S axis p (X i)
      (hretain (F (discoveryLabel s i,(axis,true))).property) (A i) _
      (stageDecoratedTree edge m rank B wait 0 i) (hsel i hin) ?_
    intro v
    let j := stageChildChoice s i v.val
    obtain ⟨hc,hj,_⟩ := hchild i (by omega) hin v
    obtain ⟨ha,hv,_⟩ := hdata i j v.val hc
    exact ⟨_, hscans j hj,ha,hv,hwait j hj⟩
  | succ n ih =>
    refine matchedDecorated_succ_of_scans V η retained S axis p n (X i)
      (hretain (F (discoveryLabel s i,(axis,true))).property) (A i) _
      (stageDecoratedTree edge m rank B wait (n+1) i) (hsel i hin) ?_
    intro v
    let j := stageChildChoice s i v.val
    obtain ⟨hc,hj,hout⟩ := hchild i (by omega) hin v
    obtain ⟨ha,hv,hb⟩ := hdata i j v.val hc
    have hv' : (stageRay s j).direction = v.val := hc.2.1
    have hnext := staged_child_arrival_inward V cutoff s flags hs h hfit η retained hretain
      hactive axis edge m hturn hcert hreport rank embed ambient i j v.val p _ (hscans j hj) ha hv hb hout
    have hdep := hc.2.2
    change (stageRay s j).depth + 1 = (stageRay s i).depth at hdep
    have hcase := ih j (by omega) (hv'.symm ▸ hnext)
    rw [hv'] at hcase
    exact ⟨_, X j,hscans j hj,ha,hv,hwait j hj,hb,hcase⟩

/-- A certified central crossing can read its full recursively matched
head score directly from the shared stage tape. Both windows can use the
same tape, with the arriving incidence setting the local direction. -/
theorem stageDecorated_midpoint_score
    (K : ℕ) (hdepth : ∀ t ∈ s.pending, t.depth = K)
    (p : I) (wait : StageScans s → ℕ)
    (hwait : ∀ i, (stageRay s i).depth < K →
      (acceptedStageTask cutoff s flags h i).distance = wait i + 1)
    (hscans : ∀ i, (stageRay s i).depth < K →
      PhysicalTranscriptChild V η retained S axis (p : ℝ) (acceptedStageTask cutoff s flags h i))
    (hm : ∀ j, m j = M (forestSite cutoff s flags j))
    (i : StageScans s) (n k : ℕ) (hn : n + 1 ≤ (stageRay s i).depth) (hk : k ≤ n+1)
    (mid : Site d) (normal : Fin d) (b : Bool) (l r : ℕ)
    (hdir : (stageRay s i).direction = (normal,b))
    (z : Crossing V M retained (V.orientationFromSigns M retained S))
    (left : V.PortAt) (hl : left.1.val = midpointRay mid normal (!b) l)
    (hr : (X i).val.val = midpointRay mid normal b r)
    (htail : z.1.val.val.val.val = .inl left)
    (hhead : (V.reverseJump M retained z.1.val.val).val.val = .inl ((X i).val,(normal,!b)))
    (hSign : crossingSign V M retained (V.orientationFromSigns M retained S) z = if b then 1 else -1) :
    let O := V.orientationFromSigns M retained S
    let G := V.directed M retained O
    let a := increment V M retained S axis (p : ℝ)
    bondScore V M retained O (G.fluxWeight a (trial G a k)) (positiveBond V M retained O z) =
      idealDecoratedMidpointScore p axis normal b n k hk l r (stageDecoratedTree edge m rank B wait n i) := by
  intro O G a
  let right : V.PortAt := ((X i).val,(normal,!b))
  have hin : (nodeSeed i).2 (stageRay s i).direction.opposite = false := by
    rw [hdir, stageSceneSeed_out V cutoff s flags hs h hfit η retained hretain hactive axis
      edge m hturn hcert hreport rank embed ambient]
    let jump := coreJumpAt (ω := M) retained right
      (hretain (F (discoveryLabel s i,(normal,!b))).property) (A i (normal,!b))
    have he : V.reverseJump M retained z.1.val.val = jump := Subtype.ext (Subtype.ext hhead)
    change O.forward jump = false
    rw [← he,O.reverse_forward,z.1.val.property]
    rfl
  have hmatch := stageDecoratedTree_matched V cutoff s flags hs h hfit η retained hretain hactive
    axis edge m hturn hcert hreport rank embed ambient K hdepth p wait hwait hscans hm n i hn hin
  rw [hdir] at hmatch
  exact bondScore_matched_midpoint V M retained S p axis mid normal l r b z left right (X i)
    hl hr htail hhead rfl hSign n k hk _ hmatch

end LorentzMirror.Affine.Raw
