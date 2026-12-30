import LorentzMirror.Affine.StageTreeAddresses
import LorentzMirror.Affine.StageExteriorCharge

open scoped Classical

open LorentzMirror.Moments

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

private theorem stageParent_adj (s : SearchState d)
    (edge : StagePort s → StagePort s → Prop) (hchild : ∀ a b, stageChildEdge s a b → edge a b)
    (i : StageScans s) (p : ℕ) (hp : (stageRay s i).parent = some p) :
    (stageSiteGraph edge).Adj (discoveryLabel s (stageParentScan s i p hp)) (discoveryLabel s i) := by
  have hlt := stageParentScan_earlier s i p hp
  refine ⟨fun h => (Nat.ne_of_lt hlt) (congrArg Fin.val (discoveryLabel_injective s h)),
    (stageRay s i).direction, (stageRay s i).direction.opposite, Or.inl (hchild _ _ ?_)⟩
  simpa only [stageParentScan_label s i p hp] using
    (show stageChildEdge s
      (discoveryLabel s (stageParentScan s i p hp),(stageRay s i).direction)
      (discoveryLabel s i,(stageRay s i).direction.opposite) from
        ⟨i,discoveryLabel s (stageParentScan s i p hp),(stageParentScan_label s i p hp).symm ▸ hp,rfl,rfl⟩)

/-- Every scanned vertex has an actual stage walk to its root half.
Its length counts the parent edges in the verified port word. -/
theorem stage_rootWalk (s : SearchState d) (edge : StagePort s → StagePort s → Prop)
    (hchild : ∀ a b, stageChildEdge s a b → edge a b) (i : StageScans s) :
    ∃ j : StageScans s, (stageRay s j).parent = none ∧ j.val = (stageTreeAddress s i).1 ∧
      ∃ w : (stageSiteGraph edge).Walk (discoveryLabel s j) (discoveryLabel s i),
        w.length = (stageTreeAddress s i).2.length := by
  induction hval : i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
    cases hp : (stageRay s i).parent with
    | none =>
      rw [stageTreeAddress_root s i hp]
      exact ⟨i,hp,rfl,SimpleGraph.Walk.nil,rfl⟩
    | some p =>
      let parent := stageParentScan s i p hp
      have hlt : parent.val < n := by rw [← hval]; exact stageParentScan_earlier s i p hp
      obtain ⟨j,hj,hroot,w,hw⟩ := ih parent.val hlt (i := parent) rfl
      rw [stageTreeAddress_child s i p hp]
      let step := stageParent_adj s edge hchild i p hp
      refine ⟨j,hj,hroot,w.concat step,?_⟩
      exact (SimpleGraph.Walk.length_concat w step).trans (congrArg Nat.succ hw)

/-- Two actual stages from the same midpoint half have a certified
interior walk bounded by their two parent-word lengths. -/
theorem stage_sameHalf_walk (s : SearchState d) (edge : StagePort s → StagePort s → Prop)
    (hchild : ∀ a b, stageChildEdge s a b → edge a b)
    (i j : StageScans s) (hroot : (stageTreeAddress s i).1 = (stageTreeAddress s j).1) :
    ∃ w : (stageSiteGraph edge).Walk (discoveryLabel s i) (discoveryLabel s j),
      w.length = (stageTreeAddress s i).2.length + (stageTreeAddress s j).2.length := by
  obtain ⟨a,_,ha,wi,hi⟩ := stage_rootWalk s edge hchild i
  obtain ⟨b,_,hb,wj,hj⟩ := stage_rootWalk s edge hchild j
  have he : a = b := Fin.ext (ha.trans (hroot.trans hb.symm))
  subst b
  exact ⟨wi.reverse.append wj, by rw [SimpleGraph.Walk.length_append,
    SimpleGraph.Walk.length_reverse, hi, hj]⟩

/-- The central registered edge joins the two half-root walks for a
selected same-midpoint witness. Opposite halves cost one additional edge. -/
theorem midpointStage_walk_of_rootSlots (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d)
    (K : ℕ) (flags : List Bool)
    (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (second a b : Bool) (i j : StageScans (initial lo₁ lo₂ normal K))
    (hi : (stageTreeAddress _ i).1 = midpointSlot second a)
    (hj : (stageTreeAddress _ j).1 = midpointSlot second b) :
    let s := initial lo₁ lo₂ normal K
    let edge := midpointForestEdge cutoff lo₁ lo₂ normal K flags h
    ∃ w : (stageSiteGraph edge).Walk (discoveryLabel s i) (discoveryLabel s j),
      w.length ≤ (stageTreeAddress s i).2.length + (stageTreeAddress s j).2.length + 1 := by
  intro s edge
  by_cases hab : a = b
  · obtain ⟨w,hw⟩ := stage_sameHalf_walk s edge (fun _ _ hc => Or.inl hc) i j (hi.trans (by simpa only [← hab] using hj.symm))
    exact ⟨w,hw.le.trans (Nat.le_succ _)⟩
  let root₁ := midpointStage cutoff lo₁ lo₂ normal K flags h second false
  let root₂ := midpointStage cutoff lo₁ lo₂ normal K flags h second true
  have hEdge : (stageSiteGraph edge).Adj (discoveryLabel s root₁) (discoveryLabel s root₂) := by
    refine ⟨?_,(normal,true),(normal,false), Or.inl (Or.inr ⟨second,rfl,rfl⟩)⟩
    intro hEq
    have hv := congrArg Fin.val (discoveryLabel_injective s hEq)
    change midpointSlot second false = midpointSlot second true at hv
    cases second <;> simp [midpointSlot] at hv
  obtain ⟨r,_,hr,wi,hwi⟩ := stage_rootWalk s edge (fun _ _ hc => Or.inl hc) i
  obtain ⟨t,_,ht,wj,hwj⟩ := stage_rootWalk s edge (fun _ _ hc => Or.inl hc) j
  cases a <;> cases b
  · contradiction
  · have hr' : r = root₁ := Fin.ext (hr.trans hi)
    have ht' : t = root₂ := Fin.ext (ht.trans hj)
    subst r
    subst t
    exact ⟨(wi.reverse.concat hEdge).append wj, by
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
        SimpleGraph.Walk.length_reverse, hwi, hwj]; omega⟩
  · have hr' : r = root₂ := Fin.ext (hr.trans hi)
    have ht' : t = root₁ := Fin.ext (ht.trans hj)
    subst r
    subst t
    exact ⟨(wi.reverse.concat hEdge.symm).append wj, by
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
        SimpleGraph.Walk.length_reverse, hwi, hwj]; omega⟩
  · contradiction

end LorentzMirror.Affine.Raw
