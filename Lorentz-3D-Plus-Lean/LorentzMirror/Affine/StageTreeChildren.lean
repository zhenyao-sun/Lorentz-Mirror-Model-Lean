import LorentzMirror.Affine.StageScorePorts
import LorentzMirror.Affine.FixedStageTrailTape

open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

/-- The exact child in the deterministic stage plan, including the
parent name, outgoing port and residual search depth. -/
def StageChildAt (s : SearchState d) (i : StageScans s) (v : Port d) (j : StageScans s) : Prop :=
  (stageRay s j).parent = some (discoveryLabel s i).val ∧
    (stageRay s j).direction = v ∧ (stageRay s j).depth + 1 = (stageRay s i).depth

theorem acceptedStageTask_index (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (h : CompleteFlags cutoff s flags) (t : RayTask d) (ht : AcceptedRay cutoff s flags t) :
    ∃ i : StageScans s, acceptedStageTask cutoff s flags h i = t := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem ((mem_acceptedRays_iff _ _ _ _).mpr ht)
  have hl := List.Forall₂.length_eq (completed_initial_linked cutoff flags s h).alignment
  exact ⟨⟨i, hl ▸ hi⟩, he⟩

/-- Every nonincoming port of an internal stage has its child at the
correct depth. The child's stored parent is identified by injectivity
of the discovery labels, not by comparing geometric distances. -/
theorem stageChildAt_exists (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (K : ℕ) (hdepth : ∀ t ∈ s.pending, t.depth = K)
    (hs : s.discoveries.Nodup) (h : CompleteFlags cutoff s flags)
    (i : StageScans s) (hi : 0 < (stageRay s i).depth) (v : Port d)
    (hv : v ≠ (stageRay s i).direction.opposite) :
    ∃ j : StageScans s, StageChildAt s i v j := by
  let parent := acceptedStageTask cutoff s flags h i
  have ha := acceptedStageTask_aligned cutoff s flags h i
  have hd : parent.depth = (stageRay s i).depth := congrArg ForestRay.depth ha
  have hv' : parent.direction = (stageRay s i).direction := congrArg ForestRay.direction ha
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  obtain ⟨t,ht,hta,htv,htn⟩ := acceptedRay_nonparent_ports cutoff s flags h.1 h.2 parent
    (acceptedStageTask_accepted cutoff s flags h i) n (hd.trans hn) v (by rwa [hv'])
  obtain ⟨j,hj⟩ := acceptedStageTask_index cutoff s flags h t ht
  have hja := acceptedStageTask_aligned cutoff s flags h j
  have hdir : t.direction = (stageRay s j).direction := hj ▸ congrArg ForestRay.direction hja
  have hdep : t.depth = (stageRay s j).depth := hj ▸ congrArg ForestRay.depth hja
  have hpd := initial_plan_atDepth K s hdepth (stageRay s i) (List.get_mem _ _)
  have hjd := initial_plan_atDepth K s hdepth (stageRay s j) (List.get_mem _ _)
  have hex : ∃ p, (stageRay s j).parent = some p := by
    cases hp : (stageRay s j).parent with
    | none =>
      have hh := hjd.2.mp hp
      have hh' := hpd.1
      omega
    | some p => exact ⟨p,rfl⟩
  obtain ⟨p,hp⟩ := hex
  have hl := completed_initial_linked cutoff flags s h
  have hj' : j.val < (acceptedRays cutoff s flags).length := (List.Forall₂.length_eq hl.alignment).symm ▸ j.isLt
  obtain ⟨hpbound,hpanchor⟩ := hl.parent_at j.val hj' j.isLt p hp
  let pi : Fin s.idealSize := ⟨p, hpbound.trans (Nat.add_lt_add_left j.isLt _)⟩
  have ha' : forestSite cutoff s flags pi = t.anchor := by
    unfold forestSite
    rw [replay_discoveries_eq_acceptedRays]
    change ((s.discoveries ++ (acceptedRays cutoff s flags).map RayTask.site)[p]?).getD 0 = t.anchor
    rw [hpanchor]
    exact congrArg RayTask.anchor hj
  have hparent : pi = discoveryLabel s i := forestSite_injective cutoff s flags hs h
    (ha'.trans (hta.trans (acceptedStageTask_site cutoff s flags h i).symm))
  exact ⟨j,by simpa only [← hparent] using hp,hdir.symm.trans htv,by omega⟩

noncomputable def stageChildChoice (s : SearchState d) (i : StageScans s) (v : Port d) : StageScans s :=
  if h : ∃ j, StageChildAt s i v j then h.choose else i

theorem stageChildChoice_spec (s : SearchState d) (i : StageScans s) (v : Port d)
    (h : ∃ j, StageChildAt s i v j) : StageChildAt s i v (stageChildChoice s i v) := by
  rw [stageChildChoice,dite_eq_left h]
  exact h.choose_spec

def MarkedRootChildAt (root : Site d) (K : ℕ) (v : Port d)
    (i : StageScans (initialMarked root K)) : Prop :=
  (stageRay (initialMarked root K) i).parent = none ∧
    (stageRay (initialMarked root K) i).direction = v

noncomputable def markedRootChildChoice (root : Site d) (K : ℕ) (v : Port d)
    (fallback : StageScans (initialMarked root K)) : StageScans (initialMarked root K) :=
  if h : ∃ i, MarkedRootChildAt root K v i then h.choose else fallback

theorem markedRootChildAt_exists (cutoff : ℕ) (root : Site d) (K : ℕ) (flags : List Bool)
    (h : CompleteFlags cutoff (initialMarked root K) flags) (v : Port d) :
    ∃ i, MarkedRootChildAt root K v i := by
  obtain ⟨t,ht,_,hv,hK⟩ := markedRoot_port_accepted cutoff root K flags h.1 h.2 v
  obtain ⟨i,hi⟩ := acceptedStageTask_index cutoff (initialMarked root K) flags h t ht
  have ha := acceptedStageTask_aligned cutoff _ flags h i
  have hdr := congrArg ForestRay.depth ha
  have hDir := congrArg ForestRay.direction ha
  change (acceptedStageTask cutoff _ flags h i).depth = _ at hdr
  change (acceptedStageTask cutoff _ flags h i).direction = _ at hDir
  rw [hi] at hdr hDir
  have hdepth (t) (ht : t ∈ (initialMarked root K).pending) : t.depth = K :=
    (initialMarked_task_data root K ht).2.2
  have hplan := initial_plan_atDepth K _ hdepth (stageRay (initialMarked root K) i) (List.get_mem _ _)
  exact ⟨i, hplan.2.mpr (hdr.symm.trans hK), hDir.symm.trans hv⟩

theorem markedRootChildChoice_spec (cutoff : ℕ) (root : Site d) (K : ℕ) (flags : List Bool)
    (h : CompleteFlags cutoff (initialMarked root K) flags) (v : Port d)
    (fallback : StageScans (initialMarked root K)) :
    MarkedRootChildAt root K v (markedRootChildChoice root K v fallback) := by
  have he := markedRootChildAt_exists cutoff root K flags h v
  rw [markedRootChildChoice, dite_eq_left he]
  exact he.choose_spec

theorem markedRootChildAt_task (cutoff : ℕ) (root : Site d) (K : ℕ) (flags : List Bool)
    (h : CompleteFlags cutoff (initialMarked root K) flags) (v : Port d)
    (i : StageScans (initialMarked root K)) (hi : MarkedRootChildAt root K v i) :
    let t := acceptedStageTask cutoff (initialMarked root K) flags h i
    t.anchor = root ∧ t.direction = v ∧ (stageRay (initialMarked root K) i).depth = K := by
  intro t
  let s := initialMarked root K
  have hslot : i.val < s.pending.length := (initial_plan_none_iff s i.val i.isLt).mp hi.1
  have htask := completed_initial_task_at cutoff s flags h i.val hslot
    ((List.Forall₂.length_eq (completed_initial_linked cutoff flags s h).alignment).symm ▸ i.isLt)
  obtain ⟨hroot,_,hK⟩ := initialMarked_task_data root K (List.getElem_mem hslot)
  have ha := acceptedStageTask_aligned cutoff s flags h i
  exact ⟨htask.1.symm.trans hroot,
    (congrArg ForestRay.direction ha).trans hi.2,
    (congrArg ForestRay.depth ha).symm.trans (htask.2.2.symm.trans hK)⟩

end LorentzMirror.Affine.Raw
