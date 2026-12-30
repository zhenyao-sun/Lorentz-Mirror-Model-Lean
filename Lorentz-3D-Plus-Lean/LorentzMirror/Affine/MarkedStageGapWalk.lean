import LorentzMirror.Affine.CommonMarkGapGraph
import LorentzMirror.Affine.MarkedRootExploration

open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

/-- A booked one-step-out scan gives exactly one edge of the common
first-mark gap graph. The same proof covers the known root's children
and all later discoveries. -/
theorem AcceptedChildScan.markGap
    {V : CutVolume d} {cutoff : ℕ} {s : SearchState d} {flags : List Bool} {t : RayTask d}
    (W : AcceptedChildScan V cutoff s flags t) (field : Site d → Bool)
    (hr : PhysicalReport (query cutoff s) field flags)
    (hm : ∀ x ∈ transcriptErased cutoff s flags, field x = true) :
    MarkGap field t.anchor t.site t.direction := by
  have ha : W.born.anchor = t.anchor := by
    simpa only [RayTask.advanceBy] using congrArg RayTask.anchor W.hit_eq
  have hv : W.born.direction = t.direction := by
    simpa only [RayTask.advanceBy] using congrArg RayTask.direction W.hit_eq
  have hd : t.distance = W.blanks+1 := by
    simpa [RayTask.advanceBy,W.born_distance,Nat.add_comm] using
      (congrArg RayTask.distance W.hit_eq).symm
  refine ⟨hm _ (ha ▸ W.anchor_erased),hm _ W.hit_erased,t.distance,by omega,rfl,?_⟩
  intro i hi hj
  have hq := child_query_at_offset cutoff s W.base W.born W.queue W.pending_eq
    W.born_distance (i-1) (by have := W.time_lt; omega)
  rw [show 1+(i-1) = i by omega,ha,hv] at hq
  exact hq ▸ flag_at_blank_offset W.report_eq (by omega : i-1 < W.blanks) hr

/-- Stage adjacency of the tagged-root report is always adjacency in
the common physical gap graph, before retaining or deleting any mark. -/
noncomputable def markedStageGapHom
    (V : CutVolume d) (cutoff : ℕ) (root : Site d) (K : ℕ) (hc : 1 < cutoff)
    (flags : List Bool) (field : Site d → Bool) (hroot : field root = true)
    (hr : PhysicalReport (query cutoff (initialMarked root K)) field flags)
    (hintact : Intact V (transcriptFootprint cutoff (initialMarked root K) flags))
    (h : CompleteFlags cutoff (initialMarked root K) flags)
    (hfit : transcriptErased cutoff (initialMarked root K) flags ⊆ V.sites)
    (v : Port d) : stageSiteGraph (markedStageEdge root K) →g markGapGraph V field := by
  let s := initialMarked root K
  let E := stagePortEquiv V cutoff s flags (by simp [s,initialMarked]) h hfit
  have hm (x : Site d) (hx : x ∈ transcriptErased cutoff s flags) : field x = true :=
    physical_report_discoveries_marked cutoff s field flags
      (by simpa [s,initialMarked] using hroot) hr x (List.mem_toFinset.mp hx)
  have edge (a b : StagePort s) (he : markedStageEdge root K a b) :
      MarkGap field (E a).val.1.val (E b).val.1.val a.2 := by
    have ht : ∃ t, AcceptedRay cutoff s flags t ∧ t.depth ≤ K ∧
        (E a).val.1.val = t.anchor ∧ (E a).val.2 = t.direction ∧
        (E b).val.1.val = t.site ∧ (E b).val.2 = t.direction.opposite := by
      rcases he with he | he
      · have hdepth t (ht : t ∈ s.pending) := (initialMarked_task_data root K ht).2.2
        obtain ⟨t,ht,hd,ha⟩ := (stageChildEdge_iff_accepted V cutoff s K flags hdepth
          (by simp [s,initialMarked]) h hfit a b).mp he
        exact ⟨t,ht,hd.le,ha⟩
      · obtain ⟨t,ht,hd,ha⟩ := markedRootStageEdge_task V cutoff root K flags h hfit a b he
        exact ⟨t,ht,hd.le,ha⟩
    obtain ⟨t,ht,_,ha,hv',hb,_⟩ := ht
    obtain ⟨W⟩ := markedRoot_scan V cutoff root K hc flags t hintact ht
    exact ha.symm ▸ hb.symm ▸ hv'.symm ▸ W.markGap field hr hm
  refine ⟨fun j => (E (j,v)).val.1,?_⟩
  rintro x y ⟨_,u,q,he | he⟩
  · exact ⟨u,edge (x,u) (y,q) he⟩
  · exact ⟨q.opposite,(edge (y,q) (x,u) he).reverse⟩

/-- Every booked vertex of the marked-root report is within at most
K+1 first-mark gaps of the original marked root. -/
theorem markedStage_gapWalk (V : CutVolume d) (cutoff : ℕ) (root : VolumeSite V)
    (K : ℕ) (hc : 1 < cutoff) (flags : List Bool) (field : Site d → Bool)
    (hroot : field root.val = true)
    (hr : PhysicalReport (query cutoff (initialMarked root.val K)) field flags)
    (hintact : Intact V (transcriptFootprint cutoff (initialMarked root.val K) flags))
    (h : CompleteFlags cutoff (initialMarked root.val K) flags)
    (hfit : transcriptErased cutoff (initialMarked root.val K) flags ⊆ V.sites)
    (i : StageScans (initialMarked root.val K)) (v : Port d) :
    let s := initialMarked root.val K
    let E := stagePortEquiv V cutoff s flags (by simp [s,initialMarked]) h hfit
    ∃ w : (markGapGraph V field).Walk root (E (discoveryLabel s i,v)).val.1, w.length ≤ K+1 := by
  intro s E
  let z : Fin s.idealSize := ⟨0,by simp [s,SearchState.idealSize,initialMarked]⟩
  let G := markedStageGapHom V cutoff root.val K hc flags field hroot hr hintact h hfit v
  obtain ⟨j,hj,_,w,hw⟩ := stage_rootWalk s (markedStageEdge root.val K) (fun _ _ h => Or.inl h) i
  have hh : (stageSiteGraph (markedStageEdge root.val K)).Adj z (discoveryLabel s j) := by
    refine ⟨?_, (stageRay s j).direction, (stageRay s j).direction.opposite,
      Or.inl (Or.inr ⟨j,hj,rfl,rfl⟩)⟩
    intro he
    have hv := congrArg Fin.val he
    change 0 = 1+j.val at hv
    omega
  have hG (j : Fin s.idealSize) : G j = (E (j,v)).val.1 := by
    unfold G markedStageGapHom
    rfl
  have hzero : G z = root := by
    rw [hG]
    apply Subtype.ext
    rw [stagePortEquiv_site]
    simp [forestSite,replay_discoveries_eq_acceptedRays,s,z,initialMarked]
  let q := (SimpleGraph.Walk.cons hh w).map G
  have hq : q.length ≤ K+1 := by
    have hd := stageTreeAddress_length_depth s K
      (fun t ht => (initialMarked_task_data root.val K ht).2.2) i
    simp only [q,SimpleGraph.Walk.length_map,SimpleGraph.Walk.length_cons,hw]
    omega
  refine ⟨q.copy hzero (hG (discoveryLabel s i)),?_⟩
  simpa only [SimpleGraph.Walk.length_copy] using hq

end LorentzMirror.Affine.Raw
