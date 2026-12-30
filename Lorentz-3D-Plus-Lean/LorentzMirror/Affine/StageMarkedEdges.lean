import LorentzMirror.Affine.StageMidpointEdges

open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

/-- The known marked root is vertex zero. Root scans join its departing
port to their discovery's inward port. Other edges use the stored parent. -/
def markedRootStageEdge (root : Site d) (K : ℕ)
    (a b : StagePort (initialMarked root K)) : Prop :=
  let s := initialMarked root K
  ∃ i : StageScans s, (stageRay s i).parent = none ∧
    a = (⟨0, by simp [SearchState.idealSize,s,initialMarked]⟩,(stageRay s i).direction) ∧
    b = (discoveryLabel s i,(stageRay s i).direction.opposite)

def markedStageEdge (root : Site d) (K : ℕ)
    (a b : StagePort (initialMarked root K)) : Prop :=
  stageChildEdge (initialMarked root K) a b ∨ markedRootStageEdge root K a b

theorem markedRootStageEdge_task (V : CutVolume d) (cutoff : ℕ) (root : Site d) (K : ℕ)
    (flags : List Bool) (h : CompleteFlags cutoff (initialMarked root K) flags)
    (hfit : transcriptErased cutoff (initialMarked root K) flags ⊆ V.sites)
    (a b : StagePort (initialMarked root K)) (he : markedRootStageEdge root K a b) :
    let s := initialMarked root K
    let E := stagePortEquiv V cutoff s flags (by simp [s,initialMarked]) h hfit
    ∃ t, AcceptedRay cutoff s flags t ∧ t.depth = K ∧
      (E a).val.1.val = t.anchor ∧ (E a).val.2 = t.direction ∧
      (E b).val.1.val = t.site ∧ (E b).val.2 = t.direction.opposite := by
  intro s E
  obtain ⟨i,hi,rfl,rfl⟩ := he
  let t := acceptedStageTask cutoff s flags h i
  have halign := acceptedStageTask_aligned cutoff s flags h i
  have hdir : t.direction = (stageRay s i).direction := congrArg ForestRay.direction halign
  have hslot : i.val < s.pending.length := (initial_plan_none_iff s i.val i.isLt).mp hi
  have htask := completed_initial_task_at cutoff s flags h i.val hslot
    ((List.Forall₂.length_eq (completed_initial_linked cutoff flags s h).alignment).symm ▸ i.isLt)
  obtain ⟨hroot,_,hK⟩ := initialMarked_task_data root K (List.getElem_mem hslot)
  have hsite0 :
      forestSite cutoff s flags ⟨0, by simp [SearchState.idealSize,s,initialMarked]⟩ = root := by
    simp [forestSite, replay_discoveries_eq_acceptedRays, s, initialMarked]
  refine ⟨t, acceptedStageTask_accepted cutoff s flags h i, htask.2.2.symm.trans hK, ?_, ?_, ?_, ?_⟩
  · exact hsite0.trans (hroot.symm.trans htask.1)
  · exact hdir.symm
  · exact acceptedStageTask_site cutoff s flags h i
  · exact congrArg Port.opposite hdir.symm

/-- Every marked-root stage edge has its literal physical first-return
route in the erased volume. The proof gives the registered relation used
by the port-level exterior test, independently of the sign drawn later. -/
theorem markedStageEdge_route (V : CutVolume d) (cutoff : ℕ) (root : Site d) (K : ℕ)
    (hc : 1 < cutoff) (flags : List Bool) (h : CompleteFlags cutoff (initialMarked root K) flags)
    (η : Site d → Bool × Matching d)
    (hroot : (η root).1 = true)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initialMarked root K)) (fun x => (η x).1) flags)
    (hintact : Intact V (transcriptFootprint cutoff (initialMarked root K) flags))
    (hfit : transcriptErased cutoff (initialMarked root K) flags ⊆ V.sites)
    (hactive : ∀ x : V.PortAt, x.1.val ∈ transcriptErased cutoff (initialMarked root K) flags →
      V.Active (fun z => (η z).2) (.inl x))
    (axis : Fin d) (a b : StagePort (initialMarked root K)) (he : markedStageEdge root K a b) :
    let s := initialMarked root K
    let E := stagePortEquiv V cutoff s flags (by simp [s,initialMarked]) h hfit
    ErasedRoute V (fun x => (η x).2) (transcriptErased cutoff s flags) (E a).val (E b).val := by
  intro s E
  let core := transcriptErased cutoff s flags
  have hmark : ∀ x ∈ core, (η x).1 = true := erased_marks_of_physical (by simpa [s,initialMarked] using hroot) hreport
  have hex : ∃ t, AcceptedRay cutoff s flags t ∧
      (E a).val.1.val = t.anchor ∧ (E a).val.2 = t.direction ∧
      (E b).val.1.val = t.site ∧ (E b).val.2 = t.direction.opposite := by
    rcases he with he | he
    · have hdepth (t) (ht : t ∈ s.pending) : t.depth = K := (initialMarked_task_data root K ht).2.2
      obtain ⟨t,ht,_,hh⟩ := (stageChildEdge_iff_accepted V cutoff s K flags hdepth
        (by simp [s,initialMarked]) h hfit a b).mp he
      exact ⟨t,ht,hh⟩
    · obtain ⟨t,ht,_,hh⟩ := markedRootStageEdge_task V cutoff root K flags h hfit a b he
      exact ⟨t,ht,hh⟩
  obtain ⟨t,ht,ha,ha',hb,hb'⟩ := hex
  let ω := fun x => (η x).2
  let signs := V.signsOfCoins ω (fun _ => false)
  obtain ⟨x,y,hx,hx',hy,hy',e,_,he⟩ :=
    markedRoot_physical_hits V cutoff root K hc flags η hintact hfield hreport core hmark
      (Finset.Subset.refl _) hactive signs axis 0 t ht
  have hA : (E a).val = x := Prod.ext (Subtype.ext (ha.trans hx.symm)) (ha'.trans hx'.symm)
  have hB : (E b).val = y := Prod.ext (Subtype.ext (hb.trans hy.symm)) (hb'.trans hy'.symm)
  rw [hA,hB]
  rcases he with ⟨h₁,h₂,_⟩ | ⟨h₁,h₂,_⟩
  · exact erasedRoute_of_activeJump V ω core e.val x y h₁ h₂
  · exact (erasedRoute_of_activeJump V ω core e.val y x h₁ h₂).reverse V

end LorentzMirror.Affine.Raw
