import LorentzMirror.Affine.MarkedStageGapWalk
import LorentzMirror.Affine.AdaptiveFaceMultiplicity
import LorentzMirror.Affine.StageExteriorCharge

open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

/-- The known root and the booked discoveries exhaust the labelled
vertices of a marked report. -/
theorem markedStage_root_or_discovery (root : Site d) (K : ℕ)
    (j : Fin (initialMarked root K).idealSize) :
    j.val = 0 ∨ ∃ i : StageScans (initialMarked root K), discoveryLabel (initialMarked root K) i = j := by
  let s := initialMarked root K
  by_cases hj : j.val = 0
  · exact Or.inl hj
  · have hsize := j.isLt
    change j.val < 1+(forestPlan s.discoveries.length s.idealRoots).length at hsize
    let i : StageScans s := ⟨j.val-1,by omega⟩
    exact Or.inr ⟨i,Fin.ext (show 1+(j.val-1) = j.val by omega)⟩

/-- Every labelled mark in the chronological marked forest is joined
to the known root by a walk of at most K+1 registered edges. -/
theorem markedStage_rootWalk (root : Site d) (K : ℕ)
    (j : Fin (initialMarked root K).idealSize) :
    let s := initialMarked root K
    let z : Fin s.idealSize := ⟨0,by simp [s,SearchState.idealSize,initialMarked]⟩
    ∃ w : (stageSiteGraph (markedStageEdge root K)).Walk z j, w.length ≤ K+1 := by
  intro s z
  rcases markedStage_root_or_discovery root K j with hj | ⟨i,rfl⟩
  · have he : j = z := Fin.ext hj
    subst j
    exact ⟨.nil,Nat.zero_le _⟩
  · obtain ⟨q,hq,_,w,hw⟩ := stage_rootWalk s (markedStageEdge root K) (fun _ _ he => Or.inl he) i
    have hh : (stageSiteGraph (markedStageEdge root K)).Adj z (discoveryLabel s q) := by
      refine ⟨?_, (stageRay s q).direction, (stageRay s q).direction.opposite,
        Or.inl (Or.inr ⟨q,hq,rfl,rfl⟩)⟩
      intro he
      have hv := congrArg Fin.val he
      change 0 = 1+q.val at hv
      omega
    refine ⟨.cons hh w,?_⟩
    have hd := stageTreeAddress_length_depth s K
      (fun t ht => (initialMarked_task_data root K ht).2.2) i
    simp only [SimpleGraph.Walk.length_cons,hw]
    omega

/-- The selected nonregistered route of the actual marked report
forces a circuit of length at most 2K+3, with the chosen arrival
port as a marked defect witness. -/
theorem markedStage_selectedExterior_circuit (V : CutVolume d) (cutoff : ℕ)
    (root : Site d) (K : ℕ) (flags : List Bool) (ω : Environment d)
    (h : CompleteFlags cutoff (initialMarked root K) flags)
    (hfit : transcriptErased cutoff (initialMarked root K) flags ⊆ V.sites)
    (v : Port d) :
    let s := initialMarked root K
    let E := stagePortEquiv V cutoff s flags (by simp [s,initialMarked]) h hfit
    let erased := transcriptErased cutoff s flags
    let edge := markedStageEdge root K
    let reg := stageRegistration E edge
    (∀ a b, edge a b → ErasedRoute V ω erased (E a).val (E b).val) →
    ∀ x y : V.PortAt, selectedExteriorPorts V ω erased (fun a b => ¬ reg a b) = some (x,y) →
      ∃ n ≤ 2*K+3, ∃ C : ExteriorCircuit V ω erased n, ∃ i : Fin n,
        (C.sites i,C.leave i) = y := by
  intro s E erased edge reg hcert x y hsel
  have hroute := route_of_selectedExteriorPorts hsel
  let a := E.symm ⟨x,hroute.departure_mem_window V ω erased⟩
  let b := E.symm ⟨y,hroute.reverse.departure_mem_window V ω erased⟩
  have hx : (E (a.1,v)).val.1 = x.1 := by
    exact (rfl : (E (a.1,v)).val.1 = (E a).val.1).trans
      (congrArg (fun q : registeredPorts V erased => q.val.1) (E.apply_symm_apply _))
  have hy : (E (b.1,v)).val.1 = y.1 := by
    exact (rfl : (E (b.1,v)).val.1 = (E b).val.1).trans
      (congrArg (fun q : registeredPorts V erased => q.val.1) (E.apply_symm_apply _))
  obtain ⟨wa,ha⟩ := markedStage_rootWalk root K a.1
  obtain ⟨wb,hb⟩ := markedStage_rootWalk root K b.1
  let G := stageSiteGraphHom V cutoff s flags (by simp [s,initialMarked]) h hfit v edge ω hcert
  let W := (wa.reverse.append wb).map G
  have hW : W.length ≤ 2*(K+1) := by
    simp only [W,SimpleGraph.Walk.length_map,SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse]
    omega
  let q := W.copy hx hy
  have hq : q.length ≤ 2*(K+1) := (SimpleGraph.Walk.length_copy W hx hy).le.trans hW
  have hsym : ∀ a b, reg a b → reg b a := by
    rintro _ _ ⟨a,b,rfl,rfl,he⟩
    exact ⟨b,a,rfl,rfl,he.symm⟩
  have hsel' : selectedExteriorPorts V ω erased (fun a b => True ∧ ¬reg a b) = some (x,y) := by
    simpa only [true_and] using hsel
  obtain ⟨n,hn,C,i,he⟩ := portExterior_circuit_of_tree_walk V ω erased reg (fun _ _ => True)
    hsym (stageRegistration_route E edge ω hcert) hsel' q
  exact ⟨n,by omega,C,i,he⟩

end LorentzMirror.Affine.Raw
