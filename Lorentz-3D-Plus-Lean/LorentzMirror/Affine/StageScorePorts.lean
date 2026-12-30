import LorentzMirror.Affine.StageTrailCoins

open scoped Classical BigOperators

namespace LorentzMirror.Affine.Raw

open Moments DirectedNetwork Affine.CutVolume

variable {d : ℕ} (V : CutVolume d) (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (hs : s.discoveries.Nodup) (h : CompleteFlags cutoff s flags)
    (hfit : transcriptErased cutoff s flags ⊆ V.sites)

local notation "E" => stagePortEquiv V cutoff s flags hs h hfit
local notation "core" => transcriptErased cutoff s flags

noncomputable def stagePortSeed {V : CutVolume d} {s : SearchState d} {window : Finset (Site d)}
    (label : StagePort s ≃ registeredPorts V window) (ω : Environment d) (m : Fin s.idealSize → Matching d)
    (hactive : ∀ a : registeredPorts V window, V.Active ω (.inl a.val))
    (signs : V.PathSigns ω) (i : Fin s.idealSize) : PortSeed d :=
  (m i, fun v => (V.orientationFromSigns ω window signs).forward (stageJump label ω hactive (i,v)))

/-- Simultaneous classification at every discovery stage of a single
realized field, with the same matching and trail direction on both sides. -/
theorem stagePortSeed_scene_out (ω : Environment d) (m : Fin s.idealSize → Matching d)
    (hactive : ∀ a : registeredPorts V (transcriptErased cutoff s flags), V.Active ω (.inl a.val))
    (signs : V.PathSigns ω) (i : Fin s.idealSize)
    (hm : m i = ω (forestSite cutoff s flags i))
    (entry : Option (Port d))
    (hin : ∀ v, entry = some v → (stagePortSeed E ω m hactive signs i).2 v.opposite = false)
    (v : Port d) :
    v ∈ sceneOutPorts entry (stagePortSeed E ω m hactive signs i) ↔
      (V.orientationFromSigns ω core signs).forward (stageJump E ω hactive (i,v)) = true := by
  let x := stageSiteEquiv cutoff s flags hs h i
  let y : V.sites := ⟨x.val,hfit x.property⟩
  have ha (v : Port d) : V.Active ω (.inl (y,v)) := hactive (E (i,v))
  let out := physicalPortOut V ω core signs y x.property ha
  have he : stagePortSeed E ω m hactive signs i = (ω y.val,out) := Prod.ext hm rfl
  rw [he] at hin ⊢
  cases entry with
  | none =>
    change v ∈ rootPorts (ω y.val,out) ↔ out v = true
    simp only [rootPorts, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [physicalPortOut_root]
  | some u =>
    change v ∈ forwardPorts (ω y.val,out) u ↔ out v = true
    simp only [forwardPorts, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [physicalPortOut_arrival V ω core signs y x.property ha u (hin u rfl)]

/-- The directed proof uses one named stage port at each end. A scan
certificate therefore identifies the exact ideal scaled increment and
the physical outgoing head, simultaneously for every selected stage. -/
theorem stageChild_score_increment (η : Site d → Bool × Matching d)
    (signs : V.PathSigns (fun x => (η x).2)) (K : ℕ) (hdepth : ∀ t ∈ s.pending, t.depth = K)
    (axis : Fin d) (p : ℝ) (a b : StagePort s) (he : stageChildEdge s a b)
    (hscans : ∀ t, AcceptedRay cutoff s flags t → t.depth < K →
      PhysicalTranscriptChild V (η) core signs axis p t)
    (e : V.Arrow (fun x => (η x).2) core (V.orientationFromSigns (fun x => (η x).2) core signs))
    (hdep : e.val.val.val = .inl (E a).val) :
    ∃ i : StageScans s, b.1 = discoveryLabel s i ∧
      increment V (fun x => (η x).2) core signs axis p e =
        p * ((acceptedStageTask cutoff s flags h i).distance : ℝ) * portCoordinate axis a.2 ∧
      ∃ y : V.Interior (fun x => (η x).2) core, y.val.val = (E b).val.1.val ∧
        (V.directed (fun x => (η x).2) core (V.orientationFromSigns (fun x => (η x).2) core signs)).head e = .inl y := by
  obtain ⟨i,j,hp,rfl,rfl⟩ := he
  let t := acceptedStageTask cutoff s flags h i
  have ht : AcceptedRay cutoff s flags t := acceptedStageTask_accepted cutoff s flags h i
  have hplan := initial_plan_atDepth K s hdepth (stageRay s i) (List.get_mem _ _)
  have hlt : t.depth < K := by
    have hd := congrArg ForestRay.depth (acceptedStageTask_aligned cutoff s flags h i)
    change t.depth = (stageRay s i).depth at hd
    rw [hd]
    refine lt_of_le_of_ne hplan.1 (fun hK => ?_)
    have hnone := hplan.2.mpr hK
    rw [hp] at hnone
    cases hnone
  have hc := hscans t ht hlt
  obtain ⟨ha,hv,hb,_⟩ := stageParent_ports V cutoff s flags hs h hfit i.val
    ((List.Forall₂.length_eq (completed_initial_linked cutoff flags s h).alignment).symm ▸ i.isLt) i.isLt j hp
  obtain ⟨hi,y,hy,hy'⟩ := physicalTranscriptChild_at_departure V
    (η) t core signs axis p hc
    (E (j,(stageRay s i).direction)).val.1 ha (stageRay s i).direction hv e hdep
  exact ⟨i,rfl,hi,y,hy.trans hb.symm,hy'.1⟩

end LorentzMirror.Affine.Raw
