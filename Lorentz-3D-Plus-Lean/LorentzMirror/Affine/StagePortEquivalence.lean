import LorentzMirror.Affine.StageForestAnchors
import LorentzMirror.Affine.RegisteredTrailGraph

open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

abbrev StagePort (s : SearchState d) := Fin s.idealSize × Port d

noncomputable def stageSiteEquiv (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (hs : s.discoveries.Nodup) (h : CompleteFlags cutoff s flags) :
    Fin s.idealSize ≃ ↥(transcriptErased cutoff s flags) := by
  let pick (i : Fin s.idealSize) : ↥(transcriptErased cutoff s flags) :=
    ⟨forestSite cutoff s flags i, by
      rw [transcriptErased, List.mem_toFinset, forestSite_on_complete h i]
      exact List.getElem_mem _⟩
  apply Equiv.ofBijective pick
  refine ⟨fun _ _ he => forestSite_injective cutoff s flags hs h (congrArg Subtype.val he), ?_⟩
  intro x
  have hx : x.val ∈ (replay cutoff s flags).discoveries := List.mem_toFinset.mp x.property
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hx
  let j : Fin s.idealSize := ⟨i, h.idealSize ▸ hi⟩
  exact ⟨j, Subtype.ext ((forestSite_on_complete h j).trans he)⟩

/-- The discovered stage number and the unmodified port name parametrize
all actual ports of the erased window. No hidden matching, direction or
occupancy ordering is used to form the equivalence. -/
noncomputable def stagePortEquiv (V : CutVolume d) (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (hs : s.discoveries.Nodup) (h : CompleteFlags cutoff s flags)
    (hfit : transcriptErased cutoff s flags ⊆ V.sites) :
    StagePort s ≃ registeredPorts V (transcriptErased cutoff s flags) := by
  let E := stageSiteEquiv cutoff s flags hs h
  let atVolume : ↥(transcriptErased cutoff s flags) × Port d ≃
      registeredPorts V (transcriptErased cutoff s flags) :=
    { toFun := fun q => ⟨(⟨q.1.val, hfit q.1.property⟩,q.2),q.1.property⟩
      invFun := fun q => (⟨q.val.1.val,q.property⟩,q.val.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.prodCongr E (Equiv.refl _)).trans atVolume

theorem stagePortEquiv_site (V : CutVolume d) (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (hs : s.discoveries.Nodup) (h : CompleteFlags cutoff s flags)
    (hfit : transcriptErased cutoff s flags ⊆ V.sites) (q : StagePort s) :
    (stagePortEquiv V cutoff s flags hs h hfit q).val.1.val = forestSite cutoff s flags q.1 := rfl

theorem stagePortEquiv_port (V : CutVolume d) (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (hs : s.discoveries.Nodup) (h : CompleteFlags cutoff s flags)
    (hfit : transcriptErased cutoff s flags ⊆ V.sites) (q : StagePort s) :
    (stagePortEquiv V cutoff s flags hs h hfit q).val.2 = q.2 := rfl

/-- The two ends of an ideal parent edge have precisely the observed ray
anchor and the discovered site, at opposite ports along that ray. -/
theorem stageParent_ports (V : CutVolume d) (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (hs : s.discoveries.Nodup) (h : CompleteFlags cutoff s flags)
    (hfit : transcriptErased cutoff s flags ⊆ V.sites)
    (i : ℕ) (hi : i < (acceptedRays cutoff s flags).length)
    (hr : i < (forestPlan s.discoveries.length s.idealRoots).length)
    (p : Fin s.idealSize) (hp : (forestPlan s.discoveries.length s.idealRoots)[i].parent = some p.val) :
    let t := (acceptedRays cutoff s flags)[i]
    let r := (forestPlan s.discoveries.length s.idealRoots)[i]
    let child : Fin s.idealSize := ⟨s.discoveries.length + i, by
      simp only [SearchState.idealSize]; omega⟩
    let E := stagePortEquiv V cutoff s flags hs h hfit
    (E (p,r.direction)).val.1.val = t.anchor ∧ (E (p,r.direction)).val.2 = t.direction ∧
      (E (child,r.direction.opposite)).val.1.val = t.site ∧
      (E (child,r.direction.opposite)).val.2 = t.direction.opposite := by
  intro t r child E
  have hl := completed_initial_linked cutoff flags s h
  obtain ⟨_, hp'⟩ := hl.parent_at i hi hr p.val hp
  have ha := List.Forall₂.get hl.alignment hi hr
  have hd := congrArg ForestRay.direction ha
  change t.direction = r.direction at hd
  have he : (replay cutoff s flags).discoveries[p.val]? = some t.anchor := by
    rw [replay_discoveries_eq_acceptedRays]
    exact hp'
  have hchild : (replay cutoff s flags).discoveries[child.val]? = some t.site := by
    have hle : s.discoveries.length ≤ child.val := Nat.le_add_right _ _
    rw [replay_discoveries_eq_acceptedRays, List.getElem?_append_right hle]
    have hidx : child.val - s.discoveries.length = i := by change s.discoveries.length + i - _ = _; omega
    rw [hidx, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  exact ⟨by simp [E, stagePortEquiv_site, forestSite, he], hd.symm,
    by simp [E, stagePortEquiv_site, forestSite, hchild], congrArg Port.opposite hd.symm⟩

/-- Drawing the stage matching by sharing the actual discovered matching
intertwines the two restored local port involutions exactly. -/
theorem stagePortEquiv_shared_turn (V : CutVolume d) (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (hs : s.discoveries.Nodup) (h : CompleteFlags cutoff s flags)
    (hfit : transcriptErased cutoff s flags ⊆ V.sites)
    (mark : Site d → Bool) (hroot : ∀ x ∈ s.discoveries, mark x = true)
    (hreport : PhysicalReport (query cutoff s) mark flags)
    (latent : Site d → Matching d) (fresh : Fin s.idealSize → Matching d) (q : StagePort s) :
    let E := stagePortEquiv V cutoff s flags hs h hfit
    let ω := fun x => (realizeMarkedSite (mark x, latent x)).2
    let m := shareSeeds ({f : List Bool | CompleteFlags cutoff s f}) (forestSite cutoff s)
      flags (latent, fresh)
    E (q.1, m q.1 q.2) = registeredTurn V ω (transcriptErased cutoff s flags) (E q) := by
  intro E ω m
  have hm : m q.1 = ω (forestSite cutoff s flags q.1) :=
    forestMatching_eq_physical cutoff s flags h mark hroot hreport latent fresh q.1
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change m q.1 q.2 = ω (forestSite cutoff s flags q.1) q.2
    rw [hm]

end LorentzMirror.Affine.Raw
