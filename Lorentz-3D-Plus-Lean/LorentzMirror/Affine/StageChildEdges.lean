import LorentzMirror.Affine.StagePortEquivalence
import LorentzMirror.Affine.StageRootOrder
import LorentzMirror.Affine.RawHitCertificates

open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

abbrev StageScans (s : SearchState d) := Fin (forestPlan s.discoveries.length s.idealRoots).length

noncomputable def stageRay (s : SearchState d) (i : StageScans s) : ForestRay d :=
  (forestPlan s.discoveries.length s.idealRoots).get i

def discoveryLabel (s : SearchState d) (i : StageScans s) : Fin s.idealSize :=
  ⟨s.discoveries.length + i.val, Nat.add_lt_add_left i.isLt _⟩

/-- Directed parent-child pairs of the deterministic full forest, prior to
restoring the marks' matchings or choosing any whole-path orientations. -/
def stageChildEdge (s : SearchState d) (a b : StagePort s) : Prop :=
  ∃ (i : StageScans s) (p : Fin s.idealSize),
    (stageRay s i).parent = some p.val ∧ a = (p,(stageRay s i).direction) ∧
    b = (discoveryLabel s i,(stageRay s i).direction.opposite)

/-- The same directed registered edge, read from the physical transcript
without choosing any reference or random orientation. -/
def acceptedChildEdge (V : CutVolume d) (cutoff : ℕ) (s : SearchState d) (K : ℕ) (flags : List Bool)
    (a b : V.PortAt) : Prop :=
  ∃ t, AcceptedRay cutoff s flags t ∧ t.depth < K ∧
    a.1.val = t.anchor ∧ a.2 = t.direction ∧ b.1.val = t.site ∧ b.2 = t.direction.opposite

noncomputable def acceptedStageTask (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (h : CompleteFlags cutoff s flags) (i : StageScans s) : RayTask d :=
  let hl := (completed_initial_linked cutoff flags s h).alignment
  (acceptedRays cutoff s flags).get ⟨i.val, (List.Forall₂.length_eq hl).symm ▸ i.isLt⟩

theorem acceptedStageTask_aligned (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (h : CompleteFlags cutoff s flags) (i : StageScans s) :
    (acceptedStageTask cutoff s flags h i).forestRay (stageRay s i).parent = stageRay s i :=
  List.Forall₂.get (completed_initial_linked cutoff flags s h).alignment _ _

theorem acceptedStageTask_accepted (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (h : CompleteFlags cutoff s flags) (i : StageScans s) :
    AcceptedRay cutoff s flags (acceptedStageTask cutoff s flags h i) := by
  apply (mem_acceptedRays_iff _ _ _ _).mp
  exact List.get_mem _ _

theorem stageChildEdge_iff_accepted (V : CutVolume d) (cutoff : ℕ) (s : SearchState d)
    (K : ℕ) (flags : List Bool) (hdepth : ∀ t ∈ s.pending, t.depth = K)
    (hs : s.discoveries.Nodup) (h : CompleteFlags cutoff s flags)
    (hfit : transcriptErased cutoff s flags ⊆ V.sites) (a b : StagePort s) :
    let E := stagePortEquiv V cutoff s flags hs h hfit
    stageChildEdge s a b ↔ acceptedChildEdge V cutoff s K flags (E a).val (E b).val := by
  intro E
  let shapes := forestPlan s.discoveries.length s.idealRoots
  let tasks := acceptedRays cutoff s flags
  have hl := completed_initial_linked cutoff flags s h
  have hlen : tasks.length = shapes.length := List.Forall₂.length_eq hl.alignment
  have hdata (i : StageScans s) (p : Fin s.idealSize) (hp : (stageRay s i).parent = some p.val) :
      let t := acceptedStageTask cutoff s flags h i
      let r := stageRay s i
      (E (p,r.direction)).val.1.val = t.anchor ∧ (E (p,r.direction)).val.2 = t.direction ∧
      (E (discoveryLabel s i,r.direction.opposite)).val.1.val = t.site ∧
      (E (discoveryLabel s i,r.direction.opposite)).val.2 = t.direction.opposite :=
    stageParent_ports V cutoff s flags hs h hfit i.val (hlen.symm ▸ i.isLt) i.isLt p hp
  have hok (i : StageScans s) := initial_plan_atDepth K s hdepth (stageRay s i) (List.get_mem _ _)
  have htd (i : StageScans s) : (acceptedStageTask cutoff s flags h i).depth = (stageRay s i).depth :=
    congrArg ForestRay.depth (acceptedStageTask_aligned cutoff s flags h i)
  constructor
  · rintro ⟨i,p,hp,rfl,rfl⟩
    have hlt : (acceptedStageTask cutoff s flags h i).depth < K := by
      rw [htd]
      apply lt_of_le_of_ne (hok i).1
      intro he
      have hn := (hok i).2.mpr he
      rw [hp] at hn
      cases hn
    exact ⟨_, acceptedStageTask_accepted cutoff s flags h i, hlt, hdata i p hp⟩
  · rintro ⟨t,ht,hlt,ha₁,ha₂,hb₁,hb₂⟩
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem ((mem_acceptedRays_iff _ _ _ _).mpr ht)
    let j : StageScans s := ⟨i, hlen ▸ hi⟩
    have ht' : acceptedStageTask cutoff s flags h j = t := he
    have hp : ∃ p, (stageRay s j).parent = some p := by
      cases hx : (stageRay s j).parent with
      | none =>
        have hdeep := (hok j).2.mp hx
        exact (hlt.ne (ht'.symm ▸ ((htd j).trans hdeep))).elim
      | some p => exact ⟨p, rfl⟩
    obtain ⟨p,hp⟩ := hp
    have hlt' := (hl.parent_at i hi j.isLt p hp).1
    let l : Fin s.idealSize := ⟨p, hlt'.trans (Nat.add_lt_add_left j.isLt _)⟩
    obtain ⟨hu₁, hu₂, hv₁, hv₂⟩ := hdata j l hp
    have same (x y : StagePort s) (h₁ : (E x).val.1.val = (E y).val.1.val)
        (h₂ : (E x).val.2 = (E y).val.2) : x = y :=
      E.injective (Subtype.ext (Prod.ext (Subtype.ext h₁) h₂))
    rw [ht'] at hu₁ hu₂ hv₁ hv₂
    exact ⟨j,l,hp,same _ _ (ha₁.trans hu₁.symm) (ha₂.trans hu₂.symm),
      same _ _ (hb₁.trans hv₁.symm) (hb₂.trans hv₂.symm)⟩

theorem acceptedChildEdge_route (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (flags : List Bool)
    (η : Site d → Bool × Matching d)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) (fun x => (η x).1) flags)
    (hintact : Intact V (transcriptFootprint cutoff (initial lo₁ lo₂ normal K) flags))
    (a b : V.PortAt) (he : acceptedChildEdge V cutoff (initial lo₁ lo₂ normal K) K flags a b) :
    ErasedRoute V (fun x => (η x).2) (transcriptErased cutoff (initial lo₁ lo₂ normal K) flags) a b := by
  obtain ⟨t,ht,hK,ha,hv,hb,hy⟩ := he
  obtain ⟨x,y,hx,hx',hy',hy'',_,hr,_⟩ :=
    accepted_child_erased_route V cutoff lo₁ lo₂ normal K hc η flags t hfield hreport hintact ht hK
  have ha' : a = x := Prod.ext (Subtype.ext (ha.trans hx.symm)) (hv.trans hx'.symm)
  have hb' : b = y := Prod.ext (Subtype.ext (hb.trans hy'.symm)) (hy.trans hy''.symm)
  rwa [ha',hb']

end LorentzMirror.Affine.Raw
