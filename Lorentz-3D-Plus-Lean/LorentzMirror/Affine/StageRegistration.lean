import LorentzMirror.Affine.StageMarkedEdges

open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

def midpointForestEdge (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ)
    (flags : List Bool) (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (a b : StagePort (initial lo₁ lo₂ normal K)) : Prop :=
  let s := initial lo₁ lo₂ normal K
  stageChildEdge s a b ∨ ∃ second : Bool,
    a = (discoveryLabel s (midpointStage cutoff lo₁ lo₂ normal K flags h second false),(normal,true)) ∧
    b = (discoveryLabel s (midpointStage cutoff lo₁ lo₂ normal K flags h second true),(normal,false))

theorem midpointForestEdge_route (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (flags : List Bool)
    (η : Site d → Bool × Matching d)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) (fun x => (η x).1) flags)
    (hintact : Intact V (transcriptFootprint cutoff (initial lo₁ lo₂ normal K) flags))
    (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (hfit : transcriptErased cutoff (initial lo₁ lo₂ normal K) flags ⊆ V.sites)
    (a b : StagePort (initial lo₁ lo₂ normal K))
    (he : midpointForestEdge cutoff lo₁ lo₂ normal K flags h a b) :
    let s := initial lo₁ lo₂ normal K
    let E := stagePortEquiv V cutoff s flags (by simp [s,initial]) h hfit
    ErasedRoute V (fun x => (η x).2) (transcriptErased cutoff s flags) (E a).val (E b).val := by
  intro s E
  rcases he with he | ⟨second,rfl,rfl⟩
  · have hk (t) (ht : t ∈ s.pending) : t.depth = K := (initial_task_data lo₁ lo₂ normal K ht).1
    exact acceptedChildEdge_route V cutoff lo₁ lo₂ normal K hc flags η hfield hreport hintact _ _
      ((stageChildEdge_iff_accepted V cutoff s K flags hk (by simp [s,initial]) h hfit a b).mp he)
  · exact midpoint_stage_central_route V cutoff lo₁ lo₂ normal K hc flags η hfield hreport hintact h hfit second

def symmetricStageEdge {s : SearchState d} (edge : StagePort s → StagePort s → Prop) (a b : StagePort s) : Prop :=
  edge a b ∨ edge b a

/-- The physical registration of a stage forest consists of the exact
labelled pairs, including parallel geometry when the ports differ. -/
def stageRegistration {V : CutVolume d} {s : SearchState d} {core : Finset (Site d)}
    (E : StagePort s ≃ registeredPorts V core) (edge : StagePort s → StagePort s → Prop)
    (x y : V.PortAt) : Prop :=
  ∃ a b, (E a).val = x ∧ (E b).val = y ∧ symmetricStageEdge edge a b

theorem stageRegistration_iff {V : CutVolume d} {s : SearchState d} {core : Finset (Site d)}
    (E : StagePort s ≃ registeredPorts V core) (edge : StagePort s → StagePort s → Prop)
    (a b : StagePort s) :
    stageRegistration E edge (E a).val (E b).val ↔ symmetricStageEdge edge a b := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    have hx' : x = a := E.injective (Subtype.ext hx)
    have hy' : y = b := E.injective (Subtype.ext hy)
    rwa [hx',hy'] at h
  · exact fun h => ⟨a,b,rfl,rfl,h⟩

theorem stageRegistration_route {V : CutVolume d} {s : SearchState d} {core : Finset (Site d)}
    (E : StagePort s ≃ registeredPorts V core) (edge : StagePort s → StagePort s → Prop)
    (ω : Environment d)
    (hcert : ∀ a b, edge a b → ErasedRoute V ω core (E a).val (E b).val)
    (x y : V.PortAt) (h : stageRegistration E edge x y) : ErasedRoute V ω core x y := by
  obtain ⟨a,b,rfl,rfl,h | h⟩ := h
  · exact hcert a b h
  · exact (hcert b a h).reverse V

def stageTurn {s : SearchState d} (m : Fin s.idealSize → Matching d) (a : StagePort s) : StagePort s :=
  (a.1,m a.1 a.2)

def stageSuccessor {s : SearchState d} (m : Fin s.idealSize → Matching d)
    (edge : StagePort s → StagePort s → Prop) (a c : StagePort s) : Prop :=
  ∃ b, symmetricStageEdge edge a b ∧ stageTurn m b = c

/-- Conjugacy of the restored physical port graph and the stage graph,
including both orientations of each registered route. -/
theorem stageSuccessor_registered_iff {V : CutVolume d} {s : SearchState d} {core : Finset (Site d)}
    (E : StagePort s ≃ registeredPorts V core) (edge : StagePort s → StagePort s → Prop)
    (ω : Environment d) (m : Fin s.idealSize → Matching d)
    (hturn : ∀ a, E (stageTurn m a) = registeredTurn V ω core (E a)) (a c : StagePort s) :
    stageSuccessor m edge a c ↔ registeredSuccessor V ω (stageRegistration E edge) (E a).val (E c).val := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    refine ⟨(E b).val,(stageRegistration_iff E edge a b).mpr hb, ?_⟩
    rw [hturn]
    rfl
  · rintro ⟨y,hy,hs⟩
    obtain ⟨x,b,hx,hb,hreg⟩ := hy
    have hx' : x = a := E.injective (Subtype.ext hx)
    subst x
    refine ⟨b,hreg,E.injective (Subtype.ext ?_)⟩
    apply Sum.inl.inj (β := V.Terminal)
    have he := congrArg (fun q : registeredPorts V core => (Sum.inl q.val : V.Dart)) (hturn b)
    exact he.trans (by
      change V.scatter ω (.inl (E b).val) = .inl (E c).val
      rw [hb]
      exact hs)

/-- A full trail in the ideal matching-only stage graph follows exactly
the same ordered sequence of registered physical ports. -/
theorem stageTrail_registered_iff {V : CutVolume d} {s : SearchState d} {core : Finset (Site d)}
    (E : StagePort s ≃ registeredPorts V core) (edge : StagePort s → StagePort s → Prop)
    (ω : Environment d) (m : Fin s.idealSize → Matching d)
    (hturn : ∀ a, E (stageTurn m a) = registeredTurn V ω core (E a)) (a c : StagePort s) :
    Relation.ReflTransGen (stageSuccessor m edge) a c ↔
    Relation.ReflTransGen (fun (x y : registeredPorts V core) =>
      registeredSuccessor V ω (stageRegistration E edge) x.val y.val) (E a) (E c) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail ((stageSuccessor_registered_iff E edge ω m hturn _ _).mp hs)
  · intro h
    have hinv {x y : registeredPorts V core}
        (h : Relation.ReflTransGen (fun (x y : registeredPorts V core) =>
          registeredSuccessor V ω (stageRegistration E edge) x.val y.val) x y) :
        Relation.ReflTransGen (stageSuccessor m edge) (E.symm x) (E.symm y) := by
      induction h with
      | refl => exact .refl
      | tail _ hs ih =>
        refine ih.tail ((stageSuccessor_registered_iff E edge ω m hturn _ _).mpr ?_)
        simpa only [Equiv.apply_symm_apply] using hs
    simpa only [Equiv.symm_apply_apply] using hinv h

end LorentzMirror.Affine.Raw
