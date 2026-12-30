import LorentzMirror.Affine.OriginalMidpointScore

open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

set_option quotPrecheck false in
/-- The finite reporter accepts the same successful stage certificates
as the original environment and recovers the exact registry and
matching field used in the recursive physical score transfer. -/
theorem midpointFrame_original_success (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (flags : List Bool)
    (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (hfit : transcriptErased cutoff (initial lo₁ lo₂ normal K) flags ⊆ V.sites)
    (ω : Environment d) (m : Fin (initial lo₁ lo₂ normal K).idealSize → Matching d)
    (hturn : ∀ a,
      let E := stagePortEquiv V cutoff (initial lo₁ lo₂ normal K) flags (by simp [initial]) h hfit
      E (stageTurn m a) = registeredTurn V ω (transcriptErased cutoff (initial lo₁ lo₂ normal K) flags) (E a))
    (hcert : ∀ a b, midpointForestEdge cutoff lo₁ lo₂ normal K flags h a b →
      let E := stagePortEquiv V cutoff (initial lo₁ lo₂ normal K) flags (by simp [initial]) h hfit
      ErasedRoute V ω (transcriptErased cutoff (initial lo₁ lo₂ normal K) flags) (E a).val (E b).val)
    (hreport : selectedExteriorPorts V ω (transcriptErased cutoff (initial lo₁ lo₂ normal K) flags)
      (fun x y => ¬stageRegistration
        (stagePortEquiv V cutoff (initial lo₁ lo₂ normal K) flags (by simp [initial]) h hfit)
        (midpointForestEdge cutoff lo₁ lo₂ normal K flags h) x y) = none)
    (hactive : ∀ a : registeredPorts V (transcriptErased cutoff (initial lo₁ lo₂ normal K) flags),
      V.Active ω (.inl a.val)) :
    let s := initial lo₁ lo₂ normal K
    let E := stagePortEquiv V cutoff s flags (by simp [s,initial]) h hfit
    ∃ f : OrderedStageFrame V s,
      midpointFrameFromReport V cutoff lo₁ lo₂ normal K (flags,(fun a => ω a.val),m) = some f ∧
      f.val.edge = midpointForestEdge cutoff lo₁ lo₂ normal K flags h ∧
      (∀ a, (f.val.labels a).val = (E a).val) ∧
      V.scatter f.val.environment = V.scatter ω ∧ f.val.matching = m := by
  intro s E
  let ξ := extendMatchingTable V (fun a => ω a.val)
  let core := transcriptErased cutoff s flags
  let edge := midpointForestEdge cutoff lo₁ lo₂ normal K flags h
  have hlocal (x : Site d) (hx : x ∈ V.sites) : ξ x = ω x := extendMatchingTable_on_volume V ω hx
  have hscatter : V.scatter ξ = V.scatter ω := scatter_extendMatchingTable V ω
  have ht (a) : E (stageTurn m a) = registeredTurn V ξ core (E a) := by
    rw [hturn a]
    apply Subtype.ext
    change ((E a).val.1, ω (E a).val.1.val (E a).val.2) =
      ((E a).val.1, ξ (E a).val.1.val (E a).val.2)
    rw [hlocal _ (E a).val.1.property]
  have hc (a b) (hab : edge a b) : ErasedRoute V ξ core (E a).val (E b).val :=
    (ErasedRoute.congr (fun x hx _ => hlocal x hx) (E a).val (E b).val).mpr (hcert a b hab)
  have he : selectedExteriorPorts V ξ core (fun x y => ¬stageRegistration E edge x y) = none :=
    (selectedExteriorPorts_congr V ξ core ω (fun x hx _ => hlocal x hx) _).trans hreport
  have ha (a : registeredPorts V core) : V.Active ξ (.inl a.val) := by
    rw [V.active_eq_of_scatter_eq hscatter]
    exact hactive a
  let f : OrderedStageFrame V s :=
    ⟨⟨core,ξ,edge,E,m,ht,hc,he,ha⟩,midpointForestEdge_parentOrder cutoff lo₁ lo₂ normal K flags h⟩
  refine ⟨f, ?_, rfl, fun _ => rfl, hscatter, rfl⟩
  unfold midpointFrameFromReport
  dsimp only
  rw [dite_eq_left h, dite_eq_left hfit, dite_eq_left ht, dite_eq_left hc, dite_eq_left he, dite_eq_left ha]

end LorentzMirror.Affine.Raw
