import LorentzMirror.Affine.StageForestLaw
import LorentzMirror.Affine.StoppedChronology

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

/-- The frame needs only the stopped finite flag report, local
matching table, and selected stage seeds. -/
abbrev MidpointFrameReport (V : CutVolume d) (s : SearchState d) :=
  List Bool × ((↥V.sites → Matching d) × (Fin s.idealSize → Matching d))

local instance : MeasurableSpace (List Bool) := ⊤
local instance : MeasurableSingletonClass (List Bool) := ⟨fun _ => trivial⟩

noncomputable def extendMatchingTable (V : CutVolume d) (m : ↥V.sites → Matching d) :
    Environment d :=
  fun x => if hx : x ∈ V.sites then m ⟨x,hx⟩ else Matching.straight d

theorem extendMatchingTable_on_volume (V : CutVolume d) (ω : Environment d) {x : Site d}
    (hx : x ∈ V.sites) : extendMatchingTable V (fun a => ω a.val) x = ω x := by
  simp [extendMatchingTable,hx]

theorem scatter_extendMatchingTable (V : CutVolume d) (ω : Environment d) :
    V.scatter (extendMatchingTable V (fun a => ω a.val)) = V.scatter ω := by
  funext a
  cases a with
  | inl q => simp [CutVolume.scatter,extendMatchingTable,q.1.property]
  | inr q => rfl

/-- Construct the actual registered graph in finite volume. Failed
certificates select the independent fallback before any coin is read. -/
noncomputable def midpointFrameFromReport (V : CutVolume d) (cutoff : ℕ)
    (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ)
    (q : MidpointFrameReport V (initial lo₁ lo₂ normal K)) :
    Option (OrderedStageFrame V (initial lo₁ lo₂ normal K)) := by
  let s := initial lo₁ lo₂ normal K
  let core := transcriptErased cutoff s q.1
  let ω := extendMatchingTable V q.2.1
  exact if h : CompleteFlags cutoff s q.1 then
    if hfit : core ⊆ V.sites then
      let E := stagePortEquiv V cutoff s q.1 (by simp [s,initial]) h hfit
      let edge := midpointForestEdge cutoff lo₁ lo₂ normal K q.1 h
      if ht : ∀ a, E (stageTurn q.2.2 a) = registeredTurn V ω core (E a) then
        if hc : ∀ a b, edge a b → ErasedRoute V ω core (E a).val (E b).val then
          if he : selectedExteriorPorts V ω core (fun x y => ¬ stageRegistration E edge x y) = none then
            if ha : ∀ a : registeredPorts V core, V.Active ω (.inl a.val) then
              some ⟨⟨core,ω,edge,E,q.2.2,ht,hc,he,ha⟩,
                midpointForestEdge_parentOrder cutoff lo₁ lo₂ normal K q.1 h⟩
            else none
          else none
        else none
      else none
    else none
  else none

theorem measurable_midpointFrameReadout {X : Type*} [MeasurableSpace X]
    {V : CutVolume d} (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ)
    (report : X → MidpointFrameReport V (initial lo₁ lo₂ normal K)) (hr : Measurable report)
    (rank : StagePort (initial lo₁ lo₂ normal K) ↪ ℕ) (embed : V.Dart ↪ ℕ) :
    Measurable (fun z : X × StageLocalSource (initial lo₁ lo₂ normal K) =>
      stagePairTapeForFrame rank embed (midpointFrameFromReport V cutoff lo₁ lo₂ normal K (report z.1)) z.2) := by
  have hm : Measurable (fun z : MidpointFrameReport V (initial lo₁ lo₂ normal K) ×
      StageLocalSource (initial lo₁ lo₂ normal K) =>
      stagePairTapeForFrame rank embed (midpointFrameFromReport V cutoff lo₁ lo₂ normal K z.1) z.2) :=
    measurable_from_prod_countable_right fun q =>
      measurable_stagePairTapeForFrame rank embed (midpointFrameFromReport V cutoff lo₁ lo₂ normal K q)
  exact hm.comp (hr.prodMap measurable_id)

/-- Read the shared stage matches and the physical finite-volume
realization from the same raw input used for chronological waits. -/
noncomputable def midpointReportOfDraw (V : CutVolume d) (cutoff n : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ)
    (z : (Site d ⊕ ℕ → Bool) × MatchingDraw d (Site d) (Fin (initial lo₁ lo₂ normal K).idealSize)) :
    MidpointFrameReport V (initial lo₁ lo₂ normal K) :=
  let s := initial lo₁ lo₂ normal K
  let hist := fun f => Adaptive.history (query cutoff s) f n
  (stopFlags cutoff s (hist z.1), (fun a => (realizeMarkedSite (z.1 (.inl a.val),z.2.1 a.val)).2,
    shareSeeds {f | CompleteFlags cutoff s (hist f)} (fun f => forestSite cutoff s (hist f)) z.1 z.2))

theorem measurable_midpointReportOfDraw (V : CutVolume d) (cutoff n : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) :
    Measurable (midpointReportOfDraw V cutoff n lo₁ lo₂ normal K) := by
  let s := initial lo₁ lo₂ normal K
  have hh := measurable_numbered_history (s := s) cutoff n
  refine (((measurable_of_countable (stopFlags cutoff s)).comp hh).comp measurable_fst).prodMk ((measurable_pi_iff.2 fun a => ?_).prodMk ?_)
  · exact (measurable_of_countable (fun q : Bool × Matching d => (realizeMarkedSite q).2)).comp
      (((measurable_pi_apply (Sum.inl a.val : Site d ⊕ ℕ)).comp measurable_fst).prodMk
        ((measurable_pi_apply a.val).comp (measurable_fst.comp measurable_snd)))
  · exact shareSeeds_measurable _
      (hh (show MeasurableSet {l : List Bool | CompleteFlags cutoff s l} from MeasurableSet.of_discrete)) _
      (fun j => (measurable_of_countable (fun l : List Bool => forestSite cutoff s l j)).comp hh)

end LorentzMirror.Affine.Raw
