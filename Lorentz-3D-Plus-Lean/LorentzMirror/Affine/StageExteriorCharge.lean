import LorentzMirror.Affine.StageRegistration
import LorentzMirror.Affine.PortExteriorCharge

open MeasureTheory
open scoped Classical ENNReal

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

/-- Adjacency of stage vertices before matchings or signs have been
read. Keep port witnesses so each edge transports by its actual
registered route. -/
def stageSiteGraph {s : SearchState d} (edge : StagePort s → StagePort s → Prop) :
    SimpleGraph (Fin s.idealSize) where
  Adj x y := x ≠ y ∧ ∃ a b, symmetricStageEdge edge (x,a) (y,b)
  symm := ⟨by
    rintro x y ⟨hne,a,b,he⟩
    exact ⟨hne.symm,b,a,he.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Map a stage path into the physical interior graph. This map preserves
its walk length, even when individual edges cross long physical scans. -/
noncomputable def stageSiteGraphHom (V : CutVolume d) (cutoff : ℕ) (s : SearchState d)
    (flags : List Bool) (hs : s.discoveries.Nodup) (h : CompleteFlags cutoff s flags)
    (hfit : transcriptErased cutoff s flags ⊆ V.sites) (ref : Port d)
    (edge : StagePort s → StagePort s → Prop) (ω : Environment d)
    (hcert : ∀ a b, edge a b →
      let E := stagePortEquiv V cutoff s flags hs h hfit
      ErasedRoute V ω (transcriptErased cutoff s flags) (E a).val (E b).val) :
    let core := transcriptErased cutoff s flags
    let E := stagePortEquiv V cutoff s flags hs h hfit
    stageSiteGraph edge →g interiorGraph V ω core (fun a => ∃ b, stageRegistration E edge a b) := by
  intro core E
  refine ⟨fun i => (E (i,ref)).val.1, ?_⟩
  rintro x y ⟨hne,a,b,he⟩
  have hxy : (E (x,ref)).val.1 ≠ (E (y,ref)).val.1 := by
    intro hh
    apply hne
    apply forestSite_injective cutoff s flags hs h
    exact congrArg Subtype.val hh
  have hx : (E (x,a)).val.1 = (E (x,ref)).val.1 := Subtype.ext rfl
  have hy : (E (y,b)).val.1 = (E (y,ref)).val.1 := Subtype.ext rfl
  have ha : (E (x,a)).val = ((E (x,ref)).val.1, a) := Prod.ext hx rfl
  have hb : (E (y,b)).val = ((E (y,ref)).val.1, b) := Prod.ext hy rfl
  have hreg := (stageRegistration_iff E edge (x,a) (y,b)).mpr he
  have hrev := (stageRegistration_iff E edge (y,b) (x,a)).mpr he.symm
  have hroute := stageRegistration_route E edge ω hcert _ _ hreg
  rw [ha,hb] at hreg hrev hroute
  exact ⟨hxy,a,b,⟨_,hreg⟩,⟨_,hrev⟩,hroute⟩

/-- Short same-window failures for the actual stage registry. The
extra route is selected with precisely the predicate used by the
successful stage frames. -/
noncomputable def midpointStageSelfLink (V : CutVolume d) (cutoff : ℕ)
    (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (cell : Finset (Site d)) (L : ℕ) : Set (Site d → Bool × Matching d) :=
  {η |
    let s := initial lo₁ lo₂ normal K
    let flags := stoppedTranscript cutoff lo₁ lo₂ normal K hc (fun x => (η x).1)
    let core := transcriptErased cutoff s flags
    let ω := fun x => (η x).2
    (∀ x, (η x).1 = false → (η x).2 = Matching.straight d) ∧
      Intact V (transcriptFootprint cutoff s flags) ∧
      ∃ (h : CompleteFlags cutoff s flags) (hfit : core ⊆ V.sites),
        let E := stagePortEquiv V cutoff s flags (by simp [s, initial]) h hfit
        let edge := midpointForestEdge cutoff lo₁ lo₂ normal K flags h
        let reg := stageRegistration E edge
        ∃ x y : V.PortAt,
          selectedExteriorPorts V ω core (fun a b => ¬reg a b) = some (x,y) ∧
          y.1.val ∈ cell ∧
          ∃ w : (interiorGraph V ω core (fun a => ∃ b, reg a b)).Walk x.1 y.1,
            w.length + 1 ≤ L}

/-- The actual registered same-window failure with a short interior
walk pays the finite-window defect bound. The forcing factor counts
the whole selected circuit and does not condition on an independent
choice of the witness. -/
theorem midpointStageSelfLink_charge (V : CutVolume d) (cutoff : ℕ)
    (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (cell : Finset (Site d)) (L : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    let μ := Retention.markedEnvironmentLaw d p
    ENNReal.ofReal ((1 / (2 * (d : ℝ) - 1)) ^ L) *
      μ (midpointStageSelfLink V cutoff lo₁ lo₂ normal K hc cell L) ≤ μ (windowDefect V cell) := by
  intro μ
  apply le_trans _ (adaptiveForceable_charge V cutoff lo₁ lo₂ normal K hc cell L hp hp1)
  gcongr
  intro η hη
  obtain ⟨hfield, hintact, h, hfit, x, y, hsel, hy, w, hw⟩ := hη
  let s := initial lo₁ lo₂ normal K
  let flags := stoppedTranscript cutoff lo₁ lo₂ normal K hc (fun x => (η x).1)
  let E := stagePortEquiv V cutoff s flags (by simp [s, initial]) h hfit
  let edge := midpointForestEdge cutoff lo₁ lo₂ normal K flags h
  let core := transcriptErased cutoff s flags
  let ω := fun x => (η x).2
  let reg := stageRegistration E edge
  have hreport := stoppedTranscript_report cutoff lo₁ lo₂ normal K hc (fun x => (η x).1)
  have hsym : ∀ a b, reg a b → reg b a := by
    rintro _ _ ⟨a,b,rfl,rfl,he⟩
    exact ⟨b,a,rfl,rfl,he.symm⟩
  have hcert : ∀ a b, reg a b → ErasedRoute V ω core a b :=
    stageRegistration_route E edge ω
      (midpointForestEdge_route V cutoff lo₁ lo₂ normal K hc flags η hfield hreport hintact h hfit)
  have hsel' : selectedExteriorPorts V ω core (fun a b => True ∧ ¬ reg a b) = some (x,y) := by
    simpa only [true_and] using hsel
  obtain ⟨n, hn, C, i, hi⟩ :=
    portExterior_circuit_of_tree_walk V ω core reg (fun _ _ => True) hsym hcert hsel' w
  refine ⟨fun a ha => (hintact a ha).choose, erased_marks_of_physical ?_ hreport, n, hn.trans hw, C, i, ?_⟩
  · simp [initial]
  · exact (congrArg (fun q : V.PortAt => q.1.val) hi).symm ▸ hy

end LorentzMirror.Affine.Raw
