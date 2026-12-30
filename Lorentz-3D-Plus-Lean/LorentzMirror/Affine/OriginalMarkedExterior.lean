import LorentzMirror.Affine.MarkedChronology
import LorentzMirror.Affine.MarkedExteriorCircuit
import LorentzMirror.Affine.FlagErasureCharge
import LorentzMirror.Affine.OriginalMarkedGapDefect

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section

variable {d : ℕ}

/-- The flag-defined geometry of the marked-root report. Retain the
whole erased window when the tagged vertex is marked, the stopped
search has completed, and no inspection bond has been cut. -/
def markedErased (V : CutVolume d) (root : VolumeSite V) (cutoff K : ℕ)
    (f : V.sites → Bool) : Finset (Site d) :=
  transcriptErased cutoff (initialMarked root.val K)
    (markedStoppedFlags cutoff root.val K (extendFlags V f))

def markedErasedGood (V : CutVolume d) (root : VolumeSite V) (cutoff K : ℕ) (f : V.sites → Bool) : Prop :=
  let s := initialMarked root.val K
  let flags := markedStoppedFlags cutoff root.val K (extendFlags V f)
  f root = true ∧ Intact V (transcriptFootprint cutoff s flags) ∧ CompleteFlags cutoff s flags

def markedDefectWindow (V : CutVolume d) (root : VolumeSite V) (cutoff K : ℕ) (f : V.sites → Bool) :
    Finset (Site d) :=
  if markedErasedGood V root cutoff K f then markedErased V root cutoff K f else ∅

/-- The tagged-root exterior test on an ambient flag and matching field. -/
def markedExteriorTest (V : CutVolume d) (root : VolumeSite V) (cutoff K : ℕ)
    (field : Site d → Bool) (ω : Environment d) : Prop :=
  let s := initialMarked root.val K
  let flags := markedStoppedFlags cutoff root.val K field
  let erased := transcriptErased cutoff s flags
  field root.val = true ∧ Intact V (transcriptFootprint cutoff s flags) ∧
    ∃ (h : CompleteFlags cutoff s flags) (hfit : erased ⊆ V.sites),
      let E := stagePortEquiv V cutoff s flags (by simp [s,initialMarked]) h hfit
      let edge := markedStageEdge root.val K
      (∀ a b, edge a b → ErasedRoute V ω erased (E a).val (E b).val) ∧
        (selectedExteriorPorts V ω erased (fun a b => ¬stageRegistration E edge a b)).isSome

/-- Failure of the selected exterior route test on the original
finite flags after certifying every registered tagged-root edge. -/
def markedSelectedExterior (V : CutVolume d) (root : VolumeSite V) (cutoff K : ℕ) :
    Set (Site d → Bool × Matching d) :=
  {η | markedExteriorTest V root cutoff K
    (extendFlags V (fun x => (η x.val).1)) (fun x => (η x).2)}

/-- At each original tagged root and cut field, a selected exterior
route is paid by a marked defect in the same good geometric window.
The forced matching can change the retained core. -/
theorem markedSelectedExterior_charge (V : CutVolume d) (root : VolumeSite V)
    (cutoff K : ℕ) (v : Port d) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    let μ := markedEnvironmentLaw d p
    ENNReal.ofReal ((1 / (2 * (d : ℝ) - 1))^(2*K+3)) *
      μ (markedSelectedExterior V root cutoff K) ≤
      μ (flagWindowDefect V (markedDefectWindow V root cutoff K)) := by
  intro μ
  apply le_trans _ (flagErasureForceable_charge V (markedErased V root cutoff K)
    (markedDefectWindow V root cutoff K) (2*K+3) hp hp1 (Nat.zero_lt_of_lt v.1.isLt))
  apply mul_le_mul' le_rfl
  apply measure_mono
  intro η hη
  obtain ⟨hm,hintact,h,hfit,hcert,hsome⟩ := hη
  let s := initialMarked root.val K
  let f := fun x : V.sites => (η x.val).1
  let flags := markedStoppedFlags cutoff root.val K (extendFlags V f)
  let erased := transcriptErased cutoff s flags
  let E := stagePortEquiv V cutoff s flags (by simp [s,initialMarked]) h hfit
  let edge := markedStageEdge root.val K
  let ω := fun x => (η x).2
  obtain ⟨⟨x,y⟩,hsel⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨n,hn,C,i,hi⟩ :=
    markedStage_selectedExterior_circuit V cutoff root.val K flags ω h hfit v hcert x y hsel
  have hmark (x : Site d) (hx : x ∈ erased) : (η x).1 = true := by
    have hr : extendFlags V f root.val = true := by simpa [extendFlags,root.property,f] using hm
    have hx' := physical_report_discoveries_marked cutoff s (extendFlags V f) flags
      (by simpa [s,initialMarked] using hr) (markedStoppedFlags_report cutoff root.val K _)
      x (List.mem_toFinset.mp hx)
    have hxV := hfit hx
    simpa [extendFlags,hxV,f] using hx'
  have hgood : markedErasedGood V root cutoff K f :=
    ⟨by simpa [extendFlags,root.property,f] using hm,hintact,h⟩
  refine ⟨hmark,n,hn,C,i,?_⟩
  rw [markedDefectWindow,if_pos hgood]
  exact C.forcedSites_erased (C.forcedSite i).property

/-- Local transformations of the matching table preserve the entire
selected tagged-root exterior report. -/
theorem markedSelectedExterior_congr (V : CutVolume d) (root : VolumeSite V)
    (cutoff K : ℕ) {η ζ : Site d → Bool × Matching d}
    (hloc : ∀ x ∈ V.sites, η x = ζ x) :
    η ∈ markedSelectedExterior V root cutoff K ↔ ζ ∈ markedSelectedExterior V root cutoff K := by
  have step (η ζ : Site d → Bool × Matching d) (hloc : ∀ x ∈ V.sites, η x = ζ x)
      (hη : η ∈ markedSelectedExterior V root cutoff K) :
      ζ ∈ markedSelectedExterior V root cutoff K := by
    have hf : (fun x : V.sites => (ζ x.val).1) = fun x => (η x.val).1 :=
      funext (fun x => congrArg Prod.fst (hloc x.val x.property).symm)
    have hm (x : Site d) (hx : x ∈ V.sites) : (η x).2 = (ζ x).2 := congrArg Prod.snd (hloc x hx)
    change markedExteriorTest V root cutoff K (extendFlags V (fun x => (ζ x.val).1)) (fun x => (ζ x).2)
    rw [hf]
    obtain ⟨hroot,hintact,h,hfit,hroute,hsel⟩ := hη
    refine ⟨hroot,hintact,h,hfit,?_,?_⟩
    · exact fun a b he => (ErasedRoute.congr (fun x hx _ => hm x hx) _ _).mp (hroute a b he)
    · rw [← selectedExteriorPorts_congr V (fun x => (η x).2) _ (fun x => (ζ x).2)
        (fun x hx _ => hm x hx)]
      exact hsel
  exact ⟨step η ζ hloc,step ζ η (fun x hx => (hloc x hx).symm)⟩

/-- The exact same exterior test on the original finite matching
projection is measurable, with no conditioning on successful scores. -/
theorem markedSelectedExterior_measurable (V : CutVolume d) (root : VolumeSite V)
    (cutoff K : ℕ) : MeasurableSet (markedSelectedExterior V root cutoff K) := by
  let ext (m : V.sites → Bool × Matching d) (x : Site d) :=
    if h : x ∈ V.sites then m ⟨x,h⟩ else (false,Matching.straight d)
  have he : markedSelectedExterior V root cutoff K =
      V.sites.restrict ⁻¹' (ext ⁻¹' markedSelectedExterior V root cutoff K) := by
    ext η
    apply markedSelectedExterior_congr V root cutoff K
    intro x hx
    simp [ext,hx]
  rw [he]
  exact V.sites.measurable_restrict ((ext ⁻¹' markedSelectedExterior V root cutoff K).toFinite.measurableSet)

end
end LorentzMirror.Affine.Raw
