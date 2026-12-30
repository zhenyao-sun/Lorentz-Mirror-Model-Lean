import LorentzMirror.Affine.FaceOriginalSampling
import LorentzMirror.Affine.RetainedPairLocality

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

variable {d : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    [MeasurableSpace R] [MeasurableSingletonClass R]

/-- The actual selected cross-window test depends only on the frozen
physical volume table and the retained core. This transports the
stopped flags, the registered ports, and the selected oriented route
together. -/
theorem selectedAdaptiveCross_congr_box (V : CutVolume d) (core : Finset (Site d))
    (root : R → Site d) (r t : R) (cutoff : ℕ) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    {η ζ : Site d → Bool × Matching d} (hf : ∀ x ∈ V.sites, η x = ζ x) :
    selectedAdaptiveCross V core root r t cutoff normal K hc η ↔
      selectedAdaptiveCross V core root r t cutoff normal K hc ζ := by
  have step (ϕ ψ : Site d → Bool × Matching d) (hm : ∀ x ∈ V.sites, ϕ x = ψ x)
      (h : selectedAdaptiveCross V core root r t cutoff normal K hc ϕ) :
      selectedAdaptiveCross V core root r t cutoff normal K hc ψ := by
    let start := initial (root r) (root t) normal K
    let flags := stoppedTranscript cutoff (root r) (root t) normal K hc (fun x => (ϕ x).1)
    obtain ⟨hi,hc',complete,fit,i,j,u,v,a,b,hi',hj',hact,hselect⟩ := h
    have he : stoppedTranscript cutoff (root r) (root t) normal K hc (fun x => (ψ x).1) = flags :=
      stoppedTranscript_congr fun x hx => congrArg Prod.fst ((hm x ((hi x hx).choose)).symm)
    have hmatch : ∀ x ∈ V.sites, (ϕ x).2 = (ψ x).2 := fun x hx => congrArg Prod.snd (hm x hx)
    let E := stagePortEquiv V cutoff start flags (by simp [start,initial]) complete fit
    let erased := transcriptErased cutoff start flags
    let reg := stageRegistration E (midpointForestEdge cutoff (root r) (root t) normal K flags complete)
    let x := (E (discoveryLabel start i,u)).val
    let y := (E (discoveryLabel start j,v)).val
    have hscatter : V.scatter (fun x => (ϕ x).2) = V.scatter (fun x => (ψ x).2) := by
      funext a
      cases a with
      | inl q => simp [CutVolume.scatter, hmatch q.1.val q.1.property]
      | inr q => rfl
    have ha : V.Active (fun x => (ψ x).2) (.inl x) :=
      (V.active_eq_of_scatter_eq hscatter ▸ hact)
    have hs := selectedExteriorPorts_congr V (fun x => (ϕ x).2) erased (fun x => (ψ x).2)
      (fun x hx _ => hmatch x hx) (fun x y => ¬ reg x y)
    unfold selectedAdaptiveCross
    rw [he]
    refine ⟨hi,hc',complete,fit,i,j,u,v,a,b,hi',hj',ha,?_⟩
    rwa [← hs]
  exact ⟨step η ζ hf,step ζ η (fun x hx => (hf x hx).symm)⟩

private def extendFaceMarked (V : CutVolume d) (m : MarkedProfile V.sites d) (x : Site d) :=
  if h : x ∈ V.sites then m ⟨x,h⟩ else (false,Matching.straight d)

theorem selectedAdaptiveCross_measurable (V : CutVolume d)
    (core : (Site d → Bool × Matching d) → Finset (Site d))
    (hcore : ∀ η ζ, (∀ x ∈ V.sites, η x = ζ x) → core η = core ζ)
    (root : R → Site d) (r t : R) (cutoff : ℕ) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) :
    MeasurableSet {η | selectedAdaptiveCross V (core η) root r t cutoff normal K hc η} := by
  let event := {η | selectedAdaptiveCross V (core η) root r t cutoff normal K hc η}
  let table := extendFaceMarked V ⁻¹' event
  have he : event = V.sites.restrict ⁻¹' table := by
    ext η
    let ζ := extendFaceMarked V (V.sites.restrict η)
    have hf : ∀ x ∈ V.sites, η x = ζ x := by intro x hx; simp [ζ,extendFaceMarked,hx]
    change selectedAdaptiveCross V (core η) root r t cutoff normal K hc η ↔
      selectedAdaptiveCross V (core ζ) root r t cutoff normal K hc ζ
    rw [← hcore _ _ hf]
    exact selectedAdaptiveCross_congr_box V _ root r t cutoff normal K hc hf
  change MeasurableSet event
  rw [he]
  exact V.sites.measurable_restrict table.toFinite.measurableSet

/-- The original-law joint probability of a selected cross-window
route is precisely the normalized physical pair count bounded by the
common retained-path estimate. -/
theorem originalLaw_selectedAdaptiveCross_le (V : CutVolume d)
    (core : (Site d → Bool × Matching d) → Finset (Site d))
    (hcore : ∀ η ζ, (∀ x ∈ V.sites, η x = ζ x) → core η = core ζ)
    (root : R → Site d) (plane : ℤ) (cutoff : ℕ) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (p : ℝ) (hinj : Function.Injective root) (hplane : ∀ r, root r normal = plane) :
    let μ := markedEnvironmentLaw d p
    let ν := uniformOn (Set.univ : Set (R × R))
    let region := faceInspectionRegion root ((K+1)*cutoff+1)
    (μ.prod ν) {z | selectedAdaptiveCross V (core z.1) root z.2.1 z.2.2 cutoff normal K hc z.1} ≤
      (((2*d+1)^K : ℕ) : ℝ≥0∞)^2 *
        ∫⁻ η, (selectedSamePathPairs V (fun x => (η x).2) (core η) region).card /
          (Fintype.card R : ℝ≥0∞)^2 ∂μ := by
  intro μ ν region
  let : IsProbabilityMeasure μ := by dsimp [μ,Retention.markedEnvironmentLaw]; infer_instance
  let F (rt : R × R) := {η | selectedAdaptiveCross V (core η) root rt.1 rt.2 cutoff normal K hc η}
  have hF (rt : R × R) : MeasurableSet (F rt) :=
    selectedAdaptiveCross_measurable V core hcore root rt.1 rt.2 cutoff normal K hc
  change (μ.prod ν) {z | z.1 ∈ F z.2} ≤ _
  rw [product_uniform_sections_eq_count μ F hF]
  have ha := annealed_selectedAdaptiveCross V core root plane cutoff normal K hc p hinj hplane
  rw [Fintype.card_prod, Nat.cast_mul, ← pow_two]
  refine le_trans ?_ ha
  apply le_of_eq
  apply lintegral_congr
  intro η
  congr 1

end LorentzMirror.Affine.Raw
