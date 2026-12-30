import LorentzMirror.Affine.ErasedCircuits
import LorentzMirror.Affine.ExteriorForcing

open MeasureTheory ProbabilityTheory Set

namespace LorentzMirror.Affine

open Moments

namespace CutVolume

variable {d : ℕ} (V : Moments.CutVolume d)

/-- A closed chain of erased links with at most one prescribed pair at each
forced site leads to an actual inactive incidence. Conditional on a fixed
compatible exterior report and the marks at the forced sites, the defect
has at least the full prescribed-pair probability. Unused erased sites
need no prescribed matching. -/
theorem inactive_incidence_probability_of_chain (ω : Environment d)
    (erased inside outside : Finset (Site d)) (hdisj : Disjoint inside outside)

    (report : Set (outside → Bool × Matching d)) (hm : MeasurableSet report)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hpos : Retention.markedEnvironmentLaw d p (outside.restrict ⁻¹' report) ≠ 0)
    (hreport : ∀ z : Site d → Bool × Matching d, outside.restrict z ∈ report →
      ∀ x ∈ V.sites, x ∉ erased → (z x).2 = ω x)
    (entry exit : inside → Port d) (hne : ∀ x, exit x ≠ entry x)
    (links : Finset (ErasedLink V ω erased))
    (hsite : ∀ e ∈ links, ∀ t : V.Terminal, e.val ≠ .inr t)
    (hchain : ∀ e ∈ links, ∃ (x : inside) (hx : x.val ∈ V.sites) (e' : ErasedLink V ω erased), e' ∈ links ∧
      ((erasedAlternating V ω erased).opposite e).val = .inl (⟨x.val, hx⟩, entry x) ∧
      e'.val = .inl (⟨x.val, hx⟩, exit x))
    {e : ErasedLink V ω erased} (he : e ∈ links) :
    let μ := cond (Retention.markedEnvironmentLaw d p) (outside.restrict ⁻¹' report)
    let marks : Set (Site d → Bool × Matching d) := {z | ∀ x : inside, (z x).1 = true}
    (1 / (2 * (d : ℝ) - 1)) ^ inside.card ≤
      ((cond μ marks) {z | ¬ V.Active (fun x => (z x).2) e.val}).toReal := by
  let original := Retention.markedEnvironmentLaw d p
  let exterior : Set (Site d → Bool × Matching d) := outside.restrict ⁻¹' report
  let μ := cond original exterior
  let marks : Set (Site d → Bool × Matching d) := {z | ∀ x : inside, (z x).1 = true}
  let forced : Set (Site d → Bool × Matching d) :=
    {z | ∀ x : inside, (z x).2 (entry x) = exit x}
  let defect : Set (Site d → Bool × Matching d) := {z | ¬ V.Active (fun x => (z x).2) e.val}
  change _ ≤ ((cond μ marks) defect).toReal
  have hmarks : MeasurableSet marks := by
    have heq : marks = ⋂ x : inside, {z : Site d → Bool × Matching d | (z x).1 = true} := by
      ext z
      simp [marks]
    rw [heq]
    exact MeasurableSet.iInter fun x =>
      (measurable_fst.comp (measurable_pi_apply x.val)) (measurableSet_singleton true)
  letI : IsFiniteMeasure original := by unfold original Retention.markedEnvironmentLaw; infer_instance
  have hExterior : MeasurableSet exterior := outside.measurable_restrict hm
  have hs : ∀ᵐ z ∂cond μ marks, z ∈ exterior := by
    change ∀ᵐ z ∂cond (cond original exterior) marks, z ∈ exterior
    rw [cond_cond_eq_cond_inter hExterior hmarks]
    exact (ae_cond_mem (hExterior.inter hmarks)).mono fun _ hz => hz.1
  have hsub : ∀ᵐ z ∂cond μ marks, z ∈ forced → z ∈ defect := by
    filter_upwards [hs] with z hz hforcing
    change outside.restrict z ∈ report at hz
    have hf : ∀ x : inside, (z x).2 (entry x) = exit x := hforcing
    apply erased_links_inactive V ω (fun x => (z x).2) erased (hreport z hz) links hsite _ he
    intro q hq
    obtain ⟨x, hx, q', hq', hport, hnext⟩ := hchain q hq
    refine ⟨q', hq', ?_⟩
    rw [hport, hnext]
    simp [Moments.CutVolume.scatter, hf x]
  rw [← forcing_pairs_given_exterior_and_marks inside outside hdisj report hm hp hp1 hpos
    entry exit hne]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)

end CutVolume

end LorentzMirror.Affine
