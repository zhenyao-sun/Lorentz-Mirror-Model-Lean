module

public import Lorentz.UniqueRay.Flags

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

abbrev InsideFlags (sites : Finset Vertex) := ↥sites → Pairing × Bool
abbrev OutsideFlags (sites : Finset Vertex) := (↥(↑sites : Set Vertex)ᶜ) → Pairing × Bool

def insideFlags (sites : Finset Vertex) (ω : FlaggedConfig) : InsideFlags sites := fun x ↦ ω x

def outsideFlags (sites : Finset Vertex) (ω : FlaggedConfig) : OutsideFlags sites := fun x ↦ ω x

def joinFlags (sites : Finset Vertex) (j : OutsideFlags sites × InsideFlags sites) :
    FlaggedConfig := fun x ↦ if hx : x ∈ sites then j.2 ⟨x, hx⟩ else j.1 ⟨x, hx⟩

theorem measurable_insideFlags (sites : Finset Vertex) : Measurable (insideFlags sites) :=
  Measurable.of_eval fun x ↦ measurable_pi_apply (x : Vertex)

theorem measurable_outsideFlags (sites : Finset Vertex) : Measurable (outsideFlags sites) :=
  Measurable.of_eval fun x ↦ measurable_pi_apply (x : Vertex)

theorem measurable_joinFlags (sites : Finset Vertex) : Measurable (joinFlags sites) := by
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ sites
  · simpa [joinFlags, hx, Function.comp_def] using
      (measurable_pi_apply (⟨x, hx⟩ : ↥sites) (X := fun _ ↦ Pairing × Bool)).comp measurable_snd
  · simpa [joinFlags, hx, Function.comp_def] using
      (measurable_pi_apply (⟨x, hx⟩ : ↥(↑sites : Set Vertex)ᶜ)
        (X := fun _ ↦ Pairing × Bool)).comp measurable_fst

theorem joinFlags_split (sites : Finset Vertex) (ω : FlaggedConfig) :
    joinFlags sites (outsideFlags sites ω, insideFlags sites ω) = ω := by
  funext x
  by_cases hx : x ∈ sites <;> simp [joinFlags, insideFlags, outsideFlags, hx]

noncomputable def insideFlagWeight (q rate : ℝ) (sites : Finset Vertex) (p : InsideFlags sites) : ℝ≥0∞ :=
  ∏ x : ↥sites, ENNReal.ofReal (flagMass q rate (p x).1 (p x).2)

theorem flaggedLaw_inside_singleton (q rate : ℝ) (sites : Finset Vertex)
    (hq : 0 < q ∧ q < 1) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal) (p : InsideFlags sites) :
    ((flaggedLaw q rate sites hq hrate hsmall).map (insideFlags sites)) {p} =
      insideFlagWeight q rate sites p := by
  let pattern := joinFlags sites ((fun _ ↦ (.straight, false)), p)
  have hEq : insideFlags sites ⁻¹' {p} =
      Set.pi (↑sites : Set Vertex) (fun x ↦ {pattern x}) := by
    ext ω
    constructor
    · intro hp x hx
      have he : insideFlags sites ω = p := hp
      change ω x = pattern x
      have hx' : x ∈ sites := hx
      rw [show pattern x = p ⟨x, hx⟩ by simp [pattern, joinFlags, hx']]
      exact congrFun he ⟨x, hx⟩
    · intro hp
      change insideFlags sites ω = p
      funext x
      simpa [pattern, joinFlags, insideFlags, x.property] using hp x x.property
  rw [Measure.map_apply (measurable_insideFlags sites) (measurableSet_singleton p), hEq,
    flaggedLaw_cylinder q rate sites hq hrate hsmall sites pattern,
    insideFlagWeight, ← Finset.prod_coe_sort]
  apply Finset.prod_congr rfl
  intro x _
  simp [pattern, joinFlags, x.property]

/-- Disintegrate a joint iid event over the exterior without conditioning
on null singletons. The sectional mass is a finite weighted sum over
joint physical pairings and flag fillings. -/
theorem flaggedLaw_integrate_finite_fills (q rate : ℝ) (sites : Finset Vertex)
    (hq : 0 < q ∧ q < 1) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal)
    {E : Set FlaggedConfig} (hE : MeasurableSet E) :
    let μ := flaggedLaw q rate sites hq hrate hsmall
    μ E = ∫⁻ outside, ∑ p ∈ Finset.univ.filter (fun p ↦ joinFlags sites (outside, p) ∈ E),
        insideFlagWeight q rate sites p ∂μ.map (outsideFlags sites) := by
  intro μ
  let out := outsideFlags sites
  let ins := insideFlags sites
  let joint (ω : FlaggedConfig) := (out ω, ins ω)
  have hm : Measurable joint := (measurable_outsideFlags sites).prodMk (measurable_insideFlags sites)
  let : IsProbabilityMeasure μ := by
    dsimp only [μ]
    unfold flaggedLaw
    infer_instance
  have hind : out ⟂ᵢ[μ] ins :=
    (flaggedLaw_indep_inside_outside q rate sites hq hrate hsmall (↑sites : Set Vertex)).symm
  have hProd : μ.map joint = (μ.map out).prod (μ.map ins) :=
    hind.map_prod_eq_prod_map_map (measurable_outsideFlags sites).aemeasurable
      (measurable_insideFlags sites).aemeasurable
  let B := joinFlags sites ⁻¹' E
  have hB : MeasurableSet B := hE.preimage (measurable_joinFlags sites)
  have hEq : joint ⁻¹' B = E := by
    ext ω
    change joinFlags sites (outsideFlags sites ω, insideFlags sites ω) ∈ E ↔ ω ∈ E
    rw [joinFlags_split]
  have hprob : μ E = (μ.map joint) B := by rw [Measure.map_apply hm hB, hEq]
  rw [hprob, hProd, Measure.prod_apply hB]
  apply lintegral_congr
  intro outside
  let fills := Finset.univ.filter fun p ↦ joinFlags sites (outside, p) ∈ E
  have hsection : Prod.mk outside ⁻¹' B = (↑fills : Set (InsideFlags sites)) := by
    ext p
    simp [B, fills]
  rw [hsection, ← MeasureTheory.sum_measure_singleton]
  exact Finset.sum_congr rfl fun p _ ↦ flaggedLaw_inside_singleton q rate sites hq hrate hsmall p


/-- The exterior is good if every physical filling of the window has
a unique double ray. The exterior flag coordinates are irrelevant. -/
def GoodFlagExterior (sites : Finset Vertex) (out : OutsideFlags sites) : Prop :=
  ∀ p : Filling sites, HasUniqueDoubleRay (fill sites p (fun x ↦ (out x).1))

theorem measurableSet_goodFlagExterior (sites : Finset Vertex) :
    MeasurableSet {out | GoodFlagExterior sites out} := by
  have he : {out | GoodFlagExterior sites out} = ⋂ p : Filling sites,
      (fun out : OutsideFlags sites ↦ fill sites p (fun x ↦ (out x).1)) ⁻¹'
        {ω | HasUniqueDoubleRay ω} := by
    ext out
    simp [GoodFlagExterior]
  rw [he]
  exact MeasurableSet.iInter fun p ↦ measurableSet_hasUniqueDoubleRay.preimage
    ((measurable_fill sites p).comp (Measurable.of_eval fun _ ↦
      measurable_fst.comp (measurable_pi_apply _)))

theorem LastRayHypotheses.ae_goodFlagExterior {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) (rate : ℝ) (sites : Finset Vertex) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal) :
    ∀ᵐ out ∂(flaggedLaw q rate sites hq hrate hsmall).map (outsideFlags sites),
      GoodFlagExterior sites out := by
  apply (ae_map_iff (measurable_outsideFlags sites).aemeasurable
    (measurableSet_goodFlagExterior sites)).mpr
  let physical (ω : FlaggedConfig) : Config := fun x ↦ (ω x).1
  have hm : Measurable physical := Measurable.of_eval fun x ↦
    measurable_fst.comp (measurable_pi_apply x)
  have hE : MeasurableSet {ω : Config | ∀ p : Filling sites,
      HasUniqueDoubleRay (fill sites p ((↑sites : Set Vertex)ᶜ.domRestrict ω))} := by
    have he : {ω : Config | ∀ p : Filling sites,
        HasUniqueDoubleRay (fill sites p ((↑sites : Set Vertex)ᶜ.domRestrict ω))} =
        ⋂ p : Filling sites, (fun ω : Config ↦ fill sites p ((↑sites : Set Vertex)ᶜ.domRestrict ω)) ⁻¹'
          {ω | HasUniqueDoubleRay ω} := by
      ext ω
      simp
    rw [he]
    exact MeasurableSet.iInter fun p ↦ measurableSet_hasUniqueDoubleRay.preimage
      ((measurable_fill sites p).comp (Measurable.of_eval fun x ↦ measurable_pi_apply (x : Vertex)))
  exact (ae_map_iff hm.aemeasurable hE).mp
    (by
      rw [show (flaggedLaw q rate sites hq hrate hsmall).map physical = iidLaw q hq from
        flaggedLaw_physical_marginal q rate sites hq hrate hsmall]
      exact h.ae_unique_every_filling sites)

end Lorentz.UniqueRay
