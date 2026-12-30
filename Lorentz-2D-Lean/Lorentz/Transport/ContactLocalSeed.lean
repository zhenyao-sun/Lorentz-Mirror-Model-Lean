module

public import Lorentz.Transport.ChosenTrial

@[expose] public section

namespace Lorentz.Transport

open Exposure MeasureTheory Filter Set ScaleParameterBudget ArmCollisionSums
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

/-- Factor a physical-field and clock test through the actual
independent local seeds. This compares the exact probabilities, even
though nomination seeds can depend on the field when they are read. -/
theorem chosenPhysicalClockEvent_localSeed (input : EnergyInput q hq n j)
    (box : Vertex) (radius : ℝ)
    (hcap : ∀ ω i, (∑ x ∈ (input.tile i).sites, (input.tile i).siteMass q input.mass ω x) ≤ 1)
    (event : Set (ExposureOutcome (Center q hq n j) input.sites)) (hevent : MeasurableSet event)
    (hloc : ∀ o o' : ExposureOutcome (Center q hq n j) input.sites,
      (∀ x, dist box.toPoint x.toPoint ≤ radius →
        fill input.sites input.exterior o.1 x = fill input.sites input.exterior o'.1 x) →
      (∀ i, dist box.toPoint (tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint ≤ radius →
        o.2.2 (.inl i) = o'.2.2 (.inl i) ∧ o.2.2 (.inr i) = o'.2.2 (.inr i)) →
      (o ∈ event ↔ o' ∈ event)) :
    let localSeed := chosenTrialSeed input box radius
    let localLaw := Measure.pi fun k : {k // localSeed k} ↦
      resamplingCoordinateLaw input.tile q hq input.mass input.exterior hcap k.val
    let LSeeds := (k : {k // localSeed k}) → ResamplingCoordinate.value input.tile k.val
    let split := MeasurableEquiv.piEquivPiSubtypeProd (ResamplingCoordinate.value input.tile) localSeed
    let decode := readResamplingSample input.exterior ∘ resamplingSampleEquiv input.tile ∘ split.symm
    ∃ bad : Set LSeeds, MeasurableSet bad ∧
      localLaw bad = finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap event ∧
      ∀ p, decode p ∈ event ↔ p.1 ∈ bad := by
  classical
  intro localSeed localLaw LSeeds split decode
  let RSeeds := (k : {k // ¬ localSeed k}) → ResamplingCoordinate.value input.tile k.val
  let outsideLaw : Measure RSeeds := Measure.pi fun k : {k // ¬ localSeed k} ↦
    resamplingCoordinateLaw input.tile q hq input.mass input.exterior hcap k.val
  let : ∀ z : {z // ¬localSeed z},
      IsProbabilityMeasure (resamplingCoordinateLaw input.tile q hq input.mass input.exterior hcap z.val) :=
    fun _ ↦ inferInstance
  have huniv : outsideLaw Set.univ ≠ 0 := by simp [outsideLaw]
  have hseed : (Set.univ : Set RSeeds).Nonempty := by
    by_contra h
    exact huniv (by rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty])
  obtain ⟨outside,_⟩ := hseed
  let bad : Set LSeeds := (fun l ↦ decode (l,outside)) ⁻¹' event
  have hm : Measurable decode := (measurable_readResamplingSample input.exterior).comp
    ((resamplingSampleEquiv input.tile).measurable.comp split.symm.measurable)
  have hbad : MeasurableSet bad := (hm.comp (measurable_id.prodMk measurable_const)) hevent
  have heq (p : LSeeds × RSeeds) : decode p ∈ event ↔ p.1 ∈ bad := by
    apply hloc (decode p) (decode (p.1,outside))
    · intro x hx
      by_cases h : x ∈ input.sites
      · let v : input.sites := ⟨x,h⟩
        let z : ResamplingCoordinate (Center q hq n j) input.sites := .inl v
        have hf : localSeed z := hx
        simp only [fill,dif_pos h]
        change split.symm p z = split.symm (p.1,outside) z
        change (Equiv.piEquivPiSubtypeProd localSeed (ResamplingCoordinate.value input.tile)).symm p z =
          (Equiv.piEquivPiSubtypeProd localSeed (ResamplingCoordinate.value input.tile)).symm (p.1,outside) z
        simp only [Equiv.piEquivPiSubtypeProd_symm_apply,dite_eq_left hf]
      · simp [fill_visible _ _ _ h]
    · intro i hi
      have he (k : Center q hq n j ⊕ Center q hq n j)
          (hk : localSeed (.inr (.inr k))) : (decode p).2.2 k = (decode (p.1,outside)).2.2 k := by
        let z : ResamplingCoordinate (Center q hq n j) input.sites := .inr (.inr k)
        have hz : localSeed z := hk
        change (Equiv.piEquivPiSubtypeProd localSeed (ResamplingCoordinate.value input.tile)).symm p z =
          (Equiv.piEquivPiSubtypeProd localSeed (ResamplingCoordinate.value input.tile)).symm (p.1,outside) z
        simp only [Equiv.piEquivPiSubtypeProd_symm_apply,dite_eq_left hz]
      exact ⟨he (.inl i) hi,he (.inr i) hi⟩
  have hmap := exposureLaw_from_resamplingBlocks input.sites input.tile q hq input.mass input.exterior hcap localSeed
  have hprod : decode ⁻¹' event = bad ×ˢ Set.univ := by
    ext p
    simpa only [Set.mem_preimage,Set.mem_prod,Set.mem_univ,and_true] using heq p
  refine ⟨bad,hbad,?_,heq⟩
  rw [← show (localLaw.prod outsideLaw).map decode = _ from hmap,
    Measure.map_apply hm hevent,hprod,Measure.prod_prod,measure_univ,mul_one]

end Lorentz.Transport
