module

public import Lorentz.ExposureEntrance

@[expose] public section

namespace Lorentz.Exposure

open Function MeasureTheory

/-- The before-activity test is determined by the oriented terminal trace. -/
theorem reachesCore_congr_trace {inside : Finset Vertex} (a : CutStub inside)
    {ω ω' : Config} (he : a.trace ω = a.trace ω') (core active : Set Vertex) :
    reachesCore a ω core active ↔ reachesCore a ω' core active := by
  suffices forward : ∀ {f g : Config}, a.trace f = a.trace g →
      reachesCore a f core active → reachesCore a g core active from
    ⟨forward he, forward he.symm⟩
  intro f g he ⟨n, hn, hprefix⟩
  have hn' : n < a.exitIndex f :=
    lt_of_not_ge fun hl ↦ a.head_exitIndex f (hprefix _ hl).1
  have heq (i : ℕ) (hi : i ≤ n) :
      (successor f)^[i] a.dart = (successor g)^[i] a.dart := by
    have hif : i < (a.trace f).length := by simp; omega
    have hig : i < (a.trace g).length := he ▸ hif
    have h := congrArg (fun l : List Dart ↦ l[i]?) he
    simpa [List.getElem?_eq_getElem hif, List.getElem?_eq_getElem hig, CutStub.trace_getElem] using h
  refine ⟨n, ?_, ?_⟩
  · rwa [← heq n le_rfl]
  · intro k hk
    rw [← heq k hk]
    exact hprefix k hk

private theorem measurableSet_reachesCore_fixed_field {Ω : Type*} [MeasurableSpace Ω]
    {inside : Finset Vertex} (a : CutStub inside) (ω : Config) (core : Set Vertex)
    (active : Ω → Set Vertex) (ha : ∀ x, MeasurableSet {σ | x ∈ active σ}) :
    MeasurableSet {σ | reachesCore a ω core (active σ)} := by
  simp only [reachesCore, Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.iUnion fun i ↦ MeasurableSet.inter ?_ ?_
  · by_cases h : ((successor ω)^[i] a.dart).head ∈ core <;> simp [h]
  · refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hin : MeasurableSet {σ : Ω | ((successor ω)^[k] a.dart).head ∈ inside} := by
      by_cases h : ((successor ω)^[k] a.dart).head ∈ inside <;> simp [h]
    exact hin.inter (ha _).compl

/-- The entrance event is measurable from the finite physical filling and
the measurable vertex-activity observations. -/
theorem measurableSet_reachesCore {Ω : Type*} [MeasurableSpace Ω] {inside : Finset Vertex}
    (a : CutStub inside) (field : Ω → Config) (hf : Measurable field) (core : Set Vertex)
    (active : Ω → Set Vertex) (ha : ∀ x, MeasurableSet {σ | x ∈ active σ}) :
    MeasurableSet {σ | reachesCore a (field σ) core (active σ)} := by
  let R (σ : Ω) (x : inside) := field σ x
  have hR : Measurable R := Measurable.of_eval fun x ↦ (measurable_pi_apply x.val).comp hf
  have he : {σ | reachesCore a (field σ) core (active σ)} =
      ⋃ z : inside → Pairing, (R ⁻¹' {z}) ∩
        {σ | reachesCore a (Adaptive.extendFilling inside z) core (active σ)} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    have htrace : a.trace (field σ) = a.trace (Adaptive.extendFilling inside (R σ)) :=
      (Adaptive.trace_eq_extendFilling_restrict (le_rfl : inside ⊆ inside) a (field σ)).symm
    constructor
    · exact fun h ↦ ⟨R σ, rfl, (reachesCore_congr_trace a htrace _ _).mp h⟩
    · rintro ⟨z, hz, h⟩
      subst z
      exact (reachesCore_congr_trace a htrace _ _).mpr h
  rw [he]
  exact MeasurableSet.iUnion fun z ↦ (hR (measurableSet_singleton z)).inter
    (measurableSet_reachesCore_fixed_field a _ core active ha)

theorem measurableSet_coreEntranceStarts_nonempty {Ω : Type*} [MeasurableSpace Ω]
    (inside : Finset Vertex) (field : Ω → Config) (hf : Measurable field) (core : Set Vertex)
    (active : Ω → Set Vertex) (ha : ∀ x, MeasurableSet {σ | x ∈ active σ}) :
    MeasurableSet {σ | (coreEntranceStarts inside (field σ) core (active σ)).Nonempty} := by
  classical
  have he : {σ | (coreEntranceStarts inside (field σ) core (active σ)).Nonempty} =
      ⋃ a : CutStub inside, {σ | reachesCore a (field σ) core (active σ)} := by
    ext σ
    simp [coreEntranceStarts, Finset.nonempty_def]
  rw [he]
  exact MeasurableSet.iUnion fun a ↦ measurableSet_reachesCore a field hf core active ha

end Lorentz.Exposure
