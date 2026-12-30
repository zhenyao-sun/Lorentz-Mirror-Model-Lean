module

public import Lorentz.Transport.InsertionLaw

@[expose] public section

namespace Lorentz.Transport

open Exposure MeasureTheory Set Function
open scoped Classical ENNReal

/-- A discrete atom of the sampled insertion law. The retained set is
part of the atom, while timestamps remain continuously distributed. -/
structure InsertionLawAtom {ι : Type*} (tile : ι → NominationTile) (sites : Finset Vertex) where
  field : sites → Pairing
  nominee : (i : ι) → Option (tile i).sites
  retained : Finset ι
  support : ∀ i ∉ retained, nominee i = none

noncomputable instance {ι : Type*} [Fintype ι] (tile : ι → NominationTile)
    (sites : Finset Vertex) : Fintype (InsertionLawAtom tile sites) :=
  Fintype.ofEquiv {p : (sites → Pairing) × (((i : ι) → Option (tile i).sites) × Finset ι) //
    ∀ i ∉ p.2.2, p.2.1 i = none}
    ⟨fun p ↦ ⟨p.val.1,p.val.2.1,p.val.2.2,p.property⟩,
     fun a ↦ ⟨(a.field,a.nominee,a.retained),a.support⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

def InsertionLawAtom.nomination {ι : Type*} {tile : ι → NominationTile} {sites : Finset Vertex}
    (a : InsertionLawAtom tile sites) (i : ι) : Option Vertex :=
  (a.nominee i).map Subtype.val

private theorem InsertionLawAtom.nomination_support {ι : Type*} {tile : ι → NominationTile}
    {sites : Finset Vertex} (a : InsertionLawAtom tile sites) :
    ∀ i ∉ a.retained, a.nomination i = none := by
  intro i hi
  simp [InsertionLawAtom.nomination,a.support i hi]

/-- The clock chart keeps the same field and nominations throughout. -/
def InsertionLawAtom.chart {ι : Type*} {tile : ι → NominationTile} {sites : Finset Vertex} (a : InsertionLawAtom tile sites)
    (t : ι ⊕ ι → ℝ) : ExposureOutcome ι sites :=
  (a.field,a.nomination,t)

theorem InsertionLawAtom.measurable_chart {ι : Type*} {tile : ι → NominationTile} {sites : Finset Vertex} (a : InsertionLawAtom tile sites) :
    Measurable a.chart := measurable_const.prodMk (measurable_const.prodMk measurable_id)

/-- The atom sees its complete retained clock mask. -/
noncomputable def InsertionLawAtom.clockFiber {ι : Type*} [Fintype ι] {tile : ι → NominationTile} {sites : Finset Vertex}
    (a : InsertionLawAtom tile sites) (S : ℝ) : Set (ι ⊕ ι → ℝ) :=
  {t | insertionRetainedCenters S t = a.retained}

theorem InsertionLawAtom.measurableSet_clockFiber {ι : Type*} [Fintype ι] {tile : ι → NominationTile} {sites : Finset Vertex}
    (a : InsertionLawAtom tile sites) (S : ℝ) : MeasurableSet (a.clockFiber S) := by
  letI : MeasurableSpace (Finset ι) := ⊤
  letI : MeasurableSingletonClass (Finset ι) := ⟨fun _ ↦ trivial⟩
  exact (measurable_insertionRetainedCenters S) (measurableSet_singleton a.retained)

private def InsertionLawAtom.event {ι : Type*} [Fintype ι] {tile : ι → NominationTile} {sites : Finset Vertex}
    (a : InsertionLawAtom tile sites) (S : ℝ) : Set (ExposureOutcome ι sites) :=
  {a.field} ×ˢ ({a.nomination} ×ˢ a.clockFiber S)

/-- Recombine all retained-center atoms in the true completed-output
law. This sums over the actual physical filling and nominations and
only their own measurable clock fibers. -/
theorem insertionSampledLaw_eq_sum_atom_charts {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (S : ℝ) :
    (finiteExposureLaw sites exterior tile q hq mass hcap).map (insertionSampledOutcome S) =
      Measure.sum fun a : InsertionLawAtom tile sites ↦
        Measure.map a.chart (insertionAtomWeight exterior tile q mass a.retained a.field a.nomination •
          (clockLaw ι).restrict (a.clockFiber S)) := by
  classical
  let μ := finiteExposureLaw sites exterior tile q hq mass hcap
  let ν := μ.map (insertionSampledOutcome S)
  let E (a : InsertionLawAtom tile sites) := a.event S
  have hE (a : InsertionLawAtom tile sites) : MeasurableSet (E a) :=
    (measurableSet_singleton _).prod ((measurableSet_singleton _).prod (a.measurableSet_clockFiber S))
  have hpair : Pairwise (Disjoint on E) := by
    intro a b hne
    apply Set.disjoint_left.mpr
    intro o ho hp
    obtain ⟨ha,han,haf⟩ := ho
    obtain ⟨hb,hbn,hbf⟩ := hp
    apply hne
    have hf : a.field = b.field := (Set.mem_singleton_iff.mp ha).symm.trans (Set.mem_singleton_iff.mp hb)
    have hn : a.nomination = b.nomination :=
      (Set.mem_singleton_iff.mp han).symm.trans (Set.mem_singleton_iff.mp hbn)
    have hr : a.retained = b.retained := (show insertionRetainedCenters S o.2.2 = a.retained from haf).symm.trans hbf
    have hn' : a.nominee = b.nominee := by
      funext i
      exact Option.map_injective Subtype.val_injective (congrFun hn i)
    cases a
    cases b
    cases hf
    cases hn'
    cases hr
    rfl
  have he : ∀ᵐ o ∂μ, insertionSampledOutcome S o ∈ ⋃ a, E a := by
    filter_upwards [finiteExposureLaw_ae_mem_tile sites exterior tile q hq mass hcap] with o ho
    let R := insertionRetainedCenters S o.2.2
    let nom := retainInsertionNominations R o.2.1
    have hn (i : ι) (hi : i ∉ R) : nom i = none := by simp [nom,retainInsertionNominations,hi]
    have htile (i : ι) (x : Vertex) (hx : x ∈ nom i) : x ∈ (tile i).sites := by
      by_cases hi : i ∈ R
      · exact ho i x (by simpa [nom,retainInsertionNominations,hi] using hx)
      · simp [hn i hi] at hx
    let lift i := (nom i).pmap Subtype.mk (htile i)
    have hnom (i : ι) : (lift i).map Subtype.val = nom i := by
      unfold lift
      simp [Option.map_pmap,Option.pmap_eq_map]
    let a : InsertionLawAtom tile sites := ⟨o.1,lift,R,fun i hi ↦ by
      have hh := (hnom i).trans (hn i hi)
      simpa using hh⟩
    exact Set.mem_iUnion.mpr ⟨a,rfl,(funext hnom).symm,rfl⟩
  have hsupp : ∀ᵐ o ∂ν, o ∈ ⋃ a, E a :=
    (ae_map_iff (measurable_insertionSampledOutcome S).aemeasurable
      (MeasurableSet.iUnion hE)).mpr he
  change ν = _
  rw [← Measure.restrict_eq_self_of_ae_mem hsupp,Measure.restrict_iUnion hpair hE]
  congr 1
  funext a
  exact insertionSampledLaw_atom_measure sites exterior tile q hq mass hcap S a.retained a.field
    a.nomination a.nomination_support (a.clockFiber S) (a.measurableSet_clockFiber S) (fun _ h ↦ h)

/-- Integrate the actual insertion output weight by finite discrete
atoms and continuous clock sections, including all empty nominations. -/
theorem lintegral_insertionSampledLaw_atoms {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (S : ℝ) (f : ExposureOutcome ι sites → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ o, f o ∂((finiteExposureLaw sites exterior tile q hq mass hcap).map (insertionSampledOutcome S))) =
      ∑ a : InsertionLawAtom tile sites,
        insertionAtomWeight exterior tile q mass a.retained a.field a.nomination *
        ∫⁻ t in a.clockFiber S, f (a.chart t) ∂clockLaw ι := by
  rw [insertionSampledLaw_eq_sum_atom_charts sites exterior tile q hq mass hcap S,
    lintegral_sum_measure,tsum_fintype]
  exact Finset.sum_congr rfl (fun a _ ↦ by
    rw [lintegral_map hf a.measurable_chart,lintegral_smul_measure,smul_eq_mul])

end Lorentz.Transport
