import LorentzMirror.Escape.Retention.ClippedProbeSimultaneousDefects

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory ProbabilityTheory ClippedProbeScale
open scoped Classical BigOperators ProbabilityTheory ENNReal

variable {I : Type*} [Fintype I] [Nonempty I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}

private theorem exteriorLink_injective :
    Function.Injective (fun R : ClippedUnionExterior (width := width) lower positive => R.link) := by
  intro r s h
  cases r
  cases s
  cases h
  rfl

private theorem physicalExterior_cell_measurable (ambient : Finset (Site d))
    (hgeom : Function.Injective (batchPhysical (width := width) (lower := lower) (positive := positive)))
    (r : ClippedUnionExterior (width := width) lower positive) :
    MeasurableSet {ω | (fromPhysicalExterior lower positive ω ambient hgeom).link = r.link} := by
  let ext (v : ambient → Matching d) (z : Site d) :=
    if hz : z ∈ ambient then v ⟨z,hz⟩ else Matching.straight d
  let A := {v | (fromPhysicalExterior lower positive (ext v) ambient hgeom).link = r.link}
  have h : {ω | (fromPhysicalExterior lower positive ω ambient hgeom).link = r.link} =
      ambient.restrict ⁻¹' A := by
    ext ω
    have he : (fromPhysicalExterior lower positive ω ambient hgeom).link =
        (fromPhysicalExterior lower positive (ext (ambient.restrict ω)) ambient hgeom).link := by
      apply fromPhysicalExterior_congr lower positive hgeom
      intro x hx _
      have hx' : x ∈ ambient := hx
      simp [ext,hx',Finset.restrict_def]
    exact ⟨fun hh => he.symm.trans hh,fun hh => he.trans hh⟩
  rw [h]
  exact ambient.measurable_restrict MeasurableSet.of_discrete

/-- For a prescribed subfamily and prescribed starting planes,
the joint event of sufficiently many actual exterior arms and all
plane defects has the same original-mass bound as each conditioned
exterior cell. The exterior is summed out with its own probabilities. -/
theorem measure_armedSimultaneousDefects_le
    {p κ : ℝ} {k : ℕ} (hd : 3 ≤ d) (hκ : 0 < κ) (hH : 4 ≤ logDensity p)
    (scale : Admissible d k κ 1 p) (ambient : Finset (Site d))
    (hgeom : Function.Injective (batchPhysical (width := width) (lower := lower) (positive := positive)))
    (start : I → Fin (box p) × Fin (box p) → FlightVelocity width)
    (budget : ∀ runs marks spent : ℕ, runs ≤ trials p (Fintype.card I) →
      marks < abortThreshold p (Fintype.card I) → spent ≤ trials p (Fintype.card I)*horizon p →
       2*((marks*(2*d)+2*runs)*(box p/4+1)+spent) ≤ rowCap p*Fintype.card I*(box p/4+1)) :
    environmentLaw d p {ω | ∃ geom : BatchGeometry
        (fromPhysicalExterior lower positive ω ambient hgeom) k p κ,
      geom.start = start ∧ (fromPhysicalExterior lower positive ω ambient hgeom).allBatchDefects
        geom (p^(1/5:ℝ)) ω} ≤ ENNReal.ofReal (Real.exp (-(Fintype.card I:ℝ)*logDensity p^8)) := by
  let R := ClippedUnionExterior (width := width) lower positive
  haveI : Finite R := Finite.of_injective _ exteriorLink_injective
  let μ := environmentLaw d p
  let exterior (ω : Environment d) : R := fromPhysicalExterior lower positive ω ambient hgeom
  let cell (r : R) := {ω | (exterior ω).link = r.link}
  let target := {ω | ∃ geom : BatchGeometry (exterior ω) k p κ,
    geom.start = start ∧ (exterior ω).allBatchDefects geom (p^(1/5:ℝ)) ω}
  let q := ENNReal.ofReal (Real.exp (-(Fintype.card I:ℝ)*logDensity p^8))
  let pieces (r : R) := target ∩ cell r
  have hmeas (r : R) : MeasurableSet (cell r) := physicalExterior_cell_measurable ambient hgeom r
  have hdis : Pairwise fun r s : R => Disjoint (cell r) (cell s) := by
    intro r s hne
    exact Set.disjoint_left.mpr fun ω hr hs => hne (exteriorLink_injective (hr.symm.trans hs))
  have huni : ⋃ r, cell r = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
    exact ⟨exterior ω,rfl⟩
  have ht : ⋃ r, pieces r = target := by
    ext ω
    simp only [Set.mem_iUnion,Set.mem_inter_iff,pieces]
    constructor
    · rintro ⟨r,ht,_⟩
      exact ht
    · intro ht
      exact ⟨exterior ω,ht,rfl⟩
  have hle (r : R) : μ (pieces r) ≤ μ (cell r)*q := by
    by_cases hz : μ (cell r) = 0
    · rw [hz,zero_mul]
      exact le_of_eq (measure_mono_null Set.inter_subset_right hz)
    by_cases hg : ∃ g : BatchGeometry r k p κ, g.start = start
    · obtain ⟨g,hg⟩ := hg
      let D := {ω | r.allBatchDefects g (p^(1/5:ℝ)) ω}
      have hsub : pieces r ⊆ cell r ∩ D := by
        rintro ω ⟨⟨g',hg',hd'⟩,hr⟩
        refine ⟨hr,?_⟩
        have hr' : exterior ω = r := exteriorLink_injective hr
        have hfixed : ∀ j, planeProbeDefect (exterior ω).exteriorLinks
            (batchPhysical (lower := lower) (positive := positive)) ω
            (fun u => ((start j u).1,(start j u).2.opposite)) (p^(1/5:ℝ)) := by
          simpa only [allBatchDefects,hg'] using hd'
        rw [hr'] at hfixed
        change r.allBatchDefects g (p^(1/5:ℝ)) ω
        simpa only [allBatchDefects,hg] using hfixed
      have hh := r.simultaneousBatchDefects_cond_physicalExterior_le g hd hκ hH scale ambient hz budget
      have hcond : μ (cell r ∩ D) ≤ μ (cell r)*q := by
        change (μ[|cell r]) D ≤ q at hh
        rw [cond_apply (hmeas r)] at hh
        calc
          _ = μ (cell r)*((μ (cell r))⁻¹*μ (cell r ∩ D)) := by
            rw [← mul_assoc,ENNReal.mul_inv_cancel hz (measure_ne_top μ _),one_mul]
          _ ≤ _ := by gcongr
      exact (measure_mono hsub).trans hcond
    · have hzero : pieces r = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro ω ⟨⟨g,hg',_⟩,hr⟩
        have hr' : exterior ω = r := exteriorLink_injective hr
        have hex : ∃ g : BatchGeometry (exterior ω) k p κ, g.start = start := ⟨g,hg'⟩
        rw [hr'] at hex
        exact hg hex
      rw [hzero,measure_empty]
      exact zero_le
  change μ target ≤ q
  rw [← ht]
  calc
    _ ≤ ∑' r, μ (pieces r) := measure_iUnion_le _
    _ ≤ ∑' r, μ (cell r)*q := ENNReal.tsum_le_tsum hle
    _ = q := by
      rw [ENNReal.tsum_mul_right,← measure_iUnion hdis hmeas,huni,measure_univ,one_mul]

end LorentzMirror.Retention.ClippedUnionExterior
