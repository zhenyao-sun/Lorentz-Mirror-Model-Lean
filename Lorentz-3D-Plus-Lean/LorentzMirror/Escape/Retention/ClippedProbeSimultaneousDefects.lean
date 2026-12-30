import LorentzMirror.Escape.Retention.ClippedProbeSeededAbort
import LorentzMirror.Escape.Retention.ClippedProbeSeededLower
import LorentzMirror.Escape.Retention.ClippedProbeDefectScale

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory ProbabilityTheory LorentzMirror.Escape.Coefficient ClippedProbeScale
open scoped Classical BigOperators ProbabilityTheory ENNReal

variable {I : Type*} [Fintype I] [Nonempty I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)
variable {p κ : ℝ} {k : ℕ} (geom : BatchGeometry report k p κ)

theorem allBatchDefects_congr_on_interior {ρ : ℝ} {ω ξ : Environment d}
    (h : ∀ z ∈ clippedUnionInteriorFinset (width := width) lower positive, ξ z = ω z) :
    report.allBatchDefects geom ρ ξ ↔ report.allBatchDefects geom ρ ω := by
  let phys := batchPhysical (width := width) (lower := lower) (positive := positive)
  let ω' (z : Site d) : MarkedSite d := (false,ω z)
  let ξ' (z : Site d) : MarkedSite d := (false,ξ z)
  have hplane (j : I) :
      planeCircuitSites report.exteriorLinks phys ξ
        (fun u => ((geom.start j u).1,(geom.start j u).2.opposite)) =
      planeCircuitSites report.exteriorLinks phys ω
        (fun u => ((geom.start j u).1,(geom.start j u).2.opposite)) := by
    unfold planeCircuitSites
    refine Finset.filter_congr fun u _ => ?_
    let x := geom.start j u
    rw [report.frozenProbeCircuit_iff_query geom.chart ξ x,report.frozenProbeCircuit_iff_query geom.chart ω x]
    refine exists_congr fun n => and_congr_right fun _ => ?_
    have hf : ∀ z ∈ report.batchKnown ω' {x} n, ξ' z = ω' z := fun z hz =>
      congrArg (fun m => (false,m)) (h z (report.batchKnown_subset_inside ω' {x} n hz))
    rw [← report.batchState_congr_on_record hf (Finset.mem_singleton_self x) (le_refl n)]
  unfold allBatchDefects
  refine forall_congr' fun j => ?_
  unfold planeProbeDefect
  rw [show planeCircuitSites report.exteriorLinks phys ξ
    (fun u => ((geom.start j u).1,(geom.start j u).2.opposite)) =
      planeCircuitSites report.exteriorLinks phys ω
        (fun u => ((geom.start j u).1,(geom.start j u).2.opposite)) from hplane j]

theorem allBatchDefects_marked_measurable (ρ : ℝ) :
    MeasurableSet {η : MarkedEnvironment d | report.allBatchDefects geom ρ (fun z => (η z).2)} := by
  let f (η : MarkedEnvironment d) : Bool := decide (report.allBatchDefects geom ρ (fun z => (η z).2))
  have hf : Measurable f := by
    apply measurable_of_interior_congr (width := width) (lower := lower) (positive := positive)
    intro η ξ he
    have hh := report.allBatchDefects_congr_on_interior (ρ := ρ) geom
      (fun z hz => congrArg Prod.snd (he z hz))
    unfold f
    rw [propext hh]
  convert hf (measurableSet_singleton true) using 1
  ext η
  simp [f]

theorem allBatchDefects_measurable (ρ : ℝ) : MeasurableSet {ω | report.allBatchDefects geom ρ ω} := by
  let lift (ω : Environment d) (z : Site d) : MarkedSite d := (false,ω z)
  have hlift : Measurable lift :=
    Measurable.of_eval fun z => measurable_const.prodMk (measurable_pi_apply z)
  exact hlift (report.allBatchDefects_marked_measurable geom ρ)

/-- The physical simultaneous-defect estimate under the original
matching field with a fixed erased exterior. The upper bound accounts
separately for actual marked aborts of the same seeded experiment. -/
theorem simultaneousBatchDefects_le
    (hd : 3 ≤ d) (hκ : 0 < κ) (hH : 4 ≤ logDensity p)
    (scale : Admissible d k κ 1 p)
    (budget : ∀ runs marks spent : ℕ, runs ≤ trials p (Fintype.card I) →
      marks < abortThreshold p (Fintype.card I) → spent ≤ trials p (Fintype.card I)*horizon p →
       2*((marks*(2*d)+2*runs)*(box p/4+1)+spent) ≤ rowCap p*Fintype.card I*(box p/4+1)) :
    environmentLaw d p {ω | report.allBatchDefects geom (p^(1/5:ℝ)) ω} ≤
      ENNReal.ofReal (Real.exp (-(Fintype.card I:ℝ)*logDensity p ^ 8)) := by
  let μ := markedEnvironmentLaw d p
  haveI : IsProbabilityMeasure μ := by unfold μ markedEnvironmentLaw; infer_instance
  let n := trials p (Fintype.card I)
  let ρ : ℝ := p^(1/5:ℝ)
  let E := {ω | report.allBatchDefects geom ρ ω}
  let D := {η : MarkedEnvironment d | report.allBatchDefects geom ρ (fun z => (η z).2)}
  let accept (η) := ENNReal.ofReal (report.seededMean geom η BatchOutcome.acceptScore n ∅)
  let mass := ∫⁻ η, accept η ∂μ
  let tail := Real.exp (-p*((n*horizon p:ℕ):ℝ))
  have hB : 0 < box p := by have := scale.room.1; omega
  have hρ : ρ ∈ Set.Icc 0 1 :=
    ⟨Real.rpow_nonneg scale.density.1.le _,Real.rpow_le_one scale.density.1.le scale.density.2 (by norm_num)⟩
  have hE : MeasurableSet E := report.allBatchDefects_measurable geom ρ
  have hD : MeasurableSet D := report.allBatchDefects_marked_measurable geom ρ
  have hlower : μ D*ENNReal.ofReal (ρ^n) ≤ mass := by
    calc
      _ = ∫⁻ η, D.indicator (fun _ => ENNReal.ofReal (ρ^n)) η ∂μ := by
        rw [lintegral_indicator hD,lintegral_const,Measure.restrict_apply_univ,mul_comm]
      _ ≤ _ := lintegral_mono_ae (by
        filter_upwards [markedEnvironment_blank_ae d p] with η hblank
        by_cases hη : η ∈ D
        · rw [Set.indicator_of_mem hη]
          exact ENNReal.ofReal_le_ofReal
            (report.seededAccept_ge_of_defects geom hρ scale budget η hblank hη n ∅ (by simp [n]) (by simp))
        · rw [Set.indicator_of_notMem hη]
          exact zero_le)
  have hi : mass ≤ (ENNReal.ofReal (Real.sqrt p))^n + ENNReal.ofReal tail := by
    change (∫⁻ η, accept η ∂μ) ≤ _
    have he (η) : accept η =
        report.seededSuccess geom η n ∅ + ENNReal.ofReal (report.seededMean geom η BatchOutcome.abortScore n ∅) := by
      unfold accept seededSuccess
      rw [report.seededMean_accept_add,ENNReal.ofReal_add]
      · exact report.seededMean_nonneg geom η _ (by intro r; cases r <;> simp [BatchOutcome.successScore]) _ _
      · exact report.seededMean_nonneg geom η _ (by intro r; cases r <;> simp [BatchOutcome.abortScore]) _ _
    simp_rw [he,report.seededSuccess_sum_forward geom _ hB n]
    rw [lintegral_add_left]
    · exact add_le_add (by simpa [batchNonabortMass,one_mul] using
        report.batchNonabortMass_le geom (by norm_num : (0:ℝ) ≤ 1) hd hκ scale budget n (le_refl _))
        (report.seededMean_abort_le geom ⟨scale.density.1.le,scale.density.2⟩ hB)
    · exact Finset.measurable_sum _ fun s _ => report.batchForward_measurable geom n s
  have hnotTop : mass ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.pow_ne_top ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hi
  have hlo' := ENNReal.toReal_mono hnotTop hlower
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hρ.1 _)] at hlo'
  have hhi' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.pow_ne_top ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hi
  rw [ENNReal.toReal_add (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (Real.sqrt_nonneg p),
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hhi'
  have hdef := defect_mass_le scale.density.1 hH (Fintype.card_pos (α := I)) hlo'
    (by simpa only [tail,Nat.cast_mul,mul_assoc] using hhi')
  have hm : Measurable (fun η : MarkedEnvironment d => fun z => (η z).2) :=
    Measurable.of_eval fun z => measurable_snd.comp (measurable_pi_apply z)
  have htransfer : μ D = environmentLaw d p E := by
    rw [← markedEnvironmentLaw_map_matching,Measure.map_apply hm hE]
    rfl
  change environmentLaw d p E ≤ _
  rw [← htransfer]
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ D) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  exact hdef

/-- Conditioning on the actual original exterior report preserves
the finite erased matching profile, so the same simultaneous-defect
bound holds on that positive exterior cell. -/
theorem simultaneousBatchDefects_cond_physicalExterior_le
    (hd : 3 ≤ d) (hκ : 0 < κ) (hH : 4 ≤ logDensity p)
    (scale : Admissible d k κ 1 p) (ambient : Finset (Site d))
    (hpos : environmentLaw d p
      {ω | (fromPhysicalExterior lower positive ω ambient geom.injective).link = report.link} ≠ 0)
    (budget : ∀ runs marks spent : ℕ, runs ≤ trials p (Fintype.card I) →
      marks < abortThreshold p (Fintype.card I) → spent ≤ trials p (Fintype.card I)*horizon p →
       2*((marks*(2*d)+2*runs)*(box p/4+1)+spent) ≤ rowCap p*Fintype.card I*(box p/4+1)) :
    ((environmentLaw d p)[|
      {ω | (fromPhysicalExterior lower positive ω ambient geom.injective).link = report.link}])
      {ω | report.allBatchDefects geom (p^(1/5:ℝ)) ω} ≤
        ENNReal.ofReal (Real.exp (-(Fintype.card I:ℝ)*logDensity p ^ 8)) := by
  let μ := environmentLaw d p
  let inside := clippedUnionInteriorFinset (width := width) lower positive
  let E := {ω | (fromPhysicalExterior lower positive ω ambient geom.injective).link = report.link}
  let D := {ω | report.allBatchDefects geom (p^(1/5:ℝ)) ω}
  let extend (f : inside → Matching d) (x : Site d) := if hx : x ∈ inside then f ⟨x,hx⟩ else Matching.straight d
  let A := {f : inside → Matching d | extend f ∈ D}
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hD : D = inside.restrict ⁻¹' A := by
    ext ω
    apply (report.allBatchDefects_congr_on_interior geom ?_).symm
    intro z hz
    change extend (inside.restrict ω) z = ω z
    have hz' : z ∈ inside := hz
    simp [extend,hz',Finset.restrict_def]
  have hμ : (μ[|E]).map inside.restrict = μ.map inside.restrict := by
    exact (interior_law_cond_physicalExterior lower positive p ambient geom.injective report.link hpos).trans
      (environmentLaw_map_restrict p inside).symm
  change (μ[|E]) D ≤ _
  rw [hD,← Measure.map_apply inside.measurable_restrict hA,hμ,
    Measure.map_apply inside.measurable_restrict hA,← hD]
  exact report.simultaneousBatchDefects_le geom hd hκ hH scale budget

end LorentzMirror.Retention.ClippedUnionExterior
