import LorentzMirror.Moments.StoppedFourierFiniteDimensional
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Projective

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal BigOperators

namespace LorentzMirror.Moments

variable {d : ℕ} {ι : Type*} {l : Filter ι}

private theorem interpolated_startsAtZero (p : ℝ) (hd : 0 < d) (N : ℕ) (ω : Environment d) :
    interpolatedPath p hd N ω 0 = 0 := by
  simp only [interpolatedPath, ContinuousMap.coe_mk, mul_zero]
  rw [show (0 : ℝ≥0) = ((0 : ℕ) : ℝ≥0) by simp, linearAt_natCast]
  simp [position, root]

private theorem weak_path_startsAtZero [l.NeBot] (p : ℝ) (hd : 0 < d)
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0) (j : ι → ℕ)
    (μ : ProbabilityMeasure (Path d))
    (hμ : Tendsto (fun k => fixedEscapePathLaw p hd hA (j k)) l (𝓝 μ)) :
    ∀ᵐ w ∂(μ : Measure (Path d)), w 0 = 0 := by
  let ev : Path d → Space d := fun w => w 0
  let δ : ProbabilityMeasure (Space d) := ⟨Measure.dirac 0, inferInstance⟩
  have hev : Continuous ev := continuous_eval_const _
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hev
  have hconst (k) :
      (fixedEscapePathLaw p hd hA (j k)).map ev = δ := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((escapeLaw p hd).map (interpolatedPath p hd (j k))).map ev = Measure.dirac 0
    rw [Measure.map_map hev.measurable (measurable_interpolatedPath _ _ _)]
    have hfun : ev ∘ interpolatedPath p hd (j k) = fun _ => (0 : Space d) :=
      funext (interpolated_startsAtZero p hd (j k))
    letI := escapeLaw_isProbability p hd hA
    rw [hfun, Measure.map_const, measure_univ, one_smul]
  simp_rw [hconst] at hmap
  have hδ := tendsto_nhds_unique hmap tendsto_const_nhds
  have heq : (μ : Measure (Path d)).map ev = Measure.dirac 0 := by
    simpa [δ] using congrArg ProbabilityMeasure.toMeasure hδ
  apply ae_iff.mpr
  change (μ : Measure (Path d)) (ev ⁻¹' {0}ᶜ) = 0
  rw [← Measure.map_apply hev.measurable (measurableSet_singleton _).compl, heq]
  simp

private theorem brownian_path_startsAtZero (W : ProbabilityMeasure (Path d))
    (hW : IsStandardBrownianLaw W) (v : ℝ) :
    ∀ᵐ w ∂(scaledBrownianPathLaw W v : Measure (Path d)), w 0 = 0 := by
  rw [scaledBrownianPathLaw, ProbabilityMeasure.toMeasure_map,
    ae_map_iff (by fun_prop : AEMeasurable (fun w : Path d => Real.sqrt v • w) W)]
  · filter_upwards [hW.startsAtZero] with w hw
    simp [hw]
  · exact measurableSet_eq_fun (continuous_eval_const _).measurable measurable_const

private noncomputable def gridPrefix {m : ℕ} (x : Fin m → Space d) (k : Fin (m+1)) : Space d :=
  ∑ i : Fin k.val, x ⟨i.val, by omega⟩

private theorem gridPrefix_increments {m : ℕ} (t : Fin (m+1) → ℝ≥0)
    (w : Path d) (k : Fin (m+1)) :
    gridPrefix (gridIncrements t w) k = w (t k) - w (t 0) := by
  have H (q : ℕ) (hq : q ≤ m) :
      gridPrefix (gridIncrements t w) ⟨q,by omega⟩ =
        w (t ⟨q,by omega⟩) - w (t 0) := by
    induction q with
    | zero => simp [gridPrefix]
    | succ q ih =>
      simp only [gridPrefix, Fin.sum_univ_castSucc]
      have h := ih (by omega)
      unfold gridPrefix at h
      simp only [Fin.val_castSucc]
      rw [h]
      simp only [gridIncrements, Fin.val_last, Fin.succ_mk, Fin.castSucc_mk]
      abel
  exact H k.val (by omega)

private theorem evalSet_law_of_orderedIncrements {μ ν : ProbabilityMeasure (Path d)}
    (hμ : ∀ᵐ w ∂(μ : Measure (Path d)), w 0 = 0)
    (hν : ∀ᵐ w ∂(ν : Measure (Path d)), w 0 = 0)
    (h : ∀ {m : ℕ} (t : Fin (m+1) → ℝ≥0), Monotone t → t 0 = 0 →
      (μ : Measure (Path d)).map (gridIncrements t) = (ν : Measure (Path d)).map (gridIncrements t))
    (I : Finset ℝ≥0) :
    (μ : Measure (Path d)).map (fun w => fun i : I => w i) =
      (ν : Measure (Path d)).map (fun w => fun i : I => w i) := by
  classical
  let S := insert (0 : ℝ≥0) I
  have h0 : (0 : ℝ≥0) ∈ S := Finset.mem_insert_self _ _
  have hcard : 0 < S.card := Finset.card_pos.mpr ⟨0,h0⟩
  obtain ⟨m, hm⟩ : ∃ m, S.card = m+1 := ⟨S.card-1, by omega⟩
  let e := S.orderIsoOfFin hm
  let t (k : Fin (m+1)) : ℝ≥0 := (e k).val
  have ht : Monotone t := e.monotone
  have hzero : t 0 = 0 := by
    have hle : t 0 ≤ t (e.symm ⟨0,h0⟩) := ht (Fin.zero_le _)
    exact (hle.trans_eq (by simp [t])).antisymm zero_le
  let k (i : I) := e.symm ⟨i.val, Finset.mem_insert_of_mem i.property⟩
  have hk (i : I) : t (k i) = i.val := by simp [t,k]
  let reconstruct (x : Fin m → Space d) (i : I) := gridPrefix x (k i)
  have hreconstruct : Measurable reconstruct := by
    apply Measurable.of_eval
    intro i
    unfold reconstruct gridPrefix
    exact Finset.measurable_fun_sum _ (fun j _ => measurable_pi_apply _)
  have hF : Measurable (gridIncrements (d := d) t) := (continuous_gridIncrements t).measurable
  have hrec (w : Path d) (hz : w 0 = 0) :
      reconstruct (gridIncrements t w) = fun i : I => w i := by
    funext i
    simp [reconstruct, gridPrefix_increments, hk, hzero, hz]
  have hmμ : ((μ : Measure (Path d)).map (gridIncrements t)).map reconstruct =
      (μ : Measure (Path d)).map (fun w => fun i : I => w i) := by
    rw [Measure.map_map hreconstruct hF]
    apply Measure.map_congr
    filter_upwards [hμ] with w hw using hrec w hw
  have hmν : ((ν : Measure (Path d)).map (gridIncrements t)).map reconstruct =
      (ν : Measure (Path d)).map (fun w => fun i : I => w i) := by
    rw [Measure.map_map hreconstruct hF]
    apply Measure.map_congr
    filter_upwards [hν] with w hw using hrec w hw
  rw [← hmμ, ← hmν, h t ht hzero]

private theorem pathLaw_ext_of_evalSet (μ ν : ProbabilityMeasure (Path d))
    (h : ∀ I : Finset ℝ≥0, (μ : Measure (Path d)).map (fun w => fun i : I => w i) =
      (ν : Measure (Path d)).map (fun w => fun i : I => w i)) :
    μ = ν := by
  let coePath : Path d → (ℝ≥0 → Space d) := fun w r => w r
  have hcoe : Measurable coePath :=
    Measurable.of_eval fun r => (continuous_eval_const r).measurable
  let P (I : Finset ℝ≥0) : Measure (I → Space d) :=
    (μ : Measure (Path d)).map (fun w => fun i : I => w i)
  haveI (I : Finset ℝ≥0) : IsFiniteMeasure (P I) := Measure.isFiniteMeasure_map _ _
  have hprojμ : IsProjectiveLimit ((μ : Measure (Path d)).map coePath) P := by
    intro I
    rw [Measure.map_map I.measurable_restrict hcoe]
    rfl
  have hprojν : IsProjectiveLimit ((ν : Measure (Path d)).map coePath) P := by
    intro I
    rw [Measure.map_map I.measurable_restrict hcoe]
    exact (h I).symm
  have he := hprojμ.unique hprojν
  apply ProbabilityMeasure.toMeasure_injective
  ext S hS
  have hspace : (inferInstance : MeasurableSpace (Path d)) =
      (inferInstance : MeasurableSpace (ℝ≥0 → Space d)).comap coePath := by
    calc
      _ = ⨆ r : ℝ≥0, (inferInstance : MeasurableSpace (Space d)).comap
          (fun w : Path d => w r) := ContinuousMap.measurableSpace_eq_iSup_comap_eval
      _ = _ := by
        change _ = (⨆ r : ℝ≥0, (inferInstance : MeasurableSpace (Space d)).comap
          (Function.eval r)).comap coePath
        simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp] <;> rfl
  have hSc : @MeasurableSet _ ((inferInstance : MeasurableSpace (ℝ≥0 → Space d)).comap coePath) S := by
    rw [← hspace]
    exact hS
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hSc
  simpa only [Measure.map_apply hcoe hA] using congrArg (fun ρ : Measure (ℝ≥0 → Space d) => ρ A) he

/-- On the exact fixed-direction escape law the mixed stopped Fourier
amplitude identifies the locally uniform path limit. -/
theorem fixedEscapePath_tendsto_brownian_of_stoppedFourier (p : ℝ) (hd : 0 < d) (v : ℝ)
    (hv : 0 ≤ v) (hA : environmentLaw d p (escapeEvent hd) ≠ 0)
    (hstop : PhysicalStoppedFourier p hd v)
    (htight : IsTightMeasureSet {ρ : Measure (Path d) | ∃ n : ℕ, 0 < n ∧
      ρ = (escapeLaw p hd).map (interpolatedPath p hd n)})
    (W : ProbabilityMeasure (Path d)) (hW : IsStandardBrownianLaw W) :
    letI := escapeLaw_isProbability p hd hA
    TendstoInDistribution (interpolatedPath p hd) atTop (fun w : Path d => Real.sqrt v • w)
      (fun _ => escapeLaw p hd) (W : Measure (Path d)) := by
  letI := escapeLaw_isProbability p hd hA
  refine ⟨fun n => (measurable_interpolatedPath p hd n).aemeasurable,
    by fun_prop, ?_⟩
  change Tendsto (fixedEscapePathLaw p hd hA) atTop (𝓝 (scaledBrownianPathLaw W v))
  let S : Set (ProbabilityMeasure (Path d)) :=
    {μ | ∃ n : ℕ, 0 < n ∧ μ = fixedEscapePathLaw p hd hA n}
  have hS : IsCompact (closure S) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext ρ
    constructor
    · rintro ⟨μ, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨fixedEscapePathLaw p hd hA n, ⟨n, hn, rfl⟩, rfl⟩
  apply hS.tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact subset_closure ⟨n, hn, rfl⟩
  · intro μ _ hcluster
    let F := fixedEscapePathLaw p hd hA
    let L := atTop ⊓ comap F (𝓝 μ)
    haveI : L.NeBot := by
      apply neBot_inf_comap_iff_map.mpr
      rw [inf_comm]
      exact hcluster
    have hlo : Tendsto (id : ℕ → ℕ) L atTop := inf_le_left
    have hμ : Tendsto F L (𝓝 μ) := tendsto_iff_comap.mpr inf_le_right
    apply pathLaw_ext_of_evalSet
    apply evalSet_law_of_orderedIncrements
    · exact weak_path_startsAtZero p hd hA id μ hμ
    · exact brownian_path_startsAtZero W hW v
    · exact fun t ht hzero => gridIncrements_law_of_stoppedFourier
        p hd v hv hA hstop id hlo μ hμ W hW t ht hzero

/-- At sufficiently small positive density the stopped amplitude supplies
the path limit and the time-one trace limit in the diffusion target. -/
theorem fixedEscapePath_and_secondMoment_eventually_of_stoppedFourier (n : ℕ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      let hd : 0 < n+3 := by omega
      ∃ hA : 0 < environmentLaw (n+3) p (escapeEvent hd),
        letI : IsProbabilityMeasure (escapeLaw p hd) := escapeLaw_isProbability p hd hA.ne'
        ∀ (W : ProbabilityMeasure (Path (n+3))) (v : ℝ),
          IsStandardBrownianLaw W → 0 ≤ v → PhysicalStoppedFourier p hd v →
          TendstoInDistribution (interpolatedPath p hd) atTop
            (fun w : Path (n+3) => Real.sqrt v • w)
            (fun _ : ℕ => escapeLaw p hd) (W : Measure (Path (n+3))) ∧
          Tendsto (scaledSecondMoment p hd) atTop (𝓝 v) := by
  filter_upwards [tight_interpolatedPath_eventually n,
    scaledSecondMoment_tendsto_brownian_eventually n] with p ht hmoment
  obtain ⟨hA, htrace⟩ := hmoment
  refine ⟨hA, ?_⟩
  let hd : 0 < n+3 := by omega
  letI := escapeLaw_isProbability p hd hA.ne'
  intro W v hW hv hstop
  have hpath := fixedEscapePath_tendsto_brownian_of_stoppedFourier
    p hd v hv hA.ne' hstop ht W hW
  exact ⟨hpath,htrace W v hW hv hpath⟩

end LorentzMirror.Moments
