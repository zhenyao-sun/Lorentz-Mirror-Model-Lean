import LorentzMirror.Homogenization.ZeroCutOrbitSigns
import LorentzMirror.Homogenization.RootedZeroCutTailLaw

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention

variable {d b : ℕ}

/-- Keeping any measurable event of the underlying matching, grid or
mark fields commutes with sampling the joint signs of a witnessed
zero-cut window. The event may also impose tests on any additional
independent cut fields carried by the base space. -/
theorem zeroCut_signPattern_with_fields {Ω R I : Type*} [MeasurableSpace Ω] [Fintype R]
    [Finite I] (μ : Measure Ω) (ω : Ω → Environment d) (hω : Measurable ω)
    (C : Set Ω) (hC : MeasurableSet C) (rank : State d → ℕ) (hr : Function.Injective rank)
    (rep : R → State d) (a : I → State d) (which : I → R) (time : I → ℤ)
    (opposed : I → Bool) (v : I → Bool)
    (hrep : ∀ z ∈ C, Function.Injective (trajectoryBonds (ω z) ∘ rep))
    (ha : ∀ z ∈ C, ∀ i, a i = if opposed i then
      reverseState (stateAtInt (ω z) (rep (which i)) (time i))
      else stateAtInt (ω z) (rep (which i)) (time i)) :
    (μ.prod (commonSignLaw d)) {z | z.1 ∈ C ∧ ∀ i, zeroPathForward rank z.2 (ω z.1) (a i) = v i} =
      μ C * (Measure.pi fun _ : R => uniformOn (Set.univ : Set Bool))
        {w | ∀ i, (if opposed i then !w (which i) else w (which i)) = v i} := by
  let ν := commonSignLaw d
  let U : Set (R → Bool) := {w | ∀ i, (if opposed i then !w (which i) else w (which i)) = v i}
  let E : Set (Ω × (State d → Bool)) :=
    {z | z.1 ∈ C ∧ ∀ i, zeroPathForward rank z.2 (ω z.1) (a i) = v i}
  let c := (Measure.pi fun _ : R => uniformOn (Set.univ : Set Bool)) U
  have hE : MeasurableSet E := by
    have he : E = Prod.fst ⁻¹' C ∩ ⋂ i : I,
        (fun z : Ω × (State d → Bool) => zeroPathForward rank z.2 (ω z.1) (a i)) ⁻¹' {v i} := by
      ext z
      simp [E]
    rw [he]
    exact (measurable_fst hC).inter (MeasurableSet.iInter fun i =>
      ((measurable_zeroPathForward rank hr (a i)).comp
        ((hω.comp measurable_fst).prodMk measurable_snd)) (measurableSet_singleton _))
  have hν : IsProbabilityMeasure ν := by
    unfold ν commonSignLaw
    infer_instance
  have hsection (z : Ω) : ν (Prod.mk z ⁻¹' E) = C.indicator (fun _ => c) z := by
    by_cases hz : z ∈ C
    · let F (bits : State d → Bool) := fun r => zeroPathForward rank bits (ω z) (rep r)
      have hF : Measurable F := measurable_pi_iff.mpr fun r =>
        (measurable_zeroPathForward rank hr (rep r)).comp (measurable_const.prodMk measurable_id)
      have he : Prod.mk z ⁻¹' E = F ⁻¹' U := by
        ext bits
        simp only [E, U, Set.mem_preimage, Set.mem_ofPred_eq, hz, true_and]
        apply forall_congr'
        intro i
        rw [ha z hz]
        unfold F
        split
        · rw [zeroPathForward_reverse rank hr,zeroPathForward_shift rank hr]
        · rw [zeroPathForward_shift rank hr]
      rw [he,← Measure.map_apply hF (Set.to_countable U).measurableSet,
        zeroPathForward_map rank hr (ω z) rep (hrep z hz),Set.indicator_of_mem hz]
    · have he : Prod.mk z ⁻¹' E = ∅ := by ext bits; simp [E,hz]
      rw [he,measure_empty,Set.indicator_of_notMem hz]
  change (μ.prod ν) E = μ C * c
  rw [Measure.prod_apply hE]
  simp_rw [hsection]
  rw [lintegral_indicator hC,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter,mul_comm]

/-- The joint zero-cut signs can be sampled on the actual rooted
marked/grid law while retaining arbitrary measurable hierarchy events. -/
theorem rootedZeroCut_signPattern_with_fields {R I : Type*} [Fintype R] [Finite I]
    (p : ℝ) (C : Set (RootedZeroCutSample b d)) (hC : MeasurableSet C)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (rep : R → State d) (a : I → State d) (which : I → R) (time : I → ℤ)
    (opposed : I → Bool) (v : I → Bool)
    (hrep : ∀ z ∈ C, Function.Injective (trajectoryBonds (fun x => (z.2 x).2) ∘ rep))
    (ha : ∀ z ∈ C, ∀ i, a i = if opposed i then
      reverseState (stateAtInt (fun x => (z.2 x).2) (rep (which i)) (time i))
      else stateAtInt (fun x => (z.2 x).2) (rep (which i)) (time i)) :
    let μ := (gridDigitLaw b d).prod (markedEnvironmentLaw d p)
    (μ.prod (commonSignLaw d)) {z | z.1 ∈ C ∧ ∀ i,
        zeroPathForward rank z.2 (fun x => (z.1.2 x).2) (a i) = v i} =
      μ C * (Measure.pi fun _ : R => uniformOn (Set.univ : Set Bool))
        {w | ∀ i, (if opposed i then !w (which i) else w (which i)) = v i} := by
  exact zeroCut_signPattern_with_fields _ _ (measurable_pi_iff.mpr fun x =>
    measurable_snd.comp ((measurable_pi_apply x).comp measurable_snd)) C hC rank hr
    rep a which time opposed v hrep ha

end LorentzMirror.Homogenization
