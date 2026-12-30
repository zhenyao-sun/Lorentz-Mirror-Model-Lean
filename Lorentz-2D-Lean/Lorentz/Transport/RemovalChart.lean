module

public import Lorentz.Transport.RemovalFresh

@[expose] public section

namespace Lorentz.Transport

open Exposure MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

/-- The true joint removal event has second-order mass on every
measurable mask branch of the actual finite clock exposure. -/
theorem clock_double_removal_mask_mass_le {ι : Type*} [Fintype ι] {D : ClockTest ι}
    (O : ClockObservation D) (i j : O.active) (hij : i ≠ j) {h : ℝ}
    (hh : 0 ≤ h) (hTime : 0 ≤ D.time) (hStart : D.start ≤ D.time)
    (hmono : Monotone D.threshold)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t) (hα : 0 ≤ D.alpha)
    (hgrowth : ∀ t ∈ Set.Icc D.time (D.time + h), D.threshold t ≤
      D.threshold D.time * Real.exp ((t - D.time) / 2)) :
    ((clockLaw ι).restrict (D.maskEvent O.alive O.active))
        ({v | ¬(D.atTime (D.time + h)).active (fun k ↦ v (.inl k)) (fun k ↦ v (.inr k)) i} ∩
         {v | ¬(D.atTime (D.time + h)).active (fun k ↦ v (.inl k)) (fun k ↦ v (.inr k)) j}) ≤
      ENNReal.ofReal ((2001 * h)^2) * clockLaw ι (D.maskEvent O.alive O.active) := by
  classical
  let μ := (clockLaw ι).restrict (D.maskEvent O.alive O.active)
  let B : Set (ι ⊕ ι → ℝ) := {v | ¬(D.atTime (D.time + h)).active
    (fun k ↦ v (.inl k)) (fun k ↦ v (.inr k)) i} ∩
    {v | ¬(D.atTime (D.time + h)).active (fun k ↦ v (.inl k)) (fun k ↦ v (.inr k)) j}
  let ν := (μ.map O.split).map Prod.fst
  have hs : D.time ≤ D.time + h := by linarith
  have hgNow := hg D.time ⟨hStart, le_rfl⟩
  have hB : MeasurableSet B :=
    (measurableSet_clock_removal D i h (hStart.trans hs) hmono (hgNow.trans (hmono hs)) hα).inter
      (measurableSet_clock_removal D j h (hStart.trans hs) hmono (hgNow.trans (hmono hs)) hα)
  have hν : ν Set.univ = clockLaw ι (D.maskEvent O.alive O.active) := by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      Measure.map_apply O.split.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hpoint (y : O.Revealed) :
      O.sectionKernel y (revealSection (O.split.symm ⁻¹' B) y) ≤ ENNReal.ofReal ((2001 * h)^2) := by
    by_cases hy : (revealSection O.chartEvent y).Nonempty
    · obtain ⟨z, hz⟩ := hy
      let v := O.split.symm (y, z)
      have hv : v ∈ D.maskEvent O.alive O.active := hz
      let P : ClockObservation D := ⟨fun k ↦ v (.inl k), fun k ↦ v (.inr k), O.alive, O.active,
        fun k ↦ (hv.1 k).symm, fun k ↦ (hv.2 k).symm⟩
      have hsp : O.split v = (y, z) := O.split.apply_symm_apply _
      have hsplit : P.split = O.split := by
        apply MeasurableEquiv.ext
        funext w
        apply Prod.ext
        · funext k
          rfl
        · funext k
          cases k <;> rfl
      have hreveal : P.revealedVector = y := by
        funext k
        have hv := congrFun (congrArg Prod.fst hsp) k
        rcases k with ⟨k, hk⟩
        cases k <;> exact hv
      have hpost : O.sectionKernel y = P.posterior := by
        have hchart : P.chartEvent = O.chartEvent := by
          unfold ClockObservation.chartEvent
          rw [hsplit]
          dsimp only [P]
          rfl
        have hp : O.sectionKernel y = P.sectionKernel y := by
          unfold ClockObservation.sectionKernel
          rw [hchart]
          congr 1
          unfold ClockObservation.prior
          congr 1
          funext k
          cases k <;> rfl
        rw [hp, ← hreveal, P.sectionKernel_revealedVector]
      have hsection : revealSection (O.split.symm ⁻¹' B) y =
          P.removed h ⟨i.val,i.property⟩ ∩ P.removed h ⟨j.val,j.property⟩ := by
        ext z'
        have hz' := congrArg P.split.symm (P.split_completed z')
        rw [MeasurableEquiv.symm_apply_apply, hreveal, hsplit] at hz'
        change O.split.symm (y, z') ∈ B ↔
          (fun k ↦ match k with
            | .inl i => P.fillLifetime z' i
            | .inr i => P.fillMark z' i) ∈ B
        exact Iff.of_eq (congrArg (fun t : ι ⊕ ι → ℝ ↦ t ∈ B) hz'.symm)
      have hne : (⟨i.val,i.property⟩ : P.active) ≠ ⟨j.val,j.property⟩ := by
        exact fun he ↦ hij (Subtype.ext (congrArg Subtype.val he))
      rw [hpost, hsection]
      have hrate := P.double_removal_probability_le hne hh hTime hStart hg hα hgrowth
      exact (ENNReal.ofReal_toReal (measure_ne_top P.posterior _)).symm.le.trans
        (ENNReal.ofReal_le_ofReal hrate)
    · have hempty : revealSection O.chartEvent y = ∅ := Set.not_nonempty_iff_eq_empty.mp hy
      simp [ClockObservation.sectionKernel, hempty, ProbabilityTheory.cond]
  change μ B ≤ _
  rw [O.sectionKernel_disintegration hStart hmono hgNow hα B hB]
  change (∫⁻ y, O.sectionKernel y (revealSection (O.split.symm ⁻¹' B) y) ∂ν) ≤ _
  exact (lintegral_mono hpoint).trans_eq (by rw [lintegral_const, hν])

/-- The event that a center loses activity over the given step, as a
set of original clock vectors on the branch where it is active. -/
def _root_.Lorentz.Exposure.ClockObservation.branchRemoved {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (h : ℝ) (i : O.active) : Set (ι ⊕ ι → ℝ) :=
  {v | ¬(D.atTime (D.time+h)).active (fun k ↦ v (.inl k)) (fun k ↦ v (.inr k)) i}

def _root_.Lorentz.Exposure.ClockObservation.branchDoubleRemoval {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (h : ℝ) : Set (ι ⊕ ι → ℝ) :=
  ⋃ i : O.active, ⋃ j : {j : O.active // i ≠ j}, O.branchRemoved h i ∩ O.branchRemoved h j

/-- The actual branchwise integration bound for bounded increments.
There is one linear term for each old active center and a quadratic
error for the union of simultaneous removals. -/
theorem _root_.Lorentz.Exposure.ClockObservation.integral_branch_increment_le {ι : Type*} [Fintype ι]
    {D : ClockTest ι} (O : ClockObservation D) (Δ : (ι ⊕ ι → ℝ) → ℝ)
    (jump : O.active → ℝ) {h B : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B)
    (hj : ∀ i, 0 ≤ jump i)
    (hTime : 0 ≤ D.time) (hStart : D.start ≤ D.time)
    (hmono : Monotone D.threshold)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t) (hα : 0 ≤ D.alpha)
    (hgrowth : ∀ t ∈ Set.Icc D.time (D.time + h),
      D.threshold t ≤ D.threshold D.time * Real.exp ((t - D.time) / 2))
    (hΔ : Integrable Δ ((clockLaw ι).restrict (D.maskEvent O.alive O.active)))
    (hzero : ∀ v ∈ D.maskEvent O.alive O.active, (∀ i, v ∉ O.branchRemoved h i) → Δ v ≤ 0)
    (hone : ∀ v ∈ D.maskEvent O.alive O.active, v ∉ O.branchDoubleRemoval h →
      ∀ i, v ∈ O.branchRemoved h i → Δ v ≤ jump i)
    (hmulti : ∀ v ∈ D.maskEvent O.alive O.active, v ∈ O.branchDoubleRemoval h → Δ v ≤ B) :
    let mask := D.maskEvent O.alive O.active
    let μ := (clockLaw ι).restrict mask
    (∫ v, Δ v ∂μ) ≤ (clockLaw ι).real mask *
      ((2001*h) * (∑ i, jump i) + B * (Fintype.card ι : ℝ)^2 * (2001*h)^2) := by
  classical
  intro mask μ
  let exceptional := O.branchDoubleRemoval h
  let A := μ.real Set.univ
  let Q := (2001*h)^2
  let a (i : O.active) := O.branchRemoved h i
  let f (i : O.active) := (a i).indicator (fun _ ↦ jump i)
  let g := exceptional.indicator (fun _ ↦ B)
  have hm := hg D.time ⟨hStart,le_rfl⟩
  have hmask : MeasurableSet mask := D.measurableSet_maskEvent O.alive O.active hStart hmono hm hα
  have hTh : D.time ≤ D.time + h := by linarith only [hh]
  have ha (i : O.active) : MeasurableSet (a i) :=
    measurableSet_clock_removal D i h (hStart.trans hTh) hmono (hm.trans (hmono hTh)) hα
  have he : MeasurableSet exceptional := by
    exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ (ha i).inter (ha j)
  have hA : A = (clockLaw ι).real mask := by
    simp only [A,measureReal_def,μ,Measure.restrict_apply_univ]
  have hA₀ : 0 ≤ A := ENNReal.toReal_nonneg
  have hsingleBound (i : O.active) : μ.real (a i) ≤ (2001*h)*A := by
    have hrate := clock_removal_mask_mass_le O i hh hTime hStart hmono hg hα hgrowth
    have hfin : ENNReal.ofReal (2001*h) * clockLaw ι mask ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hreal := ENNReal.toReal_mono hfin hrate
    change (μ (a i)).toReal ≤ (ENNReal.ofReal (2001*h) * clockLaw ι mask).toReal at hreal
    have hpos : 0 ≤ 2001*h := mul_nonneg (by norm_num) hh
    simpa only [measureReal_def, hA, ENNReal.toReal_mul,ENNReal.toReal_ofReal hpos] using hreal
  have hpairBound (i j : O.active) (hij : i ≠ j) : μ.real (a i ∩ a j) ≤ Q*A := by
    have hrate := clock_double_removal_mask_mass_le O i j hij hh hTime hStart hmono hg hα hgrowth
    have hfin : ENNReal.ofReal Q * clockLaw ι mask ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hreal := ENNReal.toReal_mono hfin hrate
    change (μ (a i ∩ a j)).toReal ≤ (ENNReal.ofReal Q * clockLaw ι mask).toReal at hreal
    simpa only [measureReal_def,hA,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg (2001*h)),Q] using hreal
  have hcard : (Fintype.card O.active : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_le_of_injective (Subtype.val : O.active → ι) Subtype.val_injective
  have hE : μ.real exceptional ≤ (Fintype.card ι : ℝ)^2 * Q * A := by
    unfold exceptional ClockObservation.branchDoubleRemoval
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have hrow (i : O.active) :
        μ.real (⋃ j : {j : O.active // i ≠ j}, a i ∩ a j) ≤ (Fintype.card ι : ℝ)*Q*A := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      calc
        _ ≤ ∑ _j : {j : O.active // i ≠ j}, Q*A :=
          Finset.sum_le_sum fun j _ ↦ hpairBound i j j.property
        _ ≤ _ := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          rw [mul_assoc]
          have hc : (Fintype.card {j : O.active // i ≠ j} : ℝ) ≤ Fintype.card O.active := by
            exact_mod_cast (Fintype.card_le_of_injective
              (Subtype.val : {j : O.active // i ≠ j} → O.active) Subtype.val_injective)
          exact mul_le_mul_of_nonneg_right (hc.trans hcard) (mul_nonneg (sq_nonneg _) hA₀)
    calc
      _ ≤ ∑ _i : O.active, (Fintype.card ι : ℝ)*Q*A := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (Fintype.card O.active : ℝ) * ((Fintype.card ι : ℝ)*Q*A) := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)*Q*A) :=
        mul_le_mul_of_nonneg_right hcard (by dsimp [Q]; positivity)
      _ = _ := by ring
  have hf (i : O.active) : Integrable (f i) μ := (integrable_const _).indicator (ha i)
  have hs : Integrable (fun v ↦ ∑ i, f i v) μ :=
    integrable_finsetSum _ (fun i _ ↦ hf i)
  have hge : Integrable g μ := (integrable_const _).indicator he
  have hdom : ∀ᵐ v ∂μ, Δ v ≤ (∑ i, f i v) + g v := by
    filter_upwards [ae_restrict_mem hmask] with v hv
    have hnon (i : O.active) : 0 ≤ f i v := Set.indicator_nonneg (fun _ _ ↦ hj i) v
    by_cases hEx : v ∈ exceptional
    · rw [show g v = B from Set.indicator_of_mem hEx _]
      exact (hmulti v hv hEx).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ hnon i))
    · rw [show g v = 0 from Set.indicator_of_notMem hEx _,add_zero]
      by_cases hSingle : ∃ i, v ∈ a i
      · obtain ⟨i,hi⟩ := hSingle
        refine (hone v hv hEx i hi).trans ?_
        rw [← show f i v = jump i from Set.indicator_of_mem hi _]
        exact Finset.single_le_sum (fun j _ ↦ hnon j) (Finset.mem_univ i)
      · exact (hzero v hv (fun i hi ↦ hSingle ⟨i,hi⟩)).trans
          (Finset.sum_nonneg (fun i _ ↦ hnon i))
  calc
    _ ≤ ∫ v, (∑ i, f i v) + g v ∂μ := integral_mono_ae hΔ (hs.add hge) hdom
    _ = (∑ i, μ.real (a i) * jump i) + μ.real exceptional * B := by
      rw [integral_add hs hge,integral_finsetSum _ (fun i _ ↦ hf i)]
      simp only [f,g,integral_indicator_const,ha,he,smul_eq_mul]
    _ ≤ (∑ i, (2001*h)*A*jump i) + ((Fintype.card ι : ℝ)^2*Q*A)*B :=
      add_le_add (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hsingleBound i) (hj i))
        (mul_le_mul_of_nonneg_right hE hB)
    _ = _ := by rw [← Finset.mul_sum,← hA]; unfold Q; ring

end Lorentz.Transport
