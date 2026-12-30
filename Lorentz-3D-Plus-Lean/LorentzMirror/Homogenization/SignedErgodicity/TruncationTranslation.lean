import LorentzMirror.Homogenization.SignedErgodicity.LocalSignTruncation
import LorentzMirror.Homogenization.SignedErgodicity.TruncatedWindowCollisions

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open Moments Retention

variable {d B b : ℕ} [NeZero B] [NeZero b]

/-- Applying the local witness test at a translated observation cell
is the same as computing it in the original physical coordinates. -/
theorem ae_localSignWitness_translate (hb : 1 < b) (p : ℝ)
    (L K M : ℕ) (slope : ℝ) (win : Finset (State d)) (R : ℕ) (q : Site d) :
    ∀ᵐ z ∂unsignedZeroLaw b d p,
      translateZeroGeometry (B := B) q z ∈ localSignWitnessSet (B := B) L K M slope win R ↔
        HasTruncatedSignWitness (fun y => (z.2 y).2)
          (zeroSampleCore (B := B) L M K slope z) R (shiftSignWindow B win q) := by
  filter_upwards [ae_zeroSampleCore_translate (B := B) (b := b) (d := d) L M K slope p hb] with z hz
  let x := cellOffset B q
  let ω : Environment d := fun y => (z.2 y).2
  let core := zeroSampleCore (B := B) L M K slope z
  let core' := zeroSampleCore (B := B) L M K slope (translateZeroGeometry (B := B) q z)
  have he (a : State d) (m : ℕ) :
      stateAt (translate x ω) a m = a ↔ stateAt ω (shiftState x a) m = shiftState x a := by
    rw [← stateAt_shiftState]
    exact (shiftState_injective x).eq_iff.symm
  have hc (a : State d) (m : ℕ) :
      (stateAt (translate x ω) a m).1 ∈ core' ↔
        (stateAt ω (shiftState x a) m).1 ∈ core := by
    have hh := hz q (stateAt (translate x ω) a m).1
    change _ ↔ (shiftState x (stateAt (translate x ω) a m)).1 ∈ core at hh
    rw [stateAt_shiftState] at hh
    exact hh
  change (∀ a ∈ win, (∃ m, 0 < m ∧ m ≤ R ∧ stateAt (translate x ω) a m = a) ∨
    (Nonreturning (translate x ω) a ∧ ∃ m, m ≤ R ∧ (stateAt (translate x ω) a m).1 ∈ core')) ↔ _
  simp only [he,hc,nonreturning_translate_iff]
  unfold HasTruncatedSignWitness shiftSignWindow
  exact ⟨fun h a ha => by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ha
    exact h r hr,fun h a ha => h _ (Finset.mem_image_of_mem _ ha)⟩

theorem integrable_failedSignWindows (hb : 1 < b) (p : ℝ)
    (L K M : ℕ) (slope : ℝ) (win : Finset (State d)) (R : ℕ) (I : Finset (Site d)) :
    let μ := unsignedZeroLaw b d p
    let E := localSignWitnessSet (B := B) (b := b) L K M slope win R
    Integrable (fun z : RootedZeroCutSample b d => ((I.filter (fun q =>
      ¬ HasTruncatedSignWitness (fun y => (z.2 y).2)
        (zeroSampleCore (B := B) L M K slope z) R (shiftSignWindow B win q))).card : ℝ)) μ := by
  intro μ E
  let f (q : Site d) (z : RootedZeroCutSample b d) : ℝ :=
    if ¬ HasTruncatedSignWitness (fun y => (z.2 y).2)
        (zeroSampleCore (B := B) L M K slope z) R (shiftSignWindow B win q) then 1 else 0
  let g (q : Site d) (z : RootedZeroCutSample b d) : ℝ :=
    (translateZeroGeometry (B := B) q ⁻¹' Eᶜ).indicator (fun _ => 1) z
  have hfg (q : Site d) : f q =ᵐ[μ] g q :=
    (ae_localSignWitness_translate (B := B) hb p L K M slope win R q).mono fun z hz => by
      change translateZeroGeometry (B := B) q z ∈ E ↔ _ at hz
      simp only [f,g,Set.indicator_apply,Set.mem_preimage,Set.mem_compl_iff,hz]
  have hm (q : Site d) : MeasurePreserving (translateZeroGeometry (B := B) q) μ μ :=
    translateZeroGeometry_preserves p q
  have hme : MeasurableSet E := measurableSet_localSignWitnessSet L K M slope win R
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ unsignedZeroLaw; infer_instance
  have hgi (q : Site d) : Integrable (g q) μ :=
    (integrable_const (1 : ℝ)).indicator ((hm q).measurable hme.compl)
  have hf (q : Site d) : Integrable (f q) μ := (hgi q).congr (hfg q).symm
  have hsum (z : RootedZeroCutSample b d) :
      ((I.filter (fun q => ¬ HasTruncatedSignWitness (fun y => (z.2 y).2)
        (zeroSampleCore (B := B) L M K slope z) R (shiftSignWindow B win q))).card : ℝ) =
        ∑ q ∈ I, f q z := by
    unfold f
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp_rw [hsum]
  exact integrable_finsetSum _ fun q _ => hf q

/-- The annealed expected number of failed windows is the window
count times the original failure probability. -/
theorem integral_failedSignWindows (hb : 1 < b) (p : ℝ)
    (L K M : ℕ) (slope : ℝ) (win : Finset (State d)) (R : ℕ) (I : Finset (Site d)) :
    let μ := unsignedZeroLaw b d p
    let E := localSignWitnessSet (B := B) (b := b) L K M slope win R
    (∫ z : RootedZeroCutSample b d, ((I.filter (fun q =>
      ¬ HasTruncatedSignWitness (fun y => (z.2 y).2)
        (zeroSampleCore (B := B) L M K slope z) R (shiftSignWindow B win q))).card : ℝ) ∂μ) =
      I.card*μ.real Eᶜ := by
  intro μ E
  let f (q : Site d) (z : RootedZeroCutSample b d) : ℝ :=
    if ¬ HasTruncatedSignWitness (fun y => (z.2 y).2)
        (zeroSampleCore (B := B) L M K slope z) R (shiftSignWindow B win q) then 1 else 0
  let g (q : Site d) (z : RootedZeroCutSample b d) : ℝ :=
    (translateZeroGeometry (B := B) q ⁻¹' Eᶜ).indicator (fun _ => 1) z
  have hfg (q : Site d) : f q =ᵐ[μ] g q :=
    (ae_localSignWitness_translate (B := B) hb p L K M slope win R q).mono fun z hz => by
      change translateZeroGeometry (B := B) q z ∈ E ↔ _ at hz
      simp only [f,g,Set.indicator_apply,Set.mem_preimage,Set.mem_compl_iff,hz]
  have hm (q : Site d) : MeasurePreserving (translateZeroGeometry (B := B) q) μ μ :=
    translateZeroGeometry_preserves p q
  have hme : MeasurableSet E := measurableSet_localSignWitnessSet L K M slope win R
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ unsignedZeroLaw; infer_instance
  have hgi (q : Site d) : Integrable (g q) μ :=
    (integrable_const (1 : ℝ)).indicator ((hm q).measurable hme.compl)
  have hf (q : Site d) : Integrable (f q) μ := (hgi q).congr (hfg q).symm
  have hsum (z : RootedZeroCutSample b d) :
      ((I.filter (fun q => ¬ HasTruncatedSignWitness (fun y => (z.2 y).2)
        (zeroSampleCore (B := B) L M K slope z) R (shiftSignWindow B win q))).card : ℝ) =
        ∑ q ∈ I, f q z := by
    unfold f
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun q _ => hf q)]
  calc
    _ = ∑ _q ∈ I, μ.real Eᶜ := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [integral_congr_ae (hfg q)]
      unfold g
      rw [integral_indicator_const (μ := μ) (1 : ℝ) ((hm q).measurable hme.compl),smul_eq_mul,mul_one,
        (hm q).measureReal_preimage hme.compl.nullMeasurableSet]
    _ = _ := by simp [nsmul_eq_mul]

end LorentzMirror.Homogenization
