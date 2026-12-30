import LorentzMirror.Homogenization.SignedErgodicity.TruncatedWindowCollisions

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open Moments.CutVolume

variable {d : ℕ}

/-- Conditional variance of the full physical sign sum, including
failed witness windows. A failed window is charged by its uniform
test bound; all successful pairs use their physical witnesses. -/
theorem integral_shiftWindows_centered_sum_sq_le
    (ω : Environment d) (K : Set (Site d))
    {B side R J margin : ℕ} (hB : 0 < B) (hR : R+1 ≤ B*J) (win : Finset (State d))
    (hwin : ∀ a ∈ win, a.1 ∈ cellSites (fun _ => -(B : ℤ)*(margin : ℤ)) (B*(2*margin+1)))
    (I : Finset (Site d)) (hI : I ⊆ cellSites 0 side)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (f : ∀ q, (shiftSignWindow B win q → Bool) → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ q v, |f q v| ≤ C) :
    let W := shiftSignWindow B win
    let μ := commonSignLaw d
    let g (q : Site d) (bits : State d → Bool) := f q ((W q).restrict (zeroPathForward rank bits ω))
    let v (q : Site d) (bits : State d → Bool) := g q bits - ∫ tape, g q tape ∂μ
    let bad := I.filter (fun q => ¬ HasTruncatedSignWitness ω K R (W q))
    (∫ bits, (∑ q ∈ I, v q bits)^2 ∂μ) ≤
      8*C^2*(I.card*(win.card^2*R*2) + (win.card*(R+1))^2*
        (zeroCoreCollisionCount ω K (cellSites (fun _ => -(B : ℤ)*((J+margin : ℕ) : ℤ)) (B*(side+2*(J+margin))) ×ˢ
          (Finset.univ : Finset (Port d))) : ℝ)) + 8*C^2*I.card*bad.card := by
  intro W μ g v bad
  let good := I.filter (fun q => HasTruncatedSignWitness ω K R (W q))
  let G (bits : State d → Bool) := ∑ q ∈ good, v q bits
  let D (bits : State d → Bool) := ∑ q ∈ bad, v q bits
  let : IsProbabilityMeasure μ := by unfold μ commonSignLaw; infer_instance
  have hbits : Measurable (fun bits => zeroPathForward rank bits ω) :=
    measurable_pi_iff.mpr (fun a => (measurable_zeroPathForward rank hr a).comp
      (measurable_const.prodMk measurable_id))
  have hg (q : Site d) : Measurable (g q) :=
    (measurable_of_countable (f q)).comp ((W q).measurable_restrict.comp hbits)
  have hv (q : Site d) : Measurable (v q) := (hg q).sub measurable_const
  have hbound (q : Site d) (bits : State d → Bool) : |v q bits| ≤ 2*C := by
    have hm : |∫ tape, g q tape ∂μ| ≤ C := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc
        _ ≤ ∫ _tape : State d → Bool, C ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const C)
            (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hf q _)
        _ = C := by simp
    exact (abs_sub _ _).trans (by linarith only [hf q ((W q).restrict (zeroPathForward rank bits ω)),hm])
  have hsum (bits : State d → Bool) : (∑ q ∈ I, v q bits) = G bits+D bits := by
    exact (Finset.sum_filter_add_sum_filter_not I (fun q => HasTruncatedSignWitness ω K R (W q))
      (fun q => v q bits)).symm
  have hIgood : good ⊆ I := Finset.filter_subset _ _
  have hgood : ∀ q ∈ good, HasTruncatedSignWitness ω K R (W q) := fun q hq => (Finset.mem_filter.mp hq).2
  have hDP (bits : State d → Bool) : (D bits)^2 ≤ (2*C)^2*I.card*bad.card := by
    have hD : |D bits| ≤ (bad.card : ℝ)*(2*C) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (by
        simpa only [Finset.sum_const,nsmul_eq_mul] using
          (Finset.sum_le_sum (fun q (_ : q ∈ bad) => hbound q bits)))
    have hbad : (bad.card : ℝ) ≤ I.card :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    have hs := pow_le_pow_left₀ (abs_nonneg _) hD 2
    rw [sq_abs,mul_pow] at hs
    have hh := mul_le_mul_of_nonneg_right hbad (show 0 ≤ (bad.card : ℝ)*(2*C)^2 by positivity)
    nlinarith only [hs,hh]
  have hGi : Integrable (fun bits => (G bits)^2) μ := by
    have hgm : Measurable G := Finset.measurable_sum _ fun q _ => hv q
    apply (integrable_const (((good.card : ℝ)*(2*C))^2)).mono' (hgm.pow_const 2).aestronglyMeasurable
    filter_upwards [] with bits
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
      (by simpa only [Finset.sum_const,nsmul_eq_mul] using
        (Finset.sum_le_sum (fun q (_ : q ∈ good) => hbound q bits)))) 2
  have hG := integral_zeroWindows_centered_sum_sq_le good rank hr ω W f C hC hf
  dsimp only at hG
  have hPair := truncatedWindowCollision_card_le ω K hB hR win hwin good (hIgood.trans hI) hgood
  have hgoodcard : (good.card : ℝ) ≤ I.card := Nat.cast_le.mpr (Finset.card_le_card hIgood)
  simp_rw [hsum]
  calc
    _ ≤ ∫ bits, 2*(G bits)^2+2*((2*C)^2*I.card*bad.card) ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((hGi.const_mul 2).add (integrable_const _))
      exact Eventually.of_forall (fun bits => by
        change (G bits+D bits)^2 ≤ 2*(G bits)^2+2*((2*C)^2*I.card*bad.card)
        have hh := hDP bits
        nlinarith only [hh,sq_nonneg (G bits-D bits)])
    _ = 2*(∫ bits, (G bits)^2 ∂μ)+2*((2*C)^2*I.card*bad.card) := by
      rw [integral_add (hGi.const_mul 2) (integrable_const _),integral_const_mul]
      simp
    _ ≤ _ := by
      have hPair' := (Nat.mono_cast (α := ℝ)) hPair
      push_cast at hPair'
      have hG' := (show (∫ bits, (G bits)^2 ∂μ) ≤ _ from hG).trans
        (mul_le_mul_of_nonneg_left hPair' (by positivity : 0 ≤ 4*C^2))
      have hh := mul_le_mul_of_nonneg_right hgoodcard (show
        0 ≤ 4*C^2*((win.card : ℝ)^2*R*2) by positivity)
      push_cast
      nlinarith only [hG',hh]

end LorentzMirror.Homogenization
