import LorentzMirror.Homogenization.SignedErgodicity.UnsignedCorrelation
import Mathlib.Dynamics.Ergodic.Action.Basic

open MeasureTheory Set Filter
open scoped Classical BigOperators ENNReal symmDiff

namespace LorentzMirror.Homogenization

open Moments Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- An invariant measurable event for the actual unsigned law has
probability zero or one. Finite cylinders are averaged across every
residue using remote representatives with disjoint physical reads. -/
theorem unsignedZero_invariant_aeconst (hd : 0 < d) (p : ℝ)
    {E : Set (RootedZeroCutSample b d)} (hE : MeasurableSet E)
    (hinv : ∀ q : Site d, translateZeroGeometry (B := B) q ⁻¹' E =ᵐ[unsignedZeroLaw b d p] E) :
    (∀ᵐ z ∂unsignedZeroLaw b d p, z ∈ E) ∨ (∀ᵐ z ∂unsignedZeroLaw b d p, z ∉ E) := by
  let μ := unsignedZeroLaw b d p
  have hE0 : 0 ≤ μ.real E := ENNReal.toReal_nonneg
  have hE1 : μ.real E ≤ 1 := measureReal_le_one
  have hsq : μ.real E ≤ (μ.real E)^2 := by
    apply le_of_forall_pos_le_add
    intro t ht
    let ε := t/4
    have hε : 0 < ε := by positivity
    obtain ⟨A,⟨n,S,U,rfl⟩,hAε⟩ := exists_unsignedCylinder_near p hE
      (ENNReal.ofReal_pos.mpr hε)
    let H : Set (RootedZeroCutSample b d) := unsignedRead n S ⁻¹' U
    have hH : MeasurableSet H := measurable_unsignedRead n S U.to_countable.measurableSet
    have hreal : μ.real (H ∆ E) ≤ ε := by
      exact (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hAε
        |>.le.trans_eq (ENNReal.toReal_ofReal hε.le)
    have hH0 : 0 ≤ μ.real H := ENNReal.toReal_nonneg
    have hH1 : μ.real H ≤ 1 := measureReal_le_one
    have hHE : μ.real H - μ.real E ≤ ε :=
      (le_abs_self _).trans ((abs_measureReal_sub_le_measureReal_symmDiff
        hH.nullMeasurableSet hE.nullMeasurableSet).trans hreal)
    obtain ⟨q,hq⟩ := exists_unsignedCylinder_square_average (B := B) p hd n S U
    have hcorr (r : AmbientCell d (b^n)) :
        μ.real E ≤ μ.real (H ∩ translateZeroGeometry (B := B) (q r) ⁻¹' H) + 2*ε := by
      let s := translateZeroGeometry (B := B) (b := b) (q r)
      have hs : MeasurePreserving s μ μ := translateZeroGeometry_preserves p (q r)
      have hEinter : E ∩ s ⁻¹' E =ᵐ[μ] E := by
        filter_upwards [hinv (q r)] with z hz
        simp only [mem_inter_iff,show (z ∈ s ⁻¹' E) = (z ∈ E) from hz,and_self]
      have hsub : (E ∩ s ⁻¹' E) ∆ (H ∩ s ⁻¹' H) ⊆ (H ∆ E) ∪ s ⁻¹' (H ∆ E) := by
        intro z hz
        simp only [mem_symmDiff,mem_union,mem_preimage,mem_inter_iff] at hz ⊢
        tauto
      have hdiff : μ.real ((E ∩ s ⁻¹' E) ∆ (H ∩ s ⁻¹' H)) ≤ 2*ε := by
        apply (measureReal_mono hsub).trans
        refine (measureReal_union_le _ _).trans ?_
        rw [hs.measureReal_preimage (hH.symmDiff hE).nullMeasurableSet]
        linarith
      have habs := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ)
        (hE.inter (hs.measurable hE)).nullMeasurableSet (hH.inter (hs.measurable hH)).nullMeasurableSet
      rw [measureReal_congr hEinter] at habs
      linarith only [le_abs_self (μ.real E - μ.real (H ∩ s ⁻¹' H)),habs,hdiff]
    let k : ℝ := Fintype.card (AmbientCell d (b^n))
    have hk : 0 < k := by dsimp [k]; positivity
    have hm : μ.real E ≤ (μ.real H)^2+2*ε := by
      have hh := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hcorr r)
      rw [Finset.sum_const,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
      have hq' := (div_eq_iff hk.ne').mp hq
      change k*μ.real E ≤ _ at hh
      rw [hq'] at hh
      change k*μ.real E ≤ (μ.real H)^2*k+k*(2*ε) at hh
      exact (le_of_mul_le_mul_left (by nlinarith only [hh]) hk)
    have hbound : (μ.real H)^2 - (μ.real E)^2 ≤ 2*ε := by
      have h₁ := mul_le_mul_of_nonneg_right hHE (show 0 ≤ μ.real H+μ.real E by positivity)
      have h₂ := mul_le_mul_of_nonneg_left (show μ.real H+μ.real E ≤ 2 by linarith) hε.le
      nlinarith only [h₁,h₂]
    dsimp [ε] at hm hbound
    linarith only [hm,hbound]
  have hzero : μ.real E = 0 ∨ μ.real E = 1 := by
    have hmul : μ.real E * (1-μ.real E) ≤ 0 := by nlinarith only [hsq]
    have hz := le_antisymm hmul (mul_nonneg hE0 (sub_nonneg.mpr hE1))
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases hzero with hz | hz
  · right
    rw [ae_iff]
    have hm : μ E = 0 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ E)]
      change ENNReal.ofReal (μ.real E) = 0
      rw [hz,ENNReal.ofReal_zero]
    change μ {a | ¬ a ∉ E} = 0
    suffices ({a : RootedZeroCutSample b d | ¬ a ∉ E} : Set _) = E by rwa [this]
    ext a
    simp
  · left
    rw [ae_iff]
    have he := measureReal_add_measureReal_compl (μ := μ) hE
    have he' : μ.real Eᶜ = 0 := by rw [probReal_univ,hz] at he; linarith
    change μ Eᶜ = 0
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Eᶜ)]
    change ENNReal.ofReal (μ.real Eᶜ) = 0
    rw [he',ENNReal.ofReal_zero]

end LorentzMirror.Homogenization
