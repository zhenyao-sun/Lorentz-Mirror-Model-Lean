import LorentzMirror.Homogenization.SignedErgodicity.ObservedCylinderVariance
import LorentzMirror.Homogenization.SignedErgodicity.UnsignedFactor
import LorentzMirror.Homogenization.SignedErgodicity.UnsignedErgodic

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology symmDiff

namespace LorentzMirror.Homogenization

open Moments Retention
open Moments.CutVolume

variable {B b : ℕ} [NeZero B] [NeZero b]

private theorem bounded_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (h : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' h.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

private theorem indicator_sq_diff {α : Type*} (A C : Set α) (x : α) :
    (A.indicator (fun _ => (1 : ℝ)) x-C.indicator (fun _ => (1 : ℝ)) x)^2 =
      (A ∆ C).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hA : x ∈ A <;> by_cases hC : x ∈ C <;> simp [Set.indicator_apply,hA,hC,symmDiff_def]

set_option maxHeartbeats 1800000 in
/-- An invariant event of the actual signed law agrees almost
everywhere with an event of the original unsigned geometry. -/
theorem observedInvariant_event_factors {n : ℕ} (p slope : ℝ) (axis : Fin (n+3))
    (hb : 3 ≤ b) (L K M : ℕ) (hK : K < B) (hs : 2*((n+3 : ℕ) : ℝ) < slope)
    (hP : 0 < B^((n+3)-1)-2*(K*B^((n+3)-2)))
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (hmiss : ∀ a : State (n+3), unsignedZeroLaw b (n+3) p
      (rootedZeroCutMiss (B := B) (b := b) L M K slope a) = 0)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (A : Set (RootedZeroSignedSample b (n+3))) (hA : MeasurableSet A)
    (hInv : ∀ q : Site (n+3),
      shiftZeroObserved (B := B) q ⁻¹' A =ᵐ[zeroObservedLaw b (n+3) p rank] A) :
    ∃ E : Set (RootedZeroCutSample b (n+3)), MeasurableSet E ∧
      A =ᵐ[zeroObservedLaw b (n+3) p rank] Prod.fst ⁻¹' E := by
  let d := n+3
  let μ := unsignedZeroLaw b d p
  let ν := commonSignLaw d
  let P := μ.prod ν
  let Q := zeroObservedLaw b d p rank
  let obs := observeZeroSigns (b := b) rank
  let At := obs ⁻¹' A
  let U := At.indicator (fun _ => (1 : ℝ))
  let I (k : ℕ) := cellSites (0 : Site d) (b^k)
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ unsignedZeroLaw; infer_instance
  let : IsProbabilityMeasure ν := by unfold ν commonSignLaw; infer_instance
  let : IsProbabilityMeasure P := by unfold P; infer_instance
  have hobs : MeasurePreserving obs P Q := observeZeroSigns_preserves p rank hr
  have hU : Measurable U := measurable_const.indicator (hobs.measurable hA)
  have hU₀ (x) : 0 ≤ U x := by by_cases h : x ∈ At <;> simp [U,h]
  have hU₁ (x) : U x ≤ 1 := by by_cases h : x ∈ At <;> simp [U,h]
  have happrox : ∀ ε > (0 : ℝ), ∃ u : RootedZeroCutSample b d → ℝ,
      Integrable (fun x => ∫ y, (U (x,y)-u x)^2 ∂ν) μ ∧
        (∫ x, ∫ y, (U (x,y)-u x)^2 ∂ν ∂μ) ≤ ε := by
    intro ε hε
    obtain ⟨C,hC,herr⟩ := exists_observedSignCylinder_near p rank hA
      (ENNReal.ofReal_pos.mpr (show 0 < ε/8 by positivity))
    obtain ⟨S,D,hD,rfl⟩ := hC
    let Cy : Set (RootedZeroSignedSample b d) :=
      (fun z => (z.1,S.restrict z.2)) ⁻¹' D
    let F := D.indicator (fun _ => (1 : ℝ))
    let R (q : Site d) (z : RootedZeroSignedSample b d) :=
      (shiftZeroObserved (B := B) q (obs z))
    let G (q : Site d) (z : RootedZeroSignedSample b d) := Cy.indicator (fun _ => (1 : ℝ)) (R q z)
    have hG₀ (q z) : 0 ≤ G q z := by by_cases hz : R q z ∈ Cy <;> simp [G,hz]
    have hG₁ (q z) : G q z ≤ 1 := by by_cases hz : R q z ∈ Cy <;> simp [G,hz]
    have hCy : MeasurableSet Cy := (measurable_fst.prodMk
      (S.measurable_restrict.comp measurable_snd)) hD
    have hR (q) : MeasurePreserving (R q) P Q :=
      (shiftZeroObserved_preserves p q rank hr).comp hobs
    have hG (q) : Measurable (G q) := (measurable_const.indicator hCy).comp (hR q).measurable
    have hd (q) : (∫ z, (U z-G q z)^2 ∂P) = Q.real (A ∆ Cy) := by
      have hAe : ∀ᵐ z ∂P, R q z ∈ A ↔ z ∈ At :=
        hobs.quasiMeasurePreserving.ae ((hInv q).mono fun z hz => Iff.of_eq hz)
      calc
        _ = ∫ z, (A ∆ Cy).indicator (fun _ => (1 : ℝ)) (R q z) ∂P := by
          apply integral_congr_ae
          filter_upwards [hAe] with z hz
          have he : U z = A.indicator (fun _ => (1 : ℝ)) (R q z) := by
            simp only [U,Set.indicator_apply,hz]
          rw [he]
          exact indicator_sq_diff A Cy (R q z)
        _ = _ := by
          rw [← integral_map (hR q).measurable.aemeasurable
            ((measurable_const.indicator (hA.symmDiff hCy)).aestronglyMeasurable), (hR q).map_eq,
            integral_indicator_const (1 : ℝ) (hA.symmDiff hCy),smul_eq_mul,mul_one]
    have hδ : Q.real (A ∆ Cy) ≤ ε/8 := by
      rw [symmDiff_comm]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top herr.le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hvar := tendsto_observedCylinder_centeredVariance (B := B) (b := b) p slope axis hb
      L K M hK hs hP hη transverse hne hmiss rank hr S F 1 zero_le_one
      (fun z => by by_cases h : z ∈ D <;> simp [F,h])
    obtain ⟨k,hk⟩ := (Metric.tendsto_atTop.mp hvar) (ε/8) (by positivity)
    let N : ℝ := (I k).card
    have hN : 0 < N := by
      apply Nat.cast_pos.mpr
      apply Finset.card_pos.mpr
      refine ⟨0,mem_cellSites_iff_coordinates.mpr (fun i => ?_)⟩
      have hb' : 0 < b^k := pow_pos (NeZero.pos b) _
      simp only [Pi.zero_apply,zero_add,le_refl,true_and]
      exact_mod_cast hb'
    let H (z : RootedZeroSignedSample b d) := (∑ q ∈ I k, G q z)/N
    have hH : Measurable H := (Finset.measurable_sum _ fun q _ => hG q).div_const N
    have hH₀ (x) : 0 ≤ H x := div_nonneg (Finset.sum_nonneg (fun q _ => hG₀ q x)) hN.le
    have hH₁ (x) : H x ≤ 1 := by
      apply (div_le_iff₀ hN).mpr
      simpa only [one_mul,Finset.sum_const,nsmul_eq_mul,mul_one] using
        (Finset.sum_le_sum (fun q (_ : q ∈ I k) => hG₁ q x))
    let m (z : RootedZeroCutSample b d) := ∫ tape, H (z,tape) ∂ν
    have hM : Measurable m := hH.stronglyMeasurable.integral_prod_right'.measurable
    have hm₀ (x) : 0 ≤ m x := integral_nonneg fun y => hH₀ (x,y)
    have hm₁ (x) : m x ≤ 1 := by
      have hHi : Integrable (fun y => H (x,y)) ν :=
        bounded_integrable (hH.comp (measurable_const.prodMk measurable_id)) 1
          (fun y => by rw [abs_of_nonneg (hH₀ (x,y))]; exact hH₁ (x,y))
      have hh := integral_mono hHi (integrable_const (1 : ℝ)) (fun y => hH₁ (x,y))
      simpa using hh
    let f₁ (z : RootedZeroSignedSample b d) := (U z-H z)^2
    let f₂ (z : RootedZeroSignedSample b d) := (H z-m z.1)^2
    let f₃ (z : RootedZeroSignedSample b d) := (U z-m z.1)^2
    have hi₁ : Integrable f₁ P := bounded_integrable ((hU.sub hH).pow_const 2) 1 fun z => by
      dsimp [f₁]; rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith only [hU₀ z,hU₁ z,hH₀ z,hH₁ z,
        mul_nonneg (sub_nonneg.mpr (hH₁ z)) (hH₀ z),
        mul_nonneg (sub_nonneg.mpr (hU₁ z)) (hU₀ z),mul_nonneg (hH₀ z) (hU₀ z)]
    have hi₂ : Integrable f₂ P := bounded_integrable ((hH.sub (hM.comp measurable_fst)).pow_const 2) 1 fun z => by
      dsimp only [f₂]; rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith only [hH₀ z,hH₁ z,hm₀ z.1,hm₁ z.1,
        mul_nonneg (sub_nonneg.mpr (hH₁ z)) (hH₀ z),
        mul_nonneg (sub_nonneg.mpr (hm₁ z.1)) (hm₀ z.1),mul_nonneg (hH₀ z) (hm₀ z.1)]
    have hi₃ : Integrable f₃ P := bounded_integrable ((hU.sub (hM.comp measurable_fst)).pow_const 2) 1 fun z => by
      dsimp only [f₃]; rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith only [hU₀ z,hU₁ z,hm₀ z.1,hm₁ z.1,
        mul_nonneg (sub_nonneg.mpr (hU₁ z)) (hU₀ z),
        mul_nonneg (sub_nonneg.mpr (hm₁ z.1)) (hm₀ z.1),mul_nonneg (hU₀ z) (hm₀ z.1)]
    refine ⟨m,hi₃.integral_prod_left,?_⟩
    change (∫ x, ∫ y, f₃ (x,y) ∂ν ∂μ) ≤ ε
    rw [← integral_prod _ hi₃]
    have ker (z : RootedZeroSignedSample b d) : f₁ z ≤ (∑ q ∈ I k, (U z-G q z)^2)/N := by
      have hh := Finset.sum_mul_sq_le_sq_mul_sq (I k) (fun _ => (1 : ℝ)) (fun q => U z-G q z)
      simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,
        Finset.sum_sub_distrib] at hh
      change (N*U z - ∑ q ∈ I k,G q z)^2 ≤ N*(∑ q ∈ I k,(U z-G q z)^2) at hh
      change (U z-(∑ q ∈ I k,G q z)/N)^2 ≤ _
      apply (le_div_iff₀ hN).mpr
      have he : (U z-(∑ q ∈ I k,G q z)/N)^2*N^2 = (N*U z-∑ q ∈ I k,G q z)^2 := by
        field_simp [hN.ne']
      apply (le_of_mul_le_mul_right ?_ hN)
      nlinarith only [he,hh]
    have hiq (q : Site d) : Integrable (fun z => (U z-G q z)^2) P :=
      bounded_integrable ((hU.sub (hG q)).pow_const 2) 1 (fun z => by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith only [hU₀ z,hU₁ z,hG₀ q z,hG₁ q z,
          mul_nonneg (sub_nonneg.mpr (hU₁ z)) (hU₀ z),
          mul_nonneg (sub_nonneg.mpr (hG₁ q z)) (hG₀ q z),mul_nonneg (hU₀ z) (hG₀ q z)])
    have hfi₁ : (∫ z, f₁ z ∂P) ≤ ε/8 := by
      refine (integral_mono hi₁ ((integrable_finsetSum _ (fun q _ => hiq q)).div_const N) ker).trans ?_
      rw [integral_div,integral_finsetSum _ (fun q _ => hiq q)]
      change (∑ q ∈ I k, ∫ z, (U z-G q z)^2 ∂P)/N ≤ ε/8
      simp_rw [hd]
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm, mul_div_cancel_right₀ _ hN.ne']
      exact hδ
    have hfi₂ : (∫ z, f₂ z ∂P) ≤ ε/8 := by
      rw [integral_prod _ hi₂]
      let A (q : Site d) (z : RootedZeroSignedSample b d) :=
        let w := shiftZeroObserved (B := B) q (obs z)
        F (w.1,S.restrict w.2)
      have hGA (q z) : G q z = A q z := by
        simp [G,A,Cy,Set.indicator_apply,R,F]
      have hcent (x : RootedZeroCutSample b d) (y : State d → Bool) :
          f₂ (x,y) = (∑ q ∈ I k,(A q (x,y)-∫ tape, A q (x,tape) ∂ν))^2/N^2 := by
        change ((∑ q ∈ I k, G q (x,y))/N-(∫ tape, (∑ q ∈ I k,G q (x,tape))/N ∂ν))^2 = _
        have hgq (q : Site d) : Integrable (fun tape => G q (x,tape)) ν :=
          bounded_integrable ((hG q).comp (measurable_const.prodMk measurable_id)) 1
            (fun tape => by rw [abs_of_nonneg (hG₀ q _)]; exact hG₁ q _)
        rw [integral_div,integral_finsetSum _ (fun q _ => hgq q),← sub_div,div_pow,
          Finset.sum_sub_distrib]
        simp_rw [hGA]
      simp_rw [hcent,integral_div]
      have hh := hk k le_rfl
      rw [Real.dist_eq,sub_zero] at hh
      exact (le_abs_self _).trans hh.le
    have hfi₃ := integral_mono hi₃ ((hi₁.const_mul 2).add (hi₂.const_mul 2))
      (fun z => show f₃ z ≤ 2*f₁ z+2*f₂ z by
        dsimp only [f₃,f₁,f₂]
        nlinarith only [sq_nonneg (U z-2*H z+m z.1)])
    simp only [Pi.add_apply] at hfi₃
    rw [integral_add (hi₁.const_mul 2) (hi₂.const_mul 2),integral_const_mul,integral_const_mul] at hfi₃
    linarith only [hfi₁,hfi₂,hfi₃,hε]
  obtain ⟨E,hE,he⟩ := exists_factor_event_of_integral_sq_approx μ ν At
    (hobs.measurable hA) happrox
  refine ⟨E,hE,?_⟩
  apply measure_symmDiff_eq_zero_iff.mp
  have hm : MeasurableSet (A ∆ (Prod.fst ⁻¹' E)) := hA.symmDiff (measurable_fst hE)
  change Q (A ∆ (Prod.fst ⁻¹' E)) = 0
  rw [← hobs.map_eq,Measure.map_apply hobs.measurable hm]
  exact measure_symmDiff_eq_zero_iff.mpr he

/-- The original uncut signed observation law is ergodic under
whole-cell translations. The statement uses the actual source-law
no-missed-ray estimate and the physical finite geometry parameters. -/
theorem observedZero_invariant_aeconst {n : ℕ} (p slope : ℝ) (axis : Fin (n+3))
    (hb : 3 ≤ b) (L K M : ℕ) (hK : K < B) (hs : 2*((n+3 : ℕ) : ℝ) < slope)
    (hP : 0 < B^((n+3)-1)-2*(K*B^((n+3)-2)))
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (hmiss : ∀ a : State (n+3), unsignedZeroLaw b (n+3) p
      (rootedZeroCutMiss (B := B) (b := b) L M K slope a) = 0)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (A : Set (RootedZeroSignedSample b (n+3))) (hA : MeasurableSet A)
    (hInv : ∀ q : Site (n+3),
      shiftZeroObserved (B := B) q ⁻¹' A =ᵐ[zeroObservedLaw b (n+3) p rank] A) :
    (∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, z ∈ A) ∨
      (∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, z ∉ A) := by
  let d := n+3
  let μ := unsignedZeroLaw b d p
  let ν := commonSignLaw d
  let Q := zeroObservedLaw b d p rank
  let : IsProbabilityMeasure ν := by unfold ν commonSignLaw; infer_instance
  have hobs : MeasurePreserving (observeZeroSigns (b := b) rank) (μ.prod ν) Q :=
    observeZeroSigns_preserves p rank hr
  have hproj : MeasurePreserving (Prod.fst : RootedZeroSignedSample b d → RootedZeroCutSample b d) Q μ := by
    refine ⟨measurable_fst,?_⟩
    rw [← hobs.map_eq,Measure.map_map measurable_fst hobs.measurable]
    exact (measurePreserving_fst (μ := μ) (ν := ν)).map_eq
  obtain ⟨E,hE,he⟩ := observedInvariant_event_factors (B := B) p slope axis hb
    L K M hK hs hP hη transverse hne hmiss rank hr A hA hInv
  have hEInv (q : Site d) : translateZeroGeometry (B := B) q ⁻¹' E =ᵐ[μ] E := by
    let T := shiftZeroObserved (B := B) (b := b) q
    have hT : MeasurePreserving T Q Q := shiftZeroObserved_preserves p q rank hr
    have hpre : T ⁻¹' A =ᵐ[Q] T ⁻¹' (Prod.fst ⁻¹' E) := hT.quasiMeasurePreserving.ae he
    have hEq : T ⁻¹' (Prod.fst ⁻¹' E) =ᵐ[Q] Prod.fst ⁻¹' E :=
      (hpre.symm.trans (hInv q)).trans he
    apply measure_symmDiff_eq_zero_iff.mp
    have hm : MeasurableSet ((translateZeroGeometry (B := B) q ⁻¹' E) ∆ E) :=
      ((translateZeroGeometry_preserves (B := B) p q).measurable hE).symmDiff hE
    rw [← hproj.map_eq,Measure.map_apply hproj.measurable hm]
    exact measure_symmDiff_eq_zero_iff.mpr hEq
  rcases unsignedZero_invariant_aeconst (B := B) (d := d) (by dsimp [d]; omega) p hE hEInv with h | h
  · left
    filter_upwards [hproj.quasiMeasurePreserving.ae h,he] with z hz hh
    exact (Iff.of_eq hh).mpr hz
  · right
    filter_upwards [hproj.quasiMeasurePreserving.ae h,he] with z hz hh
    exact fun ha => hz ((Iff.of_eq hh).mp ha)

end LorentzMirror.Homogenization
