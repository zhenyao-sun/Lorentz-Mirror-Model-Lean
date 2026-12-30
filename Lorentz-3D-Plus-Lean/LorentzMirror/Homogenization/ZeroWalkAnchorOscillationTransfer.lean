import LorentzMirror.Homogenization.ZeroWalkEndpointPalm
import LorentzMirror.Homogenization.ZeroWalkEndpointCube

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 800000 in
/-- Transfer the original-law anchor oscillation to the actual
degree-weighted walk. The only route estimate needed here is the
one-cell expected absolute potential difference under the Palm law. -/
theorem zeroWalkPalm_anchorOscillationWindow_le (L M K slope p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hf : ∀ a, Measurable (fun z => F z a))
    (hF : ∀ q z a a', F z (cellOffset B q+a') - F z (cellOffset B q+a) =
      F (shiftZeroObserved (B := B) q z) a' - F (shiftZeroObserved (B := B) q z) a)
    (center : RootedZeroSignedSample b d → ℝ) (hc : Measurable center)
    (V : Finset (Site d)) :
    let μ := zeroObservedLaw b d p rank
    let τ := zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank
    let c (q : Site d) (z : RootedZeroSignedSample b d) :=
      F z (zeroObservedAnchorSite (B := B) L M K slope q z)
    let N := (zeroWalkRootMass (B := B) (b := b) L M K slope p rank)⁻¹ *
      ((B^d : ℕ) : ℝ≥0∞) * (Fintype.card (Port d) : ℝ≥0∞)
    (∫⁻ v, ∑ q ∈ V, ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F center q v) ∂τ) ≤
      (V.card : ℝ≥0∞) *
        (∫⁻ v, ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F (c 0) 0 v) ∂τ) +
      N * (∫⁻ z, ∑ q ∈ V, ENNReal.ofReal |c q z-center z| ∂μ) := by
  intro μ τ c N
  let u q v := ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F center q v)
  let w q z := ENNReal.ofReal |c q z-center z|
  let J := ∫⁻ v, ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F (c 0) 0 v) ∂τ
  have hu q : Measurable (u q) :=
    (measurable_zeroWalkAbsoluteOscillation p rank hr F hf center hc q).ennreal_ofReal
  have hw q : Measurable (w q) := by
    have hA : Measurable (c q) :=
      (measurable_from_prod_countable_left (f := Function.uncurry F) hf).comp
        (measurable_id.prodMk (measurable_zeroObservedAnchorSite (B := B) L M K slope q))
    simpa only [w,Real.norm_eq_abs,Pi.sub_apply] using (hA.sub hc).norm.ennreal_ofReal
  have hq (q : Site d) : (∫⁻ v, u q v ∂τ) ≤ J + N * ∫⁻ z, w q z ∂μ := by
    have h := zeroWalkPalm_anchor_weighted_le (B := B) (b := b) L M K slope p rank hr F hf center hc q
    dsimp only at h
    have hv := zeroWalkPalm_absoluteCellTest (B := B) (b := b) L M K slope p rank hr q
      (fun z t => ENNReal.ofReal |F z (walkCellSite B q t) - c q z|) (by
        intro t
        have hA : Measurable (c q) :=
          (measurable_from_prod_countable_left (f := Function.uncurry F) hf).comp
            (measurable_id.prodMk (measurable_zeroObservedAnchorSite (B := B) L M K slope q))
        simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((hf (walkCellSite B q t)).sub hA).norm.ennreal_ofReal)
    have hx := zeroWalkPalm_withinAnchor_eq_root (B := B) (b := b) L M K slope p rank F hF q
    dsimp only at hx
    change (∫⁻ v, ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F (c q) q v) ∂τ) = J at hx
    change (∫⁻ v, ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F (c q) q v) ∂τ) = _ at hv
    exact h.trans_eq (by rw [← hv,hx])
  calc
    _ = ∑ q ∈ V, ∫⁻ v, u q v ∂τ := lintegral_finsetSum' _ fun q _ => (hu q).aemeasurable
    _ ≤ ∑ q ∈ V, (J + N * ∫⁻ z, w q z ∂μ) := Finset.sum_le_sum fun q _ => hq q
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
        ← lintegral_finsetSum' _ (fun q _ => (hw q).aemeasurable)]

end LorentzMirror.Homogenization
