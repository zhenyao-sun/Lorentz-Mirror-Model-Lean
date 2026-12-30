import LorentzMirror.Homogenization.ZeroWalkEndpointCube
import LorentzMirror.Homogenization.ZeroWalkEndpointOscillation

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 850000 in
/-- The actual degree-weighted cube comparison used in slope uniqueness.
For radius (R>0) and threshold (s>0), the displacement tail is
bounded by (20) divided by (R^2), plus twice the stationary
oscillation on the endpoint cube divided by (s |D_R|). -/
theorem zeroWalkCubeOscillation_tail_le (L M K slope p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hf : ∀ a, Measurable (fun z => F z a))
    (hF : ∀ q z a a', F z (cellOffset B q+a') - F z (cellOffset B q+a) =
      F (shiftZeroObserved (B := B) q z) a' - F (shiftZeroObserved (B := B) q z) a)
    (center : RootedZeroSignedSample b d → ℝ) (hc : Measurable center)
    (n R : ℕ) (hR : 0 < R) (C s : ℝ) (hs : 0 < s)
    (hint : Integrable (fun h : ZeroWalkHistory b d B (n+1) =>
      ‖realSite (zeroWalkHistoryPosition L M K slope (n+1) h) -
        realSite (walkCellSite B 0 (zeroWalkHistoryStart (n+1) h).2)‖^2)
        (zeroWalkFinitePathLaw L M K slope p rank hr true (n+1)))
    (hbound :
      (∫ h : ZeroWalkHistory b d B (n+1),
        ‖realSite (zeroWalkHistoryPosition L M K slope (n+1) h) -
          realSite (walkCellSite B 0 (zeroWalkHistoryStart (n+1) h).2)‖^2
          ∂zeroWalkFinitePathLaw L M K slope p rank hr true (n+1)) ≤ C * (n+1)) :
    let μ := zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr true (n+1)
    let τ := zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank
    let start := zeroWalkHistoryStart (b := b) (d := d) (B := B) (n+1)
    let V := zeroWalkCellWindow d (3*R)
    let U := zeroWalkCellWindow d R
    (∫⁻ h, if s < |F (start h).1 (zeroWalkHistoryPosition L M K slope (n+1) h) -
                  F (start h).1 (walkCellSite B 0 (start h).2)| then 1 else 0 ∂μ) ≤
      ENNReal.ofReal (C*(n+1)/(R : ℝ)^2) +
        2 * (U.card : ℝ≥0∞)⁻¹ * ENNReal.ofReal s⁻¹ *
          (∫⁻ v, ∑ q ∈ V, ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F center q v) ∂τ) := by
  let U := zeroWalkCellWindow d R
  let V := zeroWalkCellWindow d (3*R)
  let W := zeroWalkCellWindow d (2*R)
  let τ := zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank
  let f (q : Site d) (v : ZeroWalkView b d B) :=
    ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F center q v)
  have hU : U.Nonempty := ⟨0,(mem_zeroWalkCellWindow R 0).mpr fun _ => by simp⟩
  have hUV : U ⊆ V := by
    intro q hq
    have hW : (0 : Site d) ∈ W := (mem_zeroWalkCellWindow _ _).mpr fun _ => by simp
    simpa only [add_zero] using zeroWalkCellWindow_add_mem R q 0 hq hW
  have hs₀ : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
  have he (D : Finset (Site d)) :
      (∫⁻ v, ∑ q ∈ D, ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F center q v / s) ∂τ) =
        ENNReal.ofReal s⁻¹ * (∫⁻ v, ∑ q ∈ D, f q v ∂τ) := by
    simp_rw [div_eq_inv_mul,ENNReal.ofReal_mul hs₀,← Finset.mul_sum]
    exact lintegral_const_mul _ (Finset.measurable_sum _ fun q _ =>
      (measurable_zeroWalkAbsoluteOscillation p rank hr F hf center hc q).ennreal_ofReal)
  have h := zeroWalkPotentialDifference_tail_le L M K slope p rank hr hb hmiss hpos F hf hF center hc
    n U V W hU (fun q hq a ha => zeroWalkCellWindow_add_mem R q a hq ha) s hs
  dsimp only at h
  rw [he U,he V] at h
  refine h.trans ?_
  have hdis := zeroWalkEndpointCube_tail_le L M K slope p rank hr n R hR C hint hbound
  have hmono : (∫⁻ v, ∑ q ∈ U, f q v ∂τ) ≤ ∫⁻ v, ∑ q ∈ V, f q v ∂τ :=
    lintegral_mono fun v => Finset.sum_le_sum_of_subset_of_nonneg hUV (fun _ _ _ => zero_le)
  simp only [two_mul,add_mul,mul_assoc,← add_assoc]
  exact add_le_add (add_le_add hdis (mul_le_mul_right (mul_le_mul_right hmono _) _)) le_rfl

end LorentzMirror.Homogenization
