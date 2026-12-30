import LorentzMirror.Homogenization.ZeroWalkAveragedEndpoints

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- A test of the potential in absolute cell coordinates, given the
actual view recentered at that cell. Both endpoint tests use the same
random center in the original coordinate frame. -/
noncomputable def zeroWalkAbsoluteOscillation
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (center : RootedZeroSignedSample b d → ℝ)
    (q : Site d) (v : ZeroWalkView b d B) : ℝ :=
  let z := shiftZeroObserved (B := B) (-q) v.1
  |F z (walkCellSite B q v.2) - center z|

theorem measurable_zeroWalkAbsoluteOscillation (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hF : ∀ a, Measurable (fun z => F z a)) (center : RootedZeroSignedSample b d → ℝ)
    (hc : Measurable center) (q : Site d) :
    Measurable (zeroWalkAbsoluteOscillation (B := B) F center q) := by
  apply measurable_from_prod_countable_left
  intro t
  have hr' := (shiftZeroObserved_preserves (B := B) (b := b) p (-q) rank hr).measurable
  simpa only [Real.norm_eq_abs,zeroWalkAbsoluteOscillation,Function.comp_apply,Pi.sub_apply] using (((hF (walkCellSite B q t)).sub hc).comp hr').norm

set_option maxHeartbeats 900000 in
/-- The exact averaged Markov bound for endpoint potential differences.
The first term is the probability of an excessive cell displacement.
The two other terms are stationary degree-weighted absolute
oscillations, read in the same sample and from the same center. -/
theorem zeroWalkPotentialDifference_tail_le (L M K slope p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hf : ∀ a, Measurable (fun z => F z a))
    (hF : ∀ q z a a', F z (cellOffset B q+a') - F z (cellOffset B q+a) =
      F (shiftZeroObserved (B := B) q z) a' - F (shiftZeroObserved (B := B) q z) a)
    (center : RootedZeroSignedSample b d → ℝ) (hc : Measurable center)
    (n : ℕ) (U V W : Finset (Site d)) (hU : U.Nonempty)
    (hVW : ∀ q ∈ U, ∀ a ∈ W, q+a ∈ V)
    (s : ℝ) (hs : 0 < s) :
    let μ := zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr true (n+1)
    let τ := zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank
    let start := zeroWalkHistoryStart (b := b) (d := d) (B := B) (n+1)
    let off h := ∑ j : Fin (n+1), zeroWalkRecordOffset (zeroWalkHistoryRecords L M K slope true (n+1) h j)
    let osc q v := ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F center q v / s)
    (∫⁻ h, if s < |F (start h).1 (zeroWalkHistoryPosition L M K slope (n+1) h) -
                  F (start h).1 (walkCellSite B 0 (start h).2)| then 1 else 0 ∂μ) ≤
      (∫⁻ h, if off h ∈ W then 0 else 1 ∂μ) +
      (U.card : ℝ≥0∞)⁻¹ * (∫⁻ v, ∑ q ∈ U, osc q v ∂τ) +
      (U.card : ℝ≥0∞)⁻¹ * (∫⁻ v, ∑ q ∈ V, osc q v ∂τ) := by
  let μ := zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr true (n+1)
  let τ := zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank
  let start := zeroWalkHistoryStart (b := b) (d := d) (B := B) (n+1)
  let last := zeroWalkHistoryView (b := b) (d := d) (B := B) L M K slope (n+1)
  let off (h : ZeroWalkHistory b d B (n+1)) :=
    ∑ j : Fin (n+1), zeroWalkRecordOffset (zeroWalkHistoryRecords L M K slope true (n+1) h j)
  let osc q v := ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F center q v / s)
  let X (h : ZeroWalkHistory b d B (n+1)) := if s < |F (start h).1
      (zeroWalkHistoryPosition L M K slope (n+1) h) - F (start h).1 (walkCellSite B 0 (start h).2)|
    then (1 : ℝ≥0∞) else 0
  let T (h : ZeroWalkHistory b d B (n+1)) := if off h ∈ W then (0 : ℝ≥0∞) else 1
  let P (h : ZeroWalkHistory b d B (n+1)) := ∑ q ∈ U, osc q (start h)
  let E (h : ZeroWalkHistory b d B (n+1)) := zeroWalkEndpointWindow U V osc (off h) (last h)
  have ho q : Measurable (osc q) :=
    ((measurable_zeroWalkAbsoluteOscillation p rank hr F hf center hc q).div_const _).ennreal_ofReal
  have hpoint (h : ZeroWalkHistory b d B (n+1)) (q : Site d) (hq : q ∈ U) :
      X h ≤ T h + osc q (start h) + (if q+off h ∈ V then osc (q+off h) (last h) else 0) := by
    by_cases hh : off h ∈ W
    · have he := hVW q hq (off h) hh
      simp only [T,hh,ite_true,zero_add,he]
      let z := shiftZeroObserved (B := B) (-q) (start h).1
      have hz : shiftZeroObserved (B := B) q z = (start h).1 := by
        rw [show z = _ from rfl,shiftZeroObserved_add,neg_add_cancel,shiftZeroObserved_zero]
      have hz' : shiftZeroObserved (B := B) (-(q+off h)) (last h).1 = z := by
        rw [show (last h).1 = shiftZeroObserved (B := B) (off h) (start h).1 from
          zeroWalkHistoryView_geometry L M K slope (n+1) h,shiftZeroObserved_add]
        congr 1
        abel
      have hp : F (start h).1 (zeroWalkHistoryPosition L M K slope (n+1) h) -
          F (start h).1 (walkCellSite B 0 (start h).2) =
          F z (walkCellSite B (q+off h) (last h).2) - F z (walkCellSite B q (start h).2) := by
        have hq' := hF q z (walkCellSite B 0 (start h).2) (walkCellSite B (off h) (last h).2)
        rw [walkCellSite_translate,walkCellSite_translate,add_zero,hz] at hq'
        exact hq'.symm
      unfold X osc zeroWalkAbsoluteOscillation
      rw [hp,hz']
      change (if _ then _ else _) ≤ ENNReal.ofReal (|F z (walkCellSite B q (start h).2)-center z| / s) +
        ENNReal.ofReal (|F z (walkCellSite B (q+off h) (last h).2)-center z| / s)
      split
      · rename_i hh
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rw [← add_div,le_div_iff₀ hs,one_mul]
        have ht := abs_sub (F z (walkCellSite B (q+off h) (last h).2)-center z)
          (F z (walkCellSite B q (start h).2)-center z)
        rw [sub_sub_sub_cancel_right] at ht
        linarith
      · exact zero_le
    · simp only [T,hh,ite_false]
      exact (show X h ≤ 1 by unfold X; split <;> simp).trans (le_add_right (le_add_right le_rfl))
  have hsum (h : ZeroWalkHistory b d B (n+1)) :
      (U.card : ℝ≥0∞) * X h ≤ (U.card : ℝ≥0∞)*T h + P h + E h := by
    simpa only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,P,E,zeroWalkEndpointWindow]
      using (Finset.sum_le_sum fun q hq => hpoint h q hq)
  have hcn : (U.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
  have hct : (U.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hcancel : (U.card : ℝ≥0∞)⁻¹ * U.card = 1 := ENNReal.inv_mul_cancel hcn hct
  have hmono : ∀ h, X h ≤ T h + (U.card : ℝ≥0∞)⁻¹ * P h + (U.card : ℝ≥0∞)⁻¹ * E h := by
    intro h
    have hm := mul_le_mul_right (hsum h) (U.card : ℝ≥0∞)⁻¹
    simpa only [mul_add,← mul_assoc,hcancel,one_mul] using hm
  have hmoff : Measurable off :=
    (measurable_of_countable (fun a : Fin (n+1) → Site d => ∑ j, a j)).comp
      (measurable_pi_iff.mpr fun j =>
        (measurable_const.sumElim (by fun_prop : Measurable
          (fun e : ZeroWalkLabelledEdge b d B => e.2.2.2.2))).comp
          ((measurable_pi_apply j).comp (measurable_zeroWalkHistoryRecords L M K slope p rank hr true _)))
  have hmT : Measurable T := measurable_const.ite (hmoff (show MeasurableSet (↑W : Set (Site d)) from W.finite_toSet.measurableSet)) measurable_const
  have hstart := zeroWalkFinitePathLaw_start (B := B) L M K slope p rank hr true hpos (n+1)
  have hmP : Measurable P := (Finset.measurable_sum _ fun q _ => ho q).comp hstart.measurable
  have hmE : Measurable E := (measurable_zeroWalkEndpointWindow U V osc ho).comp
    (hmoff.prodMk (measurable_zeroWalkHistoryView L M K slope p rank hr _))
  calc
    _ ≤ ∫⁻ h, T h + (U.card : ℝ≥0∞)⁻¹ * P h + (U.card : ℝ≥0∞)⁻¹ * E h ∂μ :=
      lintegral_mono hmono
    _ = (∫⁻ h, T h ∂μ) + (U.card : ℝ≥0∞)⁻¹ * (∫⁻ v, ∑ q ∈ U, osc q v ∂τ) +
          (U.card : ℝ≥0∞)⁻¹ * (∫⁻ h, E h ∂μ) := by
      have hmTP : Measurable (fun h => T h + (U.card : ℝ≥0∞)⁻¹ * P h) :=
        hmT.add (measurable_const.mul hmP)
      rw [lintegral_add_left hmTP,lintegral_add_left hmT,
        lintegral_const_mul _ hmP,lintegral_const_mul _ hmE,
        show (∫⁻ h, P h ∂μ) = _ from hstart.lintegral_comp (Finset.measurable_sum _ fun q _ => ho q)]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_right
      (zeroWalkAveragedEndpoint_le L M K slope p rank hr hb hmiss hpos n U V osc ho) _)

end LorentzMirror.Homogenization
