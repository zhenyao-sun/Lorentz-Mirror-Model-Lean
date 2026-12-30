import LorentzMirror.Homogenization.ZeroWalkMassTransport

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

abbrev ZeroFluxPortView (b d B : ℕ) := RootedZeroSignedSample b d × WalkCellPort d B

noncomputable def zeroFluxTailTest (L M K slope : ℝ)
    (test : ZeroFluxPortView b d B → ZeroFluxPortView b d B → ℝ≥0∞)
    (z : RootedZeroSignedSample b d) : ℝ≥0∞ :=
  ∑ a : WalkCellPort d B,
    if zeroOutgoing (B := B) L M K slope (walkCellState 0 a) z then
      match observedZeroEndpoint (B := B) L M K slope (walkCellState 0 a) z with
      | some (.inl t) => test (z,a) (shiftZeroObserved (B := B) (walkCellIndex B t.1) z,
          walkStateCellPort B t)
      | _ => 0
    else 0

noncomputable def zeroFluxHeadTest (L M K slope : ℝ)
    (test : ZeroFluxPortView b d B → ZeroFluxPortView b d B → ℝ≥0∞)
    (z : RootedZeroSignedSample b d) : ℝ≥0∞ :=
  ∑ t : WalkCellPort d B,
    if zeroIncoming (B := B) L M K slope (walkCellState 0 t) z then
      match observedZeroEndpoint (B := B) L M K slope (walkCellState 0 t) z with
      | some (.inl a) => test (shiftZeroObserved (B := B) (walkCellIndex B a.1) z,
          walkStateCellPort B a) (z,t)
      | _ => 0
    else 0

/-- Exact mass transport of a measurable nonnegative test of the two
physical port labels and their respective recentered environments.
Both half-ports of a loop remain present. -/
theorem zeroFlux_tail_head_pair (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (test : ZeroFluxPortView b d B → ZeroFluxPortView b d B → ℝ≥0∞)
    (htest : Measurable (Function.uncurry test)) :
    (∫⁻ z, zeroFluxTailTest L M K slope test z ∂zeroObservedLaw b d p rank) =
      ∫⁻ z, zeroFluxHeadTest L M K slope test z ∂zeroObservedLaw b d p rank := by
  let ν := zeroObservedLaw b d p rank
  let sh := shiftZeroObserved (B := B) (b := b) (d := d)
  let F (q r : Site d) (z : RootedZeroSignedSample b d) :=
    ∑ a : WalkCellPort d B, ∑ t : WalkCellPort d B,
      if zeroOrientedJoin (B := B) L M K slope (walkCellState q a) (walkCellState r t) z
      then test (sh q z,a) (sh r z,t) else 0
  have hm q r : Measurable (F q r) := by
    apply Finset.measurable_sum
    intro a _
    apply Finset.measurable_sum
    intro t _
    apply Measurable.ite (measurableSet_zeroOrientedJoin L M K slope _ _) _ measurable_const
    exact htest.comp (((shiftZeroObserved_preserves p q rank hr).measurable.prodMk measurable_const).prodMk
      ((shiftZeroObserved_preserves p r rank hr).measurable.prodMk measurable_const))
  have hcov (q r s : Site d) : ∀ᵐ z ∂ν, F q r (sh s z) = F (s+q) (s+r) z := by
    filter_upwards [ae_zeroOrientedJoin_cellTranslate (B := B) L M K slope p rank hr hb] with z hz
    unfold F
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro t _
    have he := hz s (walkCellState q a) (walkCellState r t)
    rw [walkCellState_shift,walkCellState_shift] at he
    simp only [sh,he,shiftZeroObserved_add]
  have htransport : (∫⁻ z, ∑' r : Site d, F 0 r z ∂ν) =
      ∫⁻ z, ∑' q : Site d, F q 0 z ∂ν := by
    rw [lintegral_tsum (fun r => (hm 0 r).aemeasurable),lintegral_tsum (fun q => (hm q 0).aemeasurable)]
    calc
      _ = ∑' r : Site d, ∫⁻ z, F (-r) 0 z ∂ν := by
        congr 1
        funext r
        rw [← (shiftZeroObserved_preserves (B := B) p (-r) rank hr).lintegral_comp (hm 0 r)]
        apply lintegral_congr_ae
        change ∀ᵐ z ∂ν, F 0 r (sh (-r) z) = F (-r) 0 z
        simpa only [add_zero,neg_add_cancel] using hcov 0 r (-r)
      _ = _ := (Equiv.neg (Site d)).tsum_eq (fun q => ∫⁻ z, F q 0 z ∂ν)
  have hEnd := ae_zeroObservedEnd_reciprocal (B := B) L M K slope rank hr p hb hmiss
  have hRev := ae_zeroOrientedJoin_reverse (B := B) L M K slope p rank hr hb hmiss
  have hOut : ∀ᵐ z ∂ν, (∑' r : Site d, F 0 r z) = zeroFluxTailTest L M K slope test z := by
    filter_upwards [hEnd] with z hEnds
    unfold F zeroFluxTailTest
    simp only [sh,shiftZeroObserved_zero]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : zeroOutgoing (B := B) L M K slope (walkCellState 0 a) z
    · obtain ⟨u,_,he,_,_⟩ := hEnds (walkCellState 0 a) ha.1
      simp only [zeroOrientedJoin,ha,true_and,he,Option.some.injEq,Sum.inl.injEq,ite_true]
      have heq : (fun r : Site d => ∑ t : WalkCellPort d B,
          if u = walkCellState r t then test (z,a) (sh r z,t) else 0) =
          fun r => ∑ t : WalkCellPort d B,
            if walkCellState r t = u then test (z,a) (sh r z,t) else 0 := by
        funext r
        simp only [eq_comm]
      rw [heq,tsum_walkCellState_indicator]
    · simp [zeroOrientedJoin,ha]
  have hIn : ∀ᵐ z ∂ν, (∑' q : Site d, F q 0 z) = zeroFluxHeadTest L M K slope test z := by
    filter_upwards [hEnd,hRev] with z hEnds hR
    unfold F zeroFluxHeadTest
    have hsh0 : sh 0 z = z := shiftZeroObserved_zero z
    simp only [hsh0]
    have hswap (q : Site d) :
        (∑ a : WalkCellPort d B, ∑ t : WalkCellPort d B,
          if zeroOrientedJoin (B := B) L M K slope (walkCellState q a) (walkCellState 0 t) z
          then test (sh q z,a) (z,t) else 0) =
        ∑ t : WalkCellPort d B, ∑ a : WalkCellPort d B,
          if zeroOrientedJoin (B := B) L M K slope (walkCellState q a) (walkCellState 0 t) z
          then test (sh q z,a) (z,t) else 0 := Finset.sum_comm
    simp_rw [hswap]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : zeroIncoming (B := B) L M K slope (walkCellState 0 t) z
    · obtain ⟨u,_,he,_,_⟩ := hEnds (walkCellState 0 t) ht.1
      simp only [hR,ht,true_and,he,Option.some.injEq,Sum.inl.injEq,ite_true]
      have heq : (fun q : Site d => ∑ a : WalkCellPort d B,
          if u = walkCellState q a then test (sh q z,a) (z,t) else 0) =
          fun q => ∑ a : WalkCellPort d B,
            if walkCellState q a = u then test (sh q z,a) (z,t) else 0 := by
        funext q
        simp only [eq_comm]
      rw [heq,tsum_walkCellState_indicator]
    · simp [hR,ht]
  exact (lintegral_congr_ae hOut).symm.trans (htransport.trans (lintegral_congr_ae hIn))


end LorentzMirror.Homogenization
