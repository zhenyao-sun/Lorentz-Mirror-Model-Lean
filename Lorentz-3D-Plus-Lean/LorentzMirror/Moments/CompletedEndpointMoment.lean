import LorentzMirror.Moments.CompletedReversal

namespace LorentzMirror.Moments.DirectedNetwork

open scoped Classical BigOperators

noncomputable section
variable {I T E : Type*} [Fintype E] (G : DirectedNetwork I T E)

def completedEndpointPower (r : ℝ) (coord : I ⊕ T → ℝ) {n : ℕ} (p : G.SourceTape n) : ℝ :=
  (G.sourceCompletedTrace p).elim 0 fun tr => |coord (.inr tr.1) - coord (G.tail p.1.val)|^r

def completedCenteredPower (r : ℝ) (a : E → ℝ) (y : I → ℝ) {n : ℕ} (p : G.SourceTape n) : ℝ :=
  (G.sourceCompletedTrace p).elim 0 fun tr => |(tr.2.map (G.outgoingCenter a y)).sum|^r

private theorem abs_half_sum_rpow_le (r a b : ℝ) (hr : 1 ≤ r) :
    |(a + b)/2|^r ≤ (|a|^r + |b|^r)/2 := by
  let f (i : Bool) := if i then |a| else |b|
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ (f := f) hr
    (fun i _ => by cases i <;> simp [f])
  have h' : (|a|+|b|)^r ≤ (2 : ℝ)^(r-1) * (|a|^r+|b|^r) := by
    simpa [f, Fintype.sum_bool, add_comm] using h
  have hr₀ : 0 ≤ r := by linarith
  have hpow : (2 : ℝ)^(r-1) / (2 : ℝ)^r = 1/2 := by
    rw [← Real.rpow_sub (by norm_num)]
    norm_num
  rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ)), Real.div_rpow (abs_nonneg _) (by norm_num)]
  refine (div_le_div_of_nonneg_right ((Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hr₀).trans h')
    (Real.rpow_nonneg (by norm_num) _)).trans_eq ?_
  rw [mul_div_right_comm, hpow]
  ring

/-- Along the actual completed tapes, the terminal displacement
cost is bounded by the two opposite martingale powers. Reversal
identifies completed backward tapes with the original weights. -/
theorem completedEndpointMoment_le_centered [Fintype I] (hb : G.Balanced)
    (coord : I ⊕ T → ℝ) (y : I → ℝ) (hy : G.grounded y = G.incidence (G.gradient coord))
    (r : ℝ) (hr : 1 ≤ r) (n : ℕ) :
    (∑ p : G.CompleteSourceTape n, G.sourceTapeWeight p.val *
        G.completedEndpointPower r coord p.val) ≤
      ((∑ p : G.CompleteSourceTape n, G.sourceTapeWeight p.val *
          G.completedCenteredPower r (G.gradient coord) y p.val) +
       (∑ q : G.reverseNetwork.CompleteSourceTape n, G.reverseNetwork.sourceTapeWeight q.val *
          G.reverseNetwork.completedCenteredPower r (G.gradient coord) y q.val)) / 2 := by
  obtain ⟨flip,hweight,htrace⟩ := G.completeSourceTape_reverse_equiv hb n
  have hbkw :
      (∑ p : G.CompleteSourceTape n, G.sourceTapeWeight p.val *
          G.reverseNetwork.completedCenteredPower r (G.gradient coord) y (flip p).val) =
      ∑ q : G.reverseNetwork.CompleteSourceTape n, G.reverseNetwork.sourceTapeWeight q.val *
          G.reverseNetwork.completedCenteredPower r (G.gradient coord) y q.val := by
    apply Finset.sum_equiv flip (by simp)
    intro p _
    rw [hweight]
  rw [← hbkw, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro p _
  obtain ⟨t,es,ht⟩ := p.property.2
  obtain ⟨s,hs,hsink⟩ := htrace p t es ht
  obtain ⟨tr,htrt,htres,htrs,_,_⟩ := G.sourceCompletedTrace_exact p.val p.property.1 t es ht
  have hst : s = tr.source := Sum.inr.inj (hs.symm.trans htrs)
  have hThrough : G.Through (.inr s) (.inr t) es := by
    simpa only [hst, htrt, htres] using tr.through
  have hsum := G.sum_centered_terminal hb (G.gradient coord) y hy hThrough
  rw [G.gradient_telescope hThrough] at hsum
  simp only [completedEndpointPower, completedCenteredPower, ht, hs, hsink, Option.elim_some,
    List.map_reverse,List.sum_reverse, G.reverseNetwork_outgoingCenter]
  rw [← mul_add, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ p.property.1.le
  rw [show coord (.inr t) - coord (.inr s) =
    ((es.map (G.outgoingCenter (G.gradient coord) y)).sum +
      (es.map (G.incomingCenter (G.gradient coord) y)).sum) / 2 by linarith]
  exact abs_half_sum_rpow_le r _ _ hr

/-- A completed forward martingale sum consists of its forced source
term and the original finite martingale tape. Direct terminal paths
have a zero continuation. -/
theorem completedCenteredPower_first_arrow {n : ℕ} (p : G.CompleteSourceTape n)
    (r : ℝ) (a : E → ℝ) (y : I → ℝ) :
    G.completedCenteredPower r a y p.val =
      |G.outgoingCenter a y p.val.1.val +
        ChoiceTape.cumulative G.outgoingStep (G.outgoingReward a y) n
          (interiorOption (G.head p.val.1.val)) p.val.2 n|^r := by
  obtain ⟨t,es,ht⟩ := p.property.2
  cases he : G.head p.val.1.val with
  | inr last =>
    have hh : some (last,[p.val.1.val]) = some (t,es) := by
      simpa [sourceCompletedTrace,he] using ht
    have hes : [p.val.1.val] = es := congrArg Prod.snd (Option.some.inj hh)
    subst es
    simp [completedCenteredPower,ht,he,interiorOption,G.outgoing_cumulative_cemetery]
  | inl x =>
    cases hrec : G.completedTrace n p.val.2 with
    | none => simp [sourceCompletedTrace,he,hrec] at ht
    | some result =>
      obtain ⟨last,fs⟩ := result
      have hh : some (last,p.val.1.val::fs) = some (t,es) := by simpa [sourceCompletedTrace,he,hrec] using ht
      have hes : p.val.1.val :: fs = es := congrArg Prod.snd (Option.some.inj hh)
      subst es
      have hw : 0 < ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some x) p.val.2 := by
        simpa [sourceTapeWeight,he,interiorOption] using p.property.1
      have h := G.completedTrace_cumulative a y n p.val.2 x last fs hw hrec
      simp [completedCenteredPower,ht,he,interiorOption,h]

/-- The completed martingale cost is bounded by the first-arrow cost and
the finite continuation over all tapes, with the same source weights. -/
theorem completedCenteredPower_sum_le (hs : G.ReachesSink) (a : E → ℝ) (y : I → ℝ)
    (r : ℝ) (hr : 1 ≤ r) (n : ℕ) :
    let S (p : G.SourceTape n) := ChoiceTape.cumulative G.outgoingStep (G.outgoingReward a y) n
      (interiorOption (G.head p.1.val)) p.2 n
    (∑ p : G.CompleteSourceTape n, G.sourceTapeWeight p.val * G.completedCenteredPower r a y p.val) ≤
      (2 : ℝ)^(r-1) * ((∑ e : G.sourceArrows, |G.outgoingCenter a y e.val|^r) +
        ∑ p : G.SourceTape n, G.sourceTapeWeight p * |S p|^r) := by
  intro S
  let f (p : G.SourceTape n) :=
    G.sourceTapeWeight p * (|G.outgoingCenter a y p.1.val|^r + |S p|^r)
  have hf (p : G.SourceTape n) : 0 ≤ f p := mul_nonneg
    (ChoiceTape.weight_nonneg G.outgoingStep G.outgoingChoiceWeight
      (G.outgoingChoiceWeight_nonneg hs) n _ _)
    (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
  have hp (a b : ℝ) : |a+b|^r ≤ (2 : ℝ)^(r-1) * (|a|^r + |b|^r) := by
    have hh := abs_half_sum_rpow_le r a b hr
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.div_rpow (abs_nonneg _) (by norm_num)] at hh
    have hz : 0 < (2 : ℝ)^r := Real.rpow_pos_of_pos (by norm_num) _
    have hratio : (2 : ℝ)^(r-1) = 2^r / 2 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    rw [hratio]
    apply (div_le_iff₀ hz).mp at hh
    nlinarith
  calc
    _ ≤ (2 : ℝ)^(r-1) * ∑ p : G.CompleteSourceTape n, f p.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      rw [G.completedCenteredPower_first_arrow]
      dsimp [f, S]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hp _ _) p.property.1.le
    _ ≤ (2 : ℝ)^(r-1) * ∑ p : G.SourceTape n, f p := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      let filter := Finset.univ.filter fun p : G.SourceTape n =>
        0 < G.sourceTapeWeight p ∧ ∃ t es, G.sourceCompletedTrace p = some (t,es)
      have hfilter := filter.sum_subtype
        (p := fun p : G.SourceTape n =>
          0 < G.sourceTapeWeight p ∧ ∃ t es, G.sourceCompletedTrace p = some (t,es))
        (F := inferInstance) (fun p => by simp [filter]) f
      rw [← hfilter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => hf p)
    _ = _ := by
      congr 1
      dsimp [f]
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro e _
      change (∑ z, G.sourceTapeWeight (e,z) * |G.outgoingCenter a y e.val|^r) = _
      rw [← Finset.sum_mul]
      change (∑ z, ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n
        (interiorOption (G.head e.val)) z) * _ = _
      rw [ChoiceTape.sum_weight _ _ (G.sum_outgoingChoiceWeight hs), one_mul]

end
end LorentzMirror.Moments.DirectedNetwork
