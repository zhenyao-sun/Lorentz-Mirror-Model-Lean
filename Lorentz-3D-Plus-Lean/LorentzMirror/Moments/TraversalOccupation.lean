import LorentzMirror.Moments.CompletedTraversalBudget
import LorentzMirror.Moments.DurationLimit
import LorentzMirror.Moments.Occupation

namespace LorentzMirror.Moments.DirectedNetwork

open scoped Classical BigOperators

noncomputable section

variable {I T E : Type*} [Fintype E] (G : DirectedNetwork I T E)

def arrowReward (a : E → ℝ) (x : Option I) (e : Option E) : ℝ :=
  x.elim 0 fun _ => e.elim 0 a

def continuationCost (a : E → ℝ) (n : ℕ) (x : Option I) : ℝ :=
  ∑ z, ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n x z *
    ChoiceTape.cumulative G.outgoingStep (arrowReward a) n x z n

private theorem cumulative_arrowReward_cemetery (a : E → ℝ) :
    ∀ n (z : ChoiceTape (Option E) n) k,
      ChoiceTape.cumulative G.outgoingStep (arrowReward a) n none z k = 0
  | 0, _, _ => rfl
  | _+1, _, 0 => rfl
  | n+1, z, k+1 => by
    simpa only [ChoiceTape.cumulative, arrowReward, Option.elim_none, outgoingStep,
      Option.bind_none, zero_add] using cumulative_arrowReward_cemetery a n z.2 k

theorem continuationCost_cemetery (a : E → ℝ) (n : ℕ) :
    G.continuationCost a n none = 0 := by
  simp [continuationCost, G.cumulative_arrowReward_cemetery]

def meanArrowCost (a : E → ℝ) (x : I) : ℝ :=
  G.outFlux a x / G.outDegree x

theorem sum_arrowReward (a : E → ℝ) (x : I) :
    (∑ e, G.outgoingChoiceWeight (.some x) e * arrowReward a (.some x) e) =
      G.meanArrowCost a x := by
  rw [Fintype.sum_option]
  have he (e : E) : G.outgoingChoiceWeight (some x) (some e) *
      arrowReward a (some x) (some e) =
      (if G.tail e = .inl x then a e else 0) / G.outDegree x := by
    by_cases h : G.tail e = .inl x <;> simp [outgoingChoiceWeight, arrowReward, h,
      div_eq_mul_inv, mul_comm]
  rw [show G.outgoingChoiceWeight (some x) none = 0 from rfl, zero_mul, zero_add]
  simp_rw [he, ← Finset.sum_div]
  rfl

variable [Fintype I]

theorem continuationCost_succ (hs : G.ReachesSink) (a : E → ℝ) (n : ℕ) (x : I) :
    G.continuationCost a (n+1) (some x) =
      G.meanArrowCost a x + G.walkPayoff (fun z => G.continuationCost a n (.some z)) x := by
  have he (e : Option E) : G.continuationCost a n (G.outgoingStep (some x) e) =
      (G.outgoingStep (some x) e).elim 0 (fun z => G.continuationCost a n (.some z)) := by
    cases h : G.outgoingStep (some x) e <;> simp [G.continuationCost_cemetery]
  unfold continuationCost
  change (∑ z : Option E × ChoiceTape (Option E) n, _ ) = _
  rw [Fintype.sum_prod_type]
  simp only [ChoiceTape.weight, ChoiceTape.cumulative, mul_assoc, ← Finset.mul_sum,
    mul_add, Finset.sum_add_distrib]
  -- Separate the reward on the first arrow from the conditional
  -- continuation. Each conditional continuation tape has mass one.
  have hsum (e : Option E) : (∑ z, ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n
      (G.outgoingStep (some x) e) z) = 1 :=
    ChoiceTape.sum_weight _ _ (G.sum_outgoingChoiceWeight hs) _ _
  simp_rw [← Finset.sum_mul, hsum, one_mul]
  rw [G.sum_arrowReward]
  congr 1
  change (∑ e : Option E, G.outgoingChoiceWeight (some x) e *
    G.continuationCost a n (G.outgoingStep (some x) e)) = _
  simp_rw [he]
  exact G.sum_outgoingStep_payoff x (fun z => G.continuationCost a n (.some z))

theorem continuationCost_monotone (hs : G.ReachesSink) (a : E → ℝ)
    (ha : ∀ e, 0 ≤ a e) (x : I) :
    Monotone (fun n => G.continuationCost a n (some x)) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero =>
    simp only [continuationCost, ChoiceTape.cumulative, mul_zero, Finset.sum_const_zero]
    apply Finset.sum_nonneg
    intro z _
    cases z.1 with
    | none => simp [ChoiceTape.cumulative, arrowReward]
    | some e =>
      exact mul_nonneg (ChoiceTape.weight_nonneg _ _ (G.outgoingChoiceWeight_nonneg hs) _ _ _)
        (by simpa [ChoiceTape.cumulative, arrowReward] using ha e)
  | succ n ih =>
    rw [G.continuationCost_succ hs, G.continuationCost_succ hs]
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro z _
    exact mul_le_mul_of_nonneg_left (ih z) (G.killedTransition_nonneg x z)

/-- The total continuation cost from the summed physical terminal
inflow is bounded by charging each interior outgoing arrow once. -/
theorem sourceInflow_continuationCost_le (hs : G.ReachesSink) (hb : G.Balanced)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) (n : ℕ) :
    (∑ x, G.sourceInflow x * G.continuationCost a n (some x)) ≤
      ∑ x, G.outFlux a x := by
  let C (k : ℕ) (x : I) := G.continuationCost a k (some x)
  have hrow (x : I) : G.outDegree x * G.meanArrowCost a x = G.outFlux a x := by
    unfold meanArrowCost
    field_simp [(G.positive_outDegree hs x).ne']
  have hcol (v : I → ℝ) :
      (∑ x, G.outDegree x * G.walkPayoff v x) =
        ∑ x, (G.outDegree x - G.sourceInflow x) * v x := by
    simp only [walkPayoff, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.sum_mul]
    congr 1
    linarith [G.occupancy_balance hs hb z]
  have hrec :
      (∑ x, G.outDegree x * C (n+1) x) =
        (∑ x, G.outFlux a x) + (∑ x, (G.outDegree x - G.sourceInflow x) * C n x) := by
    simp_rw [C, G.continuationCost_succ hs a n, mul_add, Finset.sum_add_distrib, hrow, hcol]
  have hmono : (∑ x, G.outDegree x * C n x) ≤ ∑ x, G.outDegree x * C (n+1) x :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (G.continuationCost_monotone hs a ha x (Nat.le_succ n)) (G.positive_outDegree hs x).le
  simp only [sub_mul, Finset.sum_sub_distrib] at hrec
  linarith

/-- The actual continuation expectation is charged to the physical
interior arrows, each with weight at most one. -/
theorem sourceTape_continuationCost_le (hs : G.ReachesSink) (hb : G.Balanced)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) (n : ℕ) :
    (∑ p : G.SourceTape n, G.sourceTapeWeight p *
      ChoiceTape.cumulative G.outgoingStep (arrowReward a) n
        (interiorOption (G.head p.1.val)) p.2 n) ≤ ∑ e, a e := by
  rw [Fintype.sum_prod_type]
  change (∑ e : G.sourceArrows,
    G.continuationCost a n (interiorOption (G.head e.val))) ≤ _
  have hc (e : E) : G.continuationCost a n (interiorOption (G.head e)) =
      (interiorOption (G.head e)).elim 0 (fun x => G.continuationCost a n (some x)) := by
    cases h : interiorOption (G.head e) <;> simp [G.continuationCost_cemetery]
  simp_rw [hc]
  have hsources := G.sum_terminal_departures (fun x => G.continuationCost a n (some x))
  rw [Finset.sum_coe_sort G.sourceArrows (fun e =>
    (interiorOption (G.head e)).elim 0 (fun x => G.continuationCost a n (some x))), hsources]
  refine (G.sourceInflow_continuationCost_le hs hb a ha n).trans ?_
  have hflux := G.sum_mul_outFlux (fun _ => 1) a
  simp only [one_mul] at hflux
  rw [hflux]
  apply Finset.sum_le_sum
  intro e _
  cases h : G.tail e <;> simp [zeroExtend, h, ha e]

private theorem cumulative_rpow_increments (a : E → ℝ) (y : I → ℝ)
    (r : ℝ) (hr : r ≠ 0) : ∀ n x (z : ChoiceTape (Option E) n),
    let S := ChoiceTape.cumulative G.outgoingStep (G.outgoingReward a y) n x z
    (∑ j ∈ Finset.range n, |S (j+1) - S j|^r) =
      ChoiceTape.cumulative G.outgoingStep
        (arrowReward (fun e => |G.outgoingCenter a y e|^r)) n x z n
  | 0, _, _ => by simp [ChoiceTape.cumulative]
  | n+1, x, z => by
    dsimp only
    rw [Finset.sum_range_succ']
    simp only [ChoiceTape.cumulative]
    simp only [add_sub_add_left_eq_sub, ChoiceTape.cumulative_zero, add_zero, sub_zero]
    rw [cumulative_rpow_increments a y r hr n (G.outgoingStep x z.1) z.2]
    have hh : |G.outgoingReward a y x z.1|^r =
        arrowReward (fun e => |G.outgoingCenter a y e|^r) x z.1 := by
      cases x <;> cases z.1 <;> simp [arrowReward, outgoingReward, Real.zero_rpow hr]
    simp only [add_zero, sub_zero, hh]
    apply add_comm

/-- The traversal term in Hölder is bounded by the corresponding
physical edge moment without a path-length factor. -/
theorem sourceTape_liveIncrementMoment_le (hs : G.ReachesSink) (hb : G.Balanced)
    (a : E → ℝ) (y : I → ℝ) (r : ℝ) (hr : r ≠ 0) (n : ℕ) :
    (∑ p : G.SourceTape n, G.sourceTapeWeight p *
      ∑ j : Fin (G.sourceContinuationLength p),
        |G.sourceContinuation a y p (j+1) - G.sourceContinuation a y p j|^r) ≤
      ∑ e, |G.outgoingCenter a y e|^r := by
  refine le_trans ?_ (G.sourceTape_continuationCost_le hs hb
    (fun e => |G.outgoingCenter a y e|^r) (fun e => Real.rpow_nonneg (abs_nonneg _) _) n)
  apply Finset.sum_le_sum
  intro p _
  rw [← G.cumulative_rpow_increments a y r hr n _ _]
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ => |G.sourceContinuation a y p (j+1) - G.sourceContinuation a y p j|^r)]
  apply mul_le_mul_of_nonneg_left _ (ChoiceTape.weight_nonneg _ _
    (G.outgoingChoiceWeight_nonneg hs) _ _ _)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (G.outgoingLiveLength_le _ _ _))
    (fun _ _ _ => Real.rpow_nonneg (abs_nonneg _) _)

end
end LorentzMirror.Moments.DirectedNetwork
