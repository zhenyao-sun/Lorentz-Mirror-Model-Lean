import LorentzMirror.Moments.CompletedEndpointMoment
import LorentzMirror.Moments.ExitGreen

namespace LorentzMirror.Moments.DirectedNetwork

open Filter
open scoped Classical BigOperators Topology

noncomputable section

variable {I T E : Type*} [Fintype E] (G : DirectedNetwork I T E)

/-- Evaluating a terminal payoff on a capped source tape is the exit
prefix started at the head of its forced arrow. A direct terminal arrow
pays immediately. -/
theorem sourceCompletedTrace_expectation (hs : G.ReachesSink) (g : T → ℝ)
    (n : ℕ) (e : G.sourceArrows) :
    (∑ z : ChoiceTape (Option E) n, G.sourceTapeWeight (e,z) *
      (G.sourceCompletedTrace (e,z)).elim 0 (fun result => g result.1)) =
      (G.head e.val).elim (G.exitPrefix g n) g := by
  cases h : G.head e.val with
  | inr t =>
    simp only [sourceCompletedTrace, sourceTapeWeight, Prod.fst, Prod.snd, h,
      interiorOption, Sum.elim_inr, Option.elim_some]
    rw [← Finset.sum_mul, ChoiceTape.sum_weight _ _ (G.sum_outgoingChoiceWeight hs), one_mul]
  | inl x =>
    have hz (z : ChoiceTape (Option E) n) :
        (G.sourceCompletedTrace (e,z)).elim 0 (fun result => g result.1) =
          (G.completedTrace n z).elim 0 (fun result => g result.1) := by
      cases hc : G.completedTrace n z <;> simp [sourceCompletedTrace, h, hc]
    simpa only [hz, sourceTapeWeight, Prod.fst, Prod.snd, h, interiorOption, Sum.elim_inl] using
      G.completedTrace_expectation hs g n x

/-- The completed-tape endpoint bound controls the exact finite
exit-prefix payoff, including the terminal-to-terminal terms. -/
theorem completedEndpointPower_sum_eq_exitPrefix (hs : G.ReachesSink)
    (coord : I ⊕ T → ℝ) (r : ℝ) (n : ℕ) :
    let g (e : E) (t : T) := |coord (.inr t) - coord (G.tail e)|^r
    (∑ p : G.CompleteSourceTape n, G.sourceTapeWeight p.val *
      G.completedEndpointPower r coord p.val) =
      ∑ e : G.sourceArrows, (G.head e.val).elim (G.exitPrefix (g e.val) n) (g e.val) := by
  intro g
  let f (p : G.SourceTape n) := G.sourceTapeWeight p * G.completedEndpointPower r coord p
  let filter := Finset.univ.filter fun p : G.SourceTape n =>
    0 < G.sourceTapeWeight p ∧ ∃ t es, G.sourceCompletedTrace p = some (t,es)
  have hfilter := filter.sum_subtype
    (p := fun p : G.SourceTape n =>
      0 < G.sourceTapeWeight p ∧ ∃ t es, G.sourceCompletedTrace p = some (t,es))
    (F := inferInstance) (fun p => by simp [filter]) f
  change (∑ p : G.CompleteSourceTape n, f p.val) = _
  rw [← hfilter, Finset.sum_subset (Finset.filter_subset _ _) (fun p _ hp => ?_)]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro e _
    exact G.sourceCompletedTrace_expectation hs (g e.val) n e
  · have hh : ¬ (0 < G.sourceTapeWeight p ∧ ∃ t es, G.sourceCompletedTrace p = some (t,es)) := by
      simpa [filter] using hp
    by_cases hw : 0 < G.sourceTapeWeight p
    · cases ht : G.sourceCompletedTrace p with
      | none => simp [f, completedEndpointPower, ht]
      | some result => exact (hh ⟨hw, result.1, result.2, by simpa using ht⟩).elim
    · have he : G.sourceTapeWeight p = 0 := le_antisymm (le_of_not_gt hw)
        (ChoiceTape.weight_nonneg _ _ (G.outgoingChoiceWeight_nonneg hs) n _ _)
      simp [f, he]

/-- Passage from finite tape caps to the full terminal payoff is
ordinary convergence of a finite sum of exit probabilities. -/
theorem completedEndpointPower_tendsto [Fintype T] (hs : G.ReachesSink)
    (coord : I ⊕ T → ℝ) (r : ℝ) (exit : I → T → ℝ)
    (he : ∀ x t, Tendsto (fun n => G.exitPrefix (sinkPayoff t) n x) atTop (𝓝 (exit x t))) :
    Tendsto (fun n => ∑ p : G.CompleteSourceTape n, G.sourceTapeWeight p.val *
      G.completedEndpointPower r coord p.val) atTop
      (𝓝 (∑ e : G.sourceArrows, (G.head e.val).elim
        (fun x => ∑ t, |coord (.inr t) - coord (G.tail e.val)|^r * exit x t)
        (fun t => |coord (.inr t) - coord (G.tail e.val)|^r))) := by
  simp_rw [G.completedEndpointPower_sum_eq_exitPrefix hs]
  apply tendsto_finsetSum
  intro e _
  cases h : G.head e.val with
  | inr t => simpa only [h, Sum.elim_inr] using tendsto_const_nhds
  | inl x =>
    simp only [h, Sum.elim_inl]
    have hp := tendsto_finsetSum Finset.univ (fun t (_ : t ∈ Finset.univ) =>
      (he x t).const_mul (|coord (.inr t) - coord (G.tail e.val)|^r))
    convert hp using 1
    funext n
    let g (t : T) := |coord (.inr t) - coord (G.tail e.val)|^r
    change G.exitPrefix g n x = _
    rw [← G.completedTrace_expectation hs g]
    simp_rw [← G.completedTrace_expectation hs (sinkPayoff _), Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    cases htrace : G.completedTrace n z with
    | none => simp
    | some result =>
      rcases result with ⟨t, es⟩
      simp [sinkPayoff, g, apply_ite, Finset.sum_ite_eq', mul_comm]

end
end LorentzMirror.Moments.DirectedNetwork
