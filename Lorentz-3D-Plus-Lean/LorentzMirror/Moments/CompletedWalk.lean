import LorentzMirror.Moments.WalkMartingale
import LorentzMirror.Moments.ExitWalk

open Filter
open scoped BigOperators Topology

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

/-- Read the terminal and the labelled prefix ending there. If no terminal
has been reached within the sampled time horizon, there is no payoff. -/
def completedTrace (G : DirectedNetwork I T E) : (n : ℕ) → ChoiceTape (Option E) n → Option (T × List E)
  | 0, _ => none
  | n + 1, z =>
    match z.1 with
    | none => none
    | some e =>
      match G.head e with
      | .inr t => some (t, [e])
      | .inl _ => (completedTrace G n z.2).map fun (t, es) => (t, e :: es)

/-- Positive-mass completed tapes use precisely the adjacent labels of the
terminal trace, including the final jump into the absorbing terminal. -/
theorem completedTrace_through :
    ∀ n (z : ChoiceTape (Option E) n) (x : I) (t : T) (es : List E),
      0 < ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some x) z →
      G.completedTrace n z = some (t, es) → G.Through (.inl x) (.inr t) es := by
  classical
  intro n
  induction n with
  | zero => simp [completedTrace]
  | succ n ih =>
    intro z x t es hw hz
    obtain ⟨c, z⟩ := z
    cases c with
    | none => simp [completedTrace] at hz
    | some e =>
      have ht : G.tail e = .inl x := by
        by_contra h
        simp [ChoiceTape.weight, outgoingChoiceWeight, h] at hw
      cases hh : G.head e with
      | inr s =>
        have he : some (s, [e]) = some (t, es) := by
          simpa [completedTrace, hh] using hz
        injection he with he
        cases he
        exact Through.one e (.inl x) (.inr t) ht hh
      | inl y =>
        have hrec : 0 < ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some y) z := by
          have hw' : 0 < (G.outDegree x)⁻¹ *
              ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some y) z := by
            simpa [ChoiceTape.weight, outgoingChoiceWeight, ht, outgoingStep, hh, interiorOption] using hw
          exact (pos_of_mul_pos_right hw' (inv_nonneg.mpr (by
            unfold outDegree outFlux
            exact Finset.sum_nonneg fun _ _ => by split <;> norm_num)))
        cases he : G.completedTrace n z with
        | none => simp [completedTrace, hh, he] at hz
        | some result =>
          obtain ⟨s, fs⟩ := result
          have he' : some (s, e :: fs) = some (t, es) := by
            simpa [completedTrace, hh, he] using hz
          injection he' with hpair
          cases hpair
          exact Through.cons e fs (.inl x) (.inr t) y ht hh (ih z y t fs hrec he)

/-- No reward is added after absorption, and the reward before absorption
is the sum on the actual recorded labels. -/
theorem completedTrace_cumulative (a : E → ℝ) (y : I → ℝ) :
    ∀ n (z : ChoiceTape (Option E) n) (x : I) (t : T) (es : List E),
      0 < ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some x) z →
      G.completedTrace n z = some (t, es) →
      ChoiceTape.cumulative G.outgoingStep (G.outgoingReward a y) n (.some x) z n =
        (es.map (G.outgoingCenter a y)).sum := by
  classical
  intro n
  induction n with
  | zero => simp [completedTrace]
  | succ n ih =>
    intro z x t es hw hz
    obtain ⟨c, z⟩ := z
    cases c with
    | none => simp [completedTrace] at hz
    | some e =>
      have ht : G.tail e = .inl x := by
        by_contra h
        simp [ChoiceTape.weight, outgoingChoiceWeight, h] at hw
      cases hh : G.head e with
      | inr s =>
        have he : some (s, [e]) = some (t, es) := by
          simpa [completedTrace, hh] using hz
        injection he with he
        cases he
        simp only [ChoiceTape.cumulative, outgoingReward, outgoingStep, Option.bind_some,
          hh, interiorOption, Sum.elim_inr, Option.elim_some, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil]
        rw [G.outgoing_cumulative_cemetery]
      | inl z₀ =>
        have hrec : 0 < ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some z₀) z := by
          have hw' : 0 < (G.outDegree x)⁻¹ *
              ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some z₀) z := by
            simpa [ChoiceTape.weight, outgoingChoiceWeight, ht, outgoingStep, hh, interiorOption] using hw
          exact pos_of_mul_pos_right hw' (inv_nonneg.mpr (by
            unfold outDegree outFlux
            exact Finset.sum_nonneg fun _ _ => by split <;> norm_num))
        cases he : G.completedTrace n z with
        | none => simp [completedTrace, hh, he] at hz
        | some result =>
          obtain ⟨s, fs⟩ := result
          have he' : some (s, e :: fs) = some (t, es) := by
            simpa [completedTrace, hh, he] using hz
          injection he' with hpair
          cases hpair
          simp only [ChoiceTape.cumulative, outgoingReward, outgoingStep, Option.bind_some,
            hh, interiorOption, Sum.elim_inl, Option.elim_some, List.map_cons, List.sum_cons]
          rw [ih z z₀ t fs hrec he]

/-- Expectations of terminal payoffs on the actual sampled labels coincide
with the killed-walk recursion used by the Green function. -/
theorem completedTrace_expectation (hs : G.ReachesSink) (g : T → ℝ) :
    ∀ n (x : I),
      (∑ z : ChoiceTape (Option E) n,
        ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some x) z *
        (G.completedTrace n z).elim 0 (fun r => g r.1)) = G.exitPrefix g n x := by
  classical
  intro n
  induction n with
  | zero =>
    intro x
    change (∑ _ : PUnit, (1 : ℝ) * 0) = 0
    simp
  | succ n ih =>
    intro x
    change (∑ z : Option E × ChoiceTape (Option E) n, _) = _
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    have hn : (∑ z : ChoiceTape (Option E) n,
      ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight (n + 1) (some x) (none, z) *
        (G.completedTrace (n + 1) (none, z)).elim 0 (fun r => g r.1)) = 0 := by
      simp [ChoiceTape.weight, outgoingChoiceWeight]
    rw [hn, zero_add]
    unfold exitPrefix outAverage outFlux
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    by_cases ht : G.tail e = .inl x
    · cases hh : G.head e with
      | inr s =>
        simp only [ChoiceTape.weight, outgoingChoiceWeight, ht, ite_true, outgoingStep, hh,
          interiorOption, Option.bind_some, completedTrace, Option.elim_some, potential]
        simp_rw [mul_right_comm, ← Finset.mul_sum, ChoiceTape.sum_weight G.outgoingStep
          G.outgoingChoiceWeight (G.sum_outgoingChoiceWeight hs), mul_one]
        ring
      | inl y =>
        simp only [ChoiceTape.weight, outgoingChoiceWeight, ht, ite_true, outgoingStep, hh,
          interiorOption, Option.bind_some, completedTrace, potential]
        have he (z : ChoiceTape (Option E) n) :
            ((G.completedTrace n z).map (fun (t, es) => (t, e :: es))).elim 0 (fun r => g r.1) =
              (G.completedTrace n z).elim 0 (fun r => g r.1) := by
          cases G.completedTrace n z <;> rfl
        simp only [he, Sum.elim_inl, mul_assoc, ← Finset.mul_sum]
        rw [ih]
        ring
    · simp [ChoiceTape.weight, outgoingChoiceWeight, ht]

/-- Under ground reachability and balance, the mass of completed labelled
walks tends to one. This identifies the absorption theorem with the same
finite tape law used by the martingale moment bounds. -/
theorem completedTrace_mass_tendsto_one [Fintype I]
    (hg : G.ReachesGround) (hb : G.Balanced) (x : I) :
    Tendsto (fun n => ∑ z : ChoiceTape (Option E) n,
        ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some x) z *
        (G.completedTrace n z).elim 0 (fun _ => 1)) atTop (𝓝 1) := by
  simpa only [G.completedTrace_expectation (G.reachesSink_of_balanced hb hg) (fun _ => 1)] using
    G.exitPrefix_one_tendsto_one hg hb x

end

end LorentzMirror.Moments.DirectedNetwork
