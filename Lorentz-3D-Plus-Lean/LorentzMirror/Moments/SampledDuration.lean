import LorentzMirror.Moments.WalkMartingale
import LorentzMirror.Moments.ExitWalk

open scoped BigOperators

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

/-- Expected payoff of actual live duration under the finite label law. -/
def sampledDuration (φ : ℕ → ℝ) (n : ℕ) (x : Option I) : ℝ :=
  ∑ z : ChoiceTape (Option E) n,
    ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n x z *
      φ (G.outgoingLiveLength n x z)

theorem sampledDuration_zero (φ : ℕ → ℝ) (x : Option I) :
    G.sampledDuration φ 0 x = φ 0 := by
  change (∑ _ : PUnit, (1 : ℝ) * φ 0) = φ 0
  simp

theorem sampledDuration_cemetery (hs : G.ReachesSink) (φ : ℕ → ℝ) (n : ℕ) :
    G.sampledDuration φ n none = φ 0 := by
  have h : ∀ z : ChoiceTape (Option E) n, G.outgoingLiveLength n none z = 0 := by
    cases n <;> intro z <;> rfl
  simp only [sampledDuration, h, ← Finset.sum_mul,
    ChoiceTape.sum_weight G.outgoingStep G.outgoingChoiceWeight (G.sum_outgoingChoiceWeight hs),
    one_mul]

theorem sampledDuration_succ (φ : ℕ → ℝ) (n : ℕ) (x : I) :
    G.sampledDuration φ (n + 1) (.some x) =
      ∑ c : Option E, G.outgoingChoiceWeight (.some x) c *
        G.sampledDuration (fun k => φ (1 + k)) n (G.outgoingStep (.some x) c) := by
  unfold sampledDuration
  change (∑ z : Option E × ChoiceTape (Option E) n, _) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  simp only [ChoiceTape.weight, outgoingLiveLength, mul_assoc, Finset.mul_sum]

theorem sampledDuration_add (φ ψ : ℕ → ℝ) (n : ℕ) (x : Option I) :
    G.sampledDuration (fun k => φ k + ψ k) n x =
      G.sampledDuration φ n x + G.sampledDuration ψ n x := by
  simp only [sampledDuration, mul_add, Finset.sum_add_distrib]

theorem sampledDuration_smul (c : ℝ) (φ : ℕ → ℝ) (n : ℕ) (x : Option I) :
    G.sampledDuration (fun k => c * φ k) n x = c * G.sampledDuration φ n x := by
  simp only [sampledDuration, Finset.mul_sum, mul_left_comm]

theorem sampledDuration_const (hs : G.ReachesSink) (c : ℝ) (n : ℕ) (x : Option I) :
    G.sampledDuration (fun _ => c) n x = c := by
  simp only [sampledDuration, ← Finset.sum_mul,
    ChoiceTape.sum_weight G.outgoingStep G.outgoingChoiceWeight (G.sum_outgoingChoiceWeight hs),
    one_mul]

theorem sum_outgoingStep_payoff (x : I) (u : I → ℝ) :
    (∑ c : Option E, G.outgoingChoiceWeight (.some x) c *
      (G.outgoingStep (.some x) c).elim 0 u) = G.walkPayoff u x := by
  classical
  rw [← Fintype.sum_fiberwise (G.outgoingStep (.some x)), Fintype.sum_option]
  simp only [show ∀ c : {c : Option E // G.outgoingStep (some x) c = none},
      G.outgoingChoiceWeight (some x) c.val * (G.outgoingStep (some x) c.val).elim 0 u = 0 by
        intro c; rw [c.property]; simp,
    Finset.sum_const_zero, zero_add, walkPayoff]
  apply Finset.sum_congr rfl
  intro z _
  have h (c : {c : Option E // G.outgoingStep (some x) c = some z}) :
      G.outgoingChoiceWeight (some x) c.val * (G.outgoingStep (some x) c.val).elim 0 u =
        G.outgoingChoiceWeight (some x) c.val * u z := by rw [c.property]; rfl
  simp_rw [h, ← Finset.sum_mul]
  rw [← G.outgoingChoice_killedTransition]
  have he := (Finset.univ.filter (fun c : Option E => G.outgoingStep (some x) c = some z)).sum_subtype
    (p := fun c : Option E => G.outgoingStep (some x) c = some z) (F := inferInstance)
    (fun c => by simp) (G.outgoingChoiceWeight (some x))
  rw [← he, Finset.sum_filter]

/-- The first duration moment of the actual finite tape, with zero mass at
the cemetery, obeys the first killed-walk recurrence. -/
theorem sampledDuration_one_succ (hs : G.ReachesSink) (n : ℕ) (x : I) :
    G.sampledDuration (fun k => (k : ℝ)) (n + 1) (.some x) =
      1 + G.walkPayoff (fun y => G.sampledDuration (fun k => (k : ℝ)) n (.some y)) x := by
  rw [G.sampledDuration_succ]
  simp_rw [Nat.cast_add, Nat.cast_one, G.sampledDuration_add, G.sampledDuration_const hs,
    mul_add, Finset.sum_add_distrib, mul_one, G.sum_outgoingChoiceWeight hs]
  congr 1
  rw [← G.sum_outgoingStep_payoff]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases G.outgoingStep (.some x) c <;> simp [G.sampledDuration_cemetery hs]

/-- The second duration moment of the actual finite tape obeys the
quadratic killed-walk recurrence. -/
theorem sampledDuration_two_succ (hs : G.ReachesSink) (n : ℕ) (x : I) :
    G.sampledDuration (fun k => (k : ℝ) ^ 2) (n + 1) (.some x) =
      1 + 2 * G.walkPayoff (fun y => G.sampledDuration (fun k => (k : ℝ)) n (.some y)) x +
        G.walkPayoff (fun y => G.sampledDuration (fun k => (k : ℝ) ^ 2) n (.some y)) x := by
  rw [G.sampledDuration_succ]
  have hsq : (fun k : ℕ => ((1 + k : ℕ) : ℝ) ^ 2) =
      fun k : ℕ => 1 + 2 * (k : ℝ) + (k : ℝ) ^ 2 := by funext k; push_cast; ring
  simp_rw [hsq, G.sampledDuration_add, G.sampledDuration_smul, G.sampledDuration_const hs,
    mul_add, Finset.sum_add_distrib, mul_one, G.sum_outgoingChoiceWeight hs]
  have hs' (φ : ℕ → ℝ) (hz : φ 0 = 0) :
      (∑ c : Option E, G.outgoingChoiceWeight (.some x) c *
        G.sampledDuration φ n (G.outgoingStep (.some x) c)) =
        G.walkPayoff (fun y => G.sampledDuration φ n (.some y)) x := by
    rw [← G.sum_outgoingStep_payoff]
    refine Finset.sum_congr rfl fun c _ => ?_
    cases G.outgoingStep (.some x) c <;> simp [G.sampledDuration_cemetery hs, hz]
  simp_rw [mul_left_comm _ (2 : ℝ), ← Finset.mul_sum]
  rw [hs' _ (by norm_num), hs' _ (by norm_num)]

end

end LorentzMirror.Moments.DirectedNetwork
