import LorentzMirror.Moments.Occupation
import LorentzMirror.Moments.DualEnergy

open scoped BigOperators

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

/-- The killed transition applied to an interior payoff. -/
def walkPayoff (u : I → ℝ) (x : I) : ℝ := ∑ y, G.killedTransition x y * u y

theorem walkPayoff_eq_outAverage (x : I) (u : I → ℝ) :
    G.walkPayoff u x = G.outAverage (zeroExtend u) x := by
  classical
  unfold walkPayoff killedTransition outAverage
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  unfold outFlux
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : G.tail e = .inl x
  · simp only [ht, ite_true]
    cases G.head e <;> simp [ite_mul]
  · simp [ht]

theorem dirichlet_eq_outDegree_mul_deficit (hs : G.ReachesSink) (u : I → ℝ) (x : I) :
    G.dirichlet u x = G.outDegree x * (u x - G.walkPayoff u x) := by
  rw [G.walkPayoff_eq_outAverage, G.dirichlet_eq_degree_sub, outAverage]
  field_simp [(G.positive_outDegree hs x).ne']

theorem sum_sourceInflow_mul (hs : G.ReachesSink) (hb : G.Balanced) (u : I → ℝ) :
    (∑ y, G.sourceInflow y * u y) = ∑ x, G.outDegree x * (u x - G.walkPayoff u x) := by
  have h (y : I) : G.sourceInflow y =
      G.outDegree y - ∑ x, G.outDegree x * G.killedTransition x y := by
    linarith [G.occupancy_balance hs hb y]
  simp only [h, sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.sum_mul, walkPayoff, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _

/-- The first two duration equations for the killed walk give the exact
summed-source duration formulas. `sourceCount` counts the forced first
arrow at each source, including direct source-to-sink routes. -/
theorem duration_moment_identities (hs : G.ReachesSink) (hb : G.Balanced)
    (sourceCount : ℝ) (D S : I → ℝ)
    (hD : ∀ x, D x - G.walkPayoff D x = 1)
    (hS : ∀ x, S x - G.walkPayoff S x = 1 + 2 * G.walkPayoff D x) :
    sourceCount + (∑ y, G.sourceInflow y * D y) = sourceCount + (∑ x, G.outDegree x) ∧
    sourceCount + 2 * (∑ y, G.sourceInflow y * D y) + (∑ y, G.sourceInflow y * S y) =
      sourceCount + (∑ x, G.outDegree x) + 2 * ∑ x, G.outDegree x * D x := by
  have hd : (∑ y, G.sourceInflow y * D y) = ∑ x, G.outDegree x := by
    rw [G.sum_sourceInflow_mul hs hb]
    simp [hD]
  refine ⟨by rw [hd], ?_⟩
  have hw (x : I) : G.walkPayoff D x = D x - 1 := by linarith [hD x]
  rw [hd, G.sum_sourceInflow_mul hs hb]
  simp only [hS, hw, mul_add, Finset.sum_add_distrib, mul_one]
  have he : (∑ x, G.outDegree x * (2 * (D x - 1))) =
      2 * (∑ x, G.outDegree x * D x) - 2 * (∑ x, G.outDegree x) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [he]
  ring

end
end LorentzMirror.Moments.DirectedNetwork
