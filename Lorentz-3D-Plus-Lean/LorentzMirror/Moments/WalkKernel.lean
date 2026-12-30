import LorentzMirror.Moments.DirichletBoundary

open scoped BigOperators

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

/-- Interior transition probability of the uniform outgoing-arrow walk.
Terminals are killed in this kernel. -/
def killedTransition (x y : I) : ℝ := by
  classical
  exact G.outFlux (fun e => if G.head e = .inl y then 1 else 0) x / G.outDegree x

/-- Arrival mass at an interior vertex from terminal departures. This is
the summed source measure before any interior steps. -/
def sourceInflow (y : I) : ℝ :=
  G.inFlux (fun e => match G.tail e with | .inl _ => 0 | .inr _ => 1) y

omit [Fintype I] in
theorem killedTransition_nonneg (x y : I) : 0 ≤ G.killedTransition x y := by
  classical
  apply div_nonneg
  · unfold outFlux
    refine Finset.sum_nonneg fun e _ => ?_
    by_cases h₁ : G.tail e = .inl x <;>
      by_cases h₂ : G.head e = .inl y <;> simp [h₁, h₂]
  · unfold outDegree outFlux
    exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

/-- Degree-weighted incoming balance of the killed walk. Direct
source-to-sink edges do not enter this interior recursion. -/
theorem occupancy_balance (hs : G.ReachesSink) (hb : G.Balanced) (y : I) :
    G.sourceInflow y + ∑ x, G.outDegree x * G.killedTransition x y = G.outDegree y := by
  classical
  let a : E → ℝ := fun e => if G.head e = .inl y then 1 else 0
  have hsum : (∑ x, G.outDegree x * G.killedTransition x y) = ∑ e, zeroExtend (fun _ => 1) (G.tail e) * a e := by
    calc
      _ = ∑ x, (1 : ℝ) * G.outFlux a x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        change G.outDegree x * (G.outFlux a x / G.outDegree x) = 1 * _
        field_simp [(G.positive_outDegree hs x).ne']
      _ = _ := G.sum_mul_outFlux _ a
  rw [hsum, hb y, sourceInflow, inDegree]
  unfold inFlux
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold a
  by_cases h : G.head e = .inl y
  · cases ht : G.tail e <;> simp [ht, h]
  · simp [h]

omit [Fintype I] in
/-- Outgoing walk flow of a payoff at an interior head. When the current
mass is the degree vector, aggregate traversals have weight one per
interior-departing arrow. -/
theorem degree_mul_outMean (hs : G.ReachesSink) (a : E → ℝ) (x : I) :
    G.outDegree x * G.outMean a x = G.outFlux a x := by
  unfold outMean
  field_simp [(G.positive_outDegree hs x).ne']

end
end LorentzMirror.Moments.DirectedNetwork
