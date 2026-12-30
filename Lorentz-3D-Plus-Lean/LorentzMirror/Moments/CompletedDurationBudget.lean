import LorentzMirror.Moments.CompletedTraversalBudget
import LorentzMirror.Moments.DurationLimit

open Filter
open scoped BigOperators Topology Classical

namespace LorentzMirror.Moments

open DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

/-- The continuation length has no forced first step, so its capped
second moment is bounded by the full stopped source duration. -/
theorem DirectedNetwork.sourceContinuationLength_sq_le_limit
    (hs : G.ReachesSink) {B : ℝ}
    (hB : Tendsto (G.sourceDuration (fun k => (k : ℝ)^2)) atTop (𝓝 B)) (n : ℕ) :
    (∑ p : G.SourceTape n, G.sourceTapeWeight p * (G.sourceContinuationLength p : ℝ)^2) ≤ B := by
  have hmono := G.sourceDuration_monotone hs (fun k => (k : ℝ)^2) (fun a b h =>
    pow_le_pow_left₀ (Nat.cast_nonneg a) (Nat.cast_le.mpr h) 2)
  have hlim : G.sourceDuration (fun k => (k : ℝ)^2) n ≤ B :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hB ((eventually_ge_atTop n).mono (fun _ hk => hmono hk))
  refine le_trans ?_ hlim
  rw [Fintype.sum_prod_type]
  unfold sourceDuration
  rw [← Finset.sum_coe_sort G.sourceArrows (fun e => G.sampledDuration
    (fun k => ((1+k : ℕ) : ℝ)^2) n (interiorOption (G.head e)))]
  apply Finset.sum_le_sum
  intro e _
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (ChoiceTape.weight_nonneg _ _
    (G.outgoingChoiceWeight_nonneg hs) _ _ _)
  change ((G.outgoingLiveLength n (interiorOption (G.head e.val)) z : ℕ) : ℝ)^2 ≤ _
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) 2

/-- The reflected outgoing walk has the same grounded all-ones
potential. Its own killed duration estimates therefore give the same
upper bound as the forward walk. -/
theorem DirectedNetwork.reverse_sourceContinuationLength_sq_le
    (hg : G.ReachesGround) (hb : G.Balanced) (D : ℝ) (hD : 0 ≤ D)
    (hd : ∀ x, G.outDegree x ≤ D) (w : I → ℝ) (hw : G.grounded w = fun _ => 1)
    (n : ℕ) :
    let R := G.reverseNetwork
    (∑ p : R.SourceTape n, R.sourceTapeWeight p * (R.sourceContinuationLength p : ℝ)^2) ≤
      (Fintype.card E : ℝ) + 4 * D^2 * ∑ x, w x := by
  intro R
  have hr := G.reverseNetwork_reachesGround hg
  have hbr := G.reverseNetwork_balanced hb
  have hs := R.reachesSink_of_balanced hbr hr
  have hwr : R.grounded w = fun _ => 1 := by
    funext x
    have h := congrFun hw x
    simpa [R, grounded, dirichlet, reverseDirichlet, reverseNetwork, outFlux, inFlux,
      gradient, neg_sub, add_comm] using h
  have hdegree (x : I) : 0 ≤ R.outDegree x ∧ R.outDegree x ≤ D := by
    refine ⟨(R.positive_outDegree hs x).le, ?_⟩
    change G.inDegree x ≤ D
    rw [← hb x]
    exact hd x
  obtain ⟨u, hu, _, hlim⟩ := R.sourceDuration_limits hr hbr
  obtain ⟨z, hz, _⟩ := R.grounded_existsUnique hr R.outDegree
  have hsol : R.dirichlet u = R.outDegree := by
    funext x
    rw [R.dirichlet_eq_outDegree_mul_deficit hs, hu, mul_one]
  have hpair := R.dirichlet_self_comparison hbr hsol hz
  have hones := R.grounded_quadratic_le_constant hr hD hdegree hz hwr
  have hcap := R.sourceContinuationLength_sq_le_limit hs hlim n
  have hcount := R.sourceCount_add_sum_outDegree
  simp_rw [mul_comm (R.outDegree _) (u _)] at hcap
  rw [hcount] at hcap
  linarith

namespace CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))

/-- The cutoff-independent duration input for the actual forward
post-cut oriented network. -/
theorem cutSourceContinuationLength_sq_le (s : V.PathSigns ω) (n : ℕ) :
    let G := V.directed ω core (V.orientationFromSigns ω core s)
    ∃ w : V.Interior ω core → ℝ, G.grounded w = (fun _ => 1) ∧
      (∑ p : G.SourceTape n, G.sourceTapeWeight p * (G.sourceContinuationLength p : ℝ)^2) ≤
        4 * (d : ℝ) * V.sites.card + 4 * (d : ℝ)^2 * ∑ x, w x := by
  dsimp only
  let O := V.orientationFromSigns ω core s
  let G := V.directed ω core O
  have hs := G.reachesSink_of_balanced (V.orientationFromSigns_balanced ω core s)
    (V.reachesGround ω core O)
  obtain ⟨first, second, w, hw, _, hsecond, _, hbound⟩ := V.cutSourceDuration_le_allOnes ω core s
  exact ⟨w, hw, (G.sourceContinuationLength_sq_le_limit hs hsecond n).trans hbound⟩

end CutVolume
end LorentzMirror.Moments
