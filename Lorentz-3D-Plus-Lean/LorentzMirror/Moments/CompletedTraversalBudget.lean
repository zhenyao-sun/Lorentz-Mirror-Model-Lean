import LorentzMirror.Moments.CompletedEndpointMoment

namespace LorentzMirror.Moments.DirectedNetwork

open scoped Classical BigOperators

noncomputable section

variable {I T E : Type*} [Fintype E] (G : DirectedNetwork I T E)

def sourceContinuation {n : ℕ} (a : E → ℝ) (y : I → ℝ) (p : G.SourceTape n)
    (j : ℕ) : ℝ :=
  ChoiceTape.cumulative G.outgoingStep (G.outgoingReward a y) n
    (interiorOption (G.head p.1.val)) p.2 j

def sourceContinuationLength {n : ℕ} (p : G.SourceTape n) : ℕ :=
  G.outgoingLiveLength n (interiorOption (G.head p.1.val)) p.2

def traversalConstant : ℝ :=
  (((41 / 20 : ℝ) * (21 / 20)) *
    ((41 / 21 : ℝ) ^ (41 / 20 : ℝ)) ^ (1 / 41 : ℝ)) ^ (41 / 40 : ℝ)

/-- Summing over the actual terminal sources preserves the finite
continuation square-function estimate. -/
theorem sourceContinuation_squareFunction (hs : G.ReachesSink) (a : E → ℝ)
    (y : I → ℝ) (n : ℕ) :
    (∑ p : G.SourceTape n, G.sourceTapeWeight p * |G.sourceContinuation a y p n|^(41/20 : ℝ)) ≤
      traversalConstant * ∑ p : G.SourceTape n, G.sourceTapeWeight p *
        (∑ j ∈ Finset.range n,
          (G.sourceContinuation a y p (j+1) - G.sourceContinuation a y p j)^2)^(41/40 : ℝ) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  cases h : G.head e.val with
  | inl x =>
    simpa [traversalConstant, sourceTapeWeight, sourceContinuation, h, interiorOption]
      using G.outgoing_prefix_squareFunction hs a y n x
  | inr t =>
    simp [sourceContinuation, h, interiorOption, G.outgoing_cumulative_cemetery,
      Real.zero_rpow (by norm_num : (41/20 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (41/40 : ℝ) ≠ 0)]

/-- The weighted family keeps the annealed duration and traversal moments
inside the single Hölder bound. -/
theorem annealed_sourceContinuation_traversal {Ω : Type*} [Fintype Ω]
    {I T E : Ω → Type*} [∀ ω, Fintype (E ω)]
    (G : ∀ ω, DirectedNetwork (I ω) (T ω) (E ω))
    (hs : ∀ ω, (G ω).ReachesSink)
    (a : ∀ ω, E ω → ℝ) (y : ∀ ω, I ω → ℝ) (n : ℕ)
    (mass : Ω → ℝ) (hm : ∀ ω, 0 ≤ mass ω) :
    let P := Σ ω, (G ω).SourceTape n
    let W (p : P) := mass p.1 * (G p.1).sourceTapeWeight p.2
    let L (p : P) := (G p.1).sourceContinuationLength p.2
    let S (p : P) := (G p.1).sourceContinuation (a p.1) (y p.1) p.2
    (∑ p, W p * |S p n|^(41/20 : ℝ)) ≤ traversalConstant *
      ((∑ p, W p * (L p : ℝ)^2)^(1/40 : ℝ) *
        (∑ p, W p * ∑ j : Fin (L p), |S p (j+1) - S p j|^(82/39 : ℝ))^(39/40 : ℝ)) := by
  intro P W L S
  have hW (p : P) : 0 ≤ W p := mul_nonneg (hm p.1)
    (ChoiceTape.weight_nonneg _ _ ((G p.1).outgoingChoiceWeight_nonneg (hs p.1)) n _ _)
  calc
    _ ≤ traversalConstant * ∑ p : P, W p *
        (∑ j ∈ Finset.range n, (S p (j+1) - S p j)^2)^(41/40 : ℝ) := by
      simp only [P, W, S, Fintype.sum_sigma, mul_assoc, ← Finset.mul_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro ω _
      rw [mul_left_comm traversalConstant]
      exact mul_le_mul_of_nonneg_left ((G ω).sourceContinuation_squareFunction
        (hs ω) (a ω) (y ω) n) (hm ω)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by unfold traversalConstant; positivity)
      have he (p : P) : (∑ j ∈ Finset.range n, (S p (j+1) - S p j)^2) =
          ∑ j : Fin (L p), (S p (j+1) - S p j)^2 :=
        (G p.1).outgoing_square_sum_eq_liveLength (a p.1) (y p.1) n _ _
      simp_rw [he]
      exact traversal_square_function_41_20 W L (fun p j => S p (j+1) - S p j) hW

end
end LorentzMirror.Moments.DirectedNetwork
