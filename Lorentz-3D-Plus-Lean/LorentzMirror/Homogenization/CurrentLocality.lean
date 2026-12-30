import LorentzMirror.Moments.GroundedHeat

open Finset
open scoped Matrix

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {I T E : Type*} [Fintype I] [Fintype E] [DecidableEq I]
variable (G : DirectedNetwork I T E)

/-- One step in the undirected core graph, allowing a stationary step. -/
def currentStep (x y : I) : Prop :=
  x = y ∨ ∃ e : E,
    (G.tail e = .inl x ∧ G.head e = .inl y) ∨
    (G.head e = .inl x ∧ G.tail e = .inl y)

/-- The graph ball can be tested by at most this many core steps, with
stationary steps padding any shorter route. -/
def currentBall (x : I) : ℕ → I → Prop
  | 0 => fun y => x = y
  | k + 1 => fun y => ∃ z, currentBall x k z ∧ currentStep G z y

theorem currentStep_of_grounded_entry_ne_zero {x y : I}
    (h : G.groundedMatrix x y ≠ 0) : currentStep G x y := by
  classical
  contrapose! h
  rcases not_or.mp h with ⟨hxy, hEdge⟩
  simp only [DirectedNetwork.groundedMatrix, LinearMap.toMatrix'_apply,
    DirectedNetwork.groundedLinear_apply, DirectedNetwork.grounded]
  have hzero : DirectedNetwork.zeroExtend (Pi.single y (1 : ℝ)) (.inl (β := T) x) = 0 := by
    simp [Pi.single_apply, hxy]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : ℝ))
  · unfold DirectedNetwork.dirichlet DirectedNetwork.outFlux
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : G.tail e = .inl x
    · have hn : G.head e ≠ .inl y := fun hn => hEdge ⟨e, Or.inl ⟨he, hn⟩⟩
      have hy : DirectedNetwork.zeroExtend (Pi.single y (1 : ℝ)) (G.head e) = 0 := by
        cases hb : G.head e with
        | inr t => simp [DirectedNetwork.zeroExtend]
        | inl j =>
          have hne : j ≠ y := fun eq => hn (eq ▸ hb)
          simp [DirectedNetwork.zeroExtend, Pi.single_apply, hne]
      simp [DirectedNetwork.gradient, he, hy, hzero]
    · simp [he]
  · unfold DirectedNetwork.reverseDirichlet DirectedNetwork.inFlux
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : G.head e = .inl x
    · have hn : G.tail e ≠ .inl y := fun hn => hEdge ⟨e, Or.inr ⟨he, hn⟩⟩
      have hy : DirectedNetwork.zeroExtend (Pi.single y (1 : ℝ)) (G.tail e) = 0 := by
        cases hb : G.tail e with
        | inr t => simp [DirectedNetwork.zeroExtend]
        | inl j =>
          have hne : j ≠ y := fun eq => hn (eq ▸ hb)
          simp [DirectedNetwork.zeroExtend, Pi.single_apply, hne]
      simp [DirectedNetwork.gradient, he, hy, hzero]
    · simp [he]

theorem currentBall_of_grounded_pow_ne_zero (k : ℕ) {x y : I}
    (h : (G.groundedMatrix ^ k) x y ≠ 0) : currentBall G x k y := by
  classical
  induction k generalizing y with
  | zero =>
    by_contra! hxy
    exact h (by simp [Matrix.one_apply, currentBall] at hxy ⊢; exact hxy)
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    by_contra! hn
    apply h
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : (G.groundedMatrix ^ k) x z = 0
    · simp [hz]
    · have he : G.groundedMatrix z y = 0 := by
        by_contra hne
        exact hn ⟨z, ih hz, currentStep_of_grounded_entry_ne_zero G hne⟩
      simp [he]

/-- Applying any finite heat polynomial at a vertex only samples the input
inside its graph ball, on the actual grounded operator. -/
theorem grounded_pow_mulVec_eq_of_ball (k : ℕ) (x : I) {f g : I → ℝ}
    (h : ∀ y, currentBall G x k y → f y = g y) :
    (G.groundedMatrix ^ k *ᵥ f) x = (G.groundedMatrix ^ k *ᵥ g) x := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : (G.groundedMatrix ^ k) x y = 0
  · simp [hy]
  · rw [h y (currentBall_of_grounded_pow_ne_zero G k hy)]

theorem grounded_polynomial_mulVec_eq_of_ball (N : ℕ) (x : I) (c : ℕ → ℝ)
    {f g : I → ℝ}
    (h : ∀ k < N, ∀ y, currentBall G x k y → f y = g y) :
    (∑ k ∈ range N, c k * (G.groundedMatrix ^ k *ᵥ f) x) =
    ∑ k ∈ range N, c k * (G.groundedMatrix ^ k *ᵥ g) x := by
  exact Finset.sum_congr rfl fun k hk => congrArg (c k * ·)
    (grounded_pow_mulVec_eq_of_ball G k x (h k (Finset.mem_range.mp hk)))

/-- Truncating the heat construction to a polynomial gives a physical
current. At each end of its labelled edge the test is confined to a
bounded graph ball. -/
noncomputable def groundedPolynomialCurrent (N : ℕ) (c : ℕ → ℝ) (f : I → ℝ)
    (e : E) : ℝ :=
  G.gradient (DirectedNetwork.zeroExtend fun x =>
    ∑ k ∈ range N, c k * (G.groundedMatrix ^ k *ᵥ f) x) e

theorem groundedPolynomialCurrent_eq_of_ball (N : ℕ) (c : ℕ → ℝ) (e : E)
    {f g : I → ℝ}
    (h : ∀ x, G.tail e = .inl x ∨ G.head e = .inl x →
      ∀ k < N, ∀ y, currentBall G x k y → f y = g y) :
    groundedPolynomialCurrent G N c f e = groundedPolynomialCurrent G N c g e := by
  unfold groundedPolynomialCurrent DirectedNetwork.gradient
  congr 1
  · cases he : G.head e with
    | inr t => rfl
    | inl x =>
      exact grounded_polynomial_mulVec_eq_of_ball G N x c (h x (Or.inr he))
  · cases he : G.tail e with
    | inr t => rfl
    | inl x =>
      exact grounded_polynomial_mulVec_eq_of_ball G N x c (h x (Or.inl he))

/-- The grounded graph current solves the signed divergence equation with
the grounded matrix times its potential. The identity uses each labelled
arrow once and also applies to terminal-to-terminal arrows. -/
theorem grounded_gradient_divergence (u : I → ℝ) (x : I) :
    G.inFlux (G.gradient (DirectedNetwork.zeroExtend u)) x -
      G.outFlux (G.gradient (DirectedNetwork.zeroExtend u)) x =
      (G.groundedMatrix *ᵥ u) x := by
  rw [G.groundedMatrix_mulVec]
  unfold DirectedNetwork.grounded DirectedNetwork.dirichlet DirectedNetwork.reverseDirichlet
  rw [show G.outFlux (fun e => -G.gradient (DirectedNetwork.zeroExtend u) e) x =
      -G.outFlux (G.gradient (DirectedNetwork.zeroExtend u)) x by
    classical
    unfold DirectedNetwork.outFlux
    rw [← Finset.sum_neg_distrib]
    congr 1
    funext e
    split <;> simp_all]
  ring

end LorentzMirror.Homogenization
