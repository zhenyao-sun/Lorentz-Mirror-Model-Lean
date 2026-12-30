import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.Nat

open Filter Set
open scoped Topology

namespace LorentzMirror.Moments

variable {X E : Type*} [MetricSpace X] [MetricSpace E]

/-- A common starting point and a common Hölder bound on each metric ball.
For nonnegative physical time, the balls about zero are the compact
intervals used in the diffusion theorem. -/
def HolderOnBalls (x₀ : X) (z₀ : E) (C : ℕ → ℝ) (α : ℝ) (f : X → E) : Prop :=
  f x₀ = z₀ ∧ ∀ (n : ℕ) (s t : X), dist s x₀ ≤ n → dist t x₀ ≤ n →
    dist (f s) (f t) ≤ C n * dist s t ^ α

private theorem holderOnBalls_equicontinuous {ι : Type*} {x₀ : X} {z₀ : E}
    {C : ℕ → ℝ} {α : ℝ} (ha : 0 < α) {f : ι → X → E}
    (hf : ∀ i, HolderOnBalls x₀ z₀ C α (f i)) : Equicontinuous f := by
  intro t
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  let n := ⌈dist t x₀⌉₊ + 1
  have ht : dist t x₀ ≤ (n : ℝ) - 1 := by
    have h := Nat.le_ceil (dist t x₀)
    dsimp [n]
    push_cast
    linarith
  have hlim : Tendsto (fun r : ℝ => C n * r ^ α) (𝓝 0) (𝓝 0) := by
    have he := (Real.continuous_rpow_const ha.le).continuousAt (x := (0 : ℝ))
    have h : Tendsto (fun r : ℝ => C n * r ^ α) (𝓝 0) (𝓝 (C n * (0 : ℝ) ^ α)) :=
      tendsto_const_nhds.mul he
    simpa [Real.zero_rpow ha.ne'] using h
  obtain ⟨δ, hδ, hsmall⟩ := Metric.tendsto_nhds_nhds.1 hlim ε hε
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun s hs i => ?_⟩
  have hs₁ := hs.trans_le (min_le_left _ _)
  have hsδ := hs.trans_le (min_le_right _ _)
  have hs' : dist s x₀ ≤ n := by linarith [dist_triangle s t x₀]
  have he := (hf i).2 n t s (by linarith) hs'
  refine he.trans_lt ?_
  have hdd : dist (dist t s) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm t s]
    exact hsδ
  have hsmall' := hsmall hdd
  rw [Real.dist_eq, sub_zero] at hsmall'
  exact (le_abs_self _).trans_lt hsmall'

/-- A closed Hölder family with a common starting point is compact in the
topology of uniform convergence on compact sets. The constant may grow from
one bounded time interval to the next. -/
theorem isCompact_holderOnBalls [ProperSpace E] (x₀ : X) (z₀ : E)
    (C : ℕ → ℝ) {α : ℝ} (ha : 0 < α) :
    IsCompact {f : C(X, E) | HolderOnBalls x₀ z₀ C α f} := by
  let S : Set C(X, E) := {f | HolderOnBalls x₀ z₀ C α f}
  let B : Set (X → E) := {f | HolderOnBalls x₀ z₀ C α f}
  have hB : IsClosed B := by
    have he : B = {f | f x₀ = z₀} ∩
        ⋂ n : ℕ, ⋂ s : X, ⋂ t : X, ⋂ _ : dist s x₀ ≤ n, ⋂ _ : dist t x₀ ≤ n,
          {f | dist (f s) (f t) ≤ C n * dist s t ^ α} := by
      ext f
      simp [B, HolderOnBalls]
    rw [he]
    apply IsClosed.inter
    · exact isClosed_eq (continuous_apply x₀) continuous_const
    · repeat' apply isClosed_iInter; intro
      exact isClosed_le ((continuous_apply _).dist (continuous_apply _)) continuous_const
  let R (x : X) := C ⌈dist x x₀⌉₊ * dist x x₀ ^ α
  have hcontain : B ⊆ Set.univ.pi (fun x => Metric.closedBall z₀ (R x)) := by
    intro f hf
    refine Set.mem_univ_pi.mpr fun x => ?_
    have he := hf.2 ⌈dist x x₀⌉₊ x x₀ (Nat.le_ceil _) (by simp)
    rw [hf.1] at he
    exact he
  have hprod : IsCompact (Set.univ.pi (fun x => Metric.closedBall z₀ (R x))) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have himage : ContinuousMap.toFun '' S = B := by
    refine Set.eq_of_subset_of_subset ?_ ?_
    · rintro _ ⟨f, hf, rfl⟩
      exact hf
    · intro f hf
      let family : Unit → X → E := fun _ => f
      have he := holderOnBalls_equicontinuous ha (f := family) (fun _ => hf)
      have hcont : Continuous f := he.continuous ()
      exact ⟨⟨f, hcont⟩, hf, rfl⟩
  apply ArzelaAscoli.isCompact_of_equicontinuous S
  · rw [himage]
    exact hprod.of_isClosed_subset hB hcontain
  · exact holderOnBalls_equicontinuous ha fun f => f.property

end LorentzMirror.Moments
