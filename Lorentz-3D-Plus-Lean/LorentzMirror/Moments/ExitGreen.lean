import LorentzMirror.Moments.CountingMatrix
import LorentzMirror.Moments.ExitWalk

open Filter
open scoped BigOperators Matrix Topology

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

def sinkPayoff (t : T) (z : T) : ℝ := by
  classical
  exact if z = t then 1 else 0

open Classical in
theorem sinkPayoff_forcing (e : E) (t : T) (y : I) (ht : G.head e = .inr t)
    (hy : G.tail e = .inl y) (hu : ∀ b, G.head b = .inr t → b = e) :
    G.forcing (sinkPayoff t) = Pi.single y 1 := by
  classical
  funext x
  unfold forcing outFlux
  rw [Finset.sum_eq_single e]
  · by_cases h : y = x <;> simp [hy, ht, potential, sinkPayoff, Pi.single, h, eq_comm]
  · intro b _ hbe
    by_cases hb : G.head b = .inr t
    · exact (hbe (hu b hb)).elim
    · cases h : G.head b with
      | inl z => simp [h, potential]
      | inr z =>
        have hz : z ≠ t := fun he => hb (he ▸ h)
        simp [h, potential, sinkPayoff, hz]
  · simp

open Classical in
/-- If the only arrow into the indicated sink leaves interior vertex `y`,
the exit probability from `x` for the outgoing walk is the Green entry
`(L⁻¹) x y`. For a source entering at `x`, this is also its walk prediction. -/
theorem exitPrefix_tendsto_green (hg : G.ReachesGround) (hb : G.Balanced)
    (e : E) (t : T) (y : I) (ht : G.head e = .inr t)
    (hy : G.tail e = .inl y) (hu : ∀ b, G.head b = .inr t → b = e) (x : I) :
    Tendsto (fun n => G.exitPrefix (sinkPayoff t) n x) atTop
      (𝓝 ((G.countingLaplacian⁻¹) x y)) := by
  classical
  have hs := G.reachesSink_of_balanced hb hg
  obtain ⟨u, hh, hlim⟩ := G.exitPrefix_tendsto_harmonic hs zero_le_one
    (g := sinkPayoff t) (fun z => by by_cases h : z = t <;> simp [sinkPayoff, h])
  have hdir := (G.harmonic_iff_dirichlet hs u (sinkPayoff t)).1 hh
  rw [G.sinkPayoff_forcing e t y ht hy hu, ← G.countingLaplacian_mulVec] at hdir
  have hd := isUnit_iff_ne_zero.mpr (G.countingLaplacian_det_ne_zero hg hb)
  have he := congrArg (fun b => G.countingLaplacian⁻¹ *ᵥ b) hdir
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec,
    Matrix.mulVec_single_one] at he
  simpa [he, Matrix.col_apply] using hlim x

open Classical in
/-- The rank-one determinant splice has the complementary Green value for
the same unique sink exit. The probability interpretation for actual
paired paths additionally requires the uniform assignment count ratio. -/
theorem splice_det_ratio_eq_one_sub_walk_exit (hg : G.ReachesGround) (hb : G.Balanced)
    (e : E) (t : T) (y : I) (ht : G.head e = .inr t)
    (hy : G.tail e = .inl y) (hu : ∀ b, G.head b = .inr t → b = e) (x : I) :
    Tendsto (fun n => 1 - G.exitPrefix (sinkPayoff t) n x) atTop
      (𝓝 ((G.countingLaplacian - Matrix.single y x 1).det / G.countingLaplacian.det)) := by
  rw [Retention.det_splice_ratio _ (G.countingLaplacian_det_ne_zero hg hb)]
  exact tendsto_const_nhds.sub (G.exitPrefix_tendsto_green hg hb e t y ht hy hu x)

end
end LorentzMirror.Moments.DirectedNetwork
