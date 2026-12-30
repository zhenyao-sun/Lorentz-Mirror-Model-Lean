import LorentzMirror.Affine.SignedFlux
import LorentzMirror.Moments.Dirichlet
import Mathlib.Analysis.Real.Sqrt

open MeasureTheory
open scoped BigOperators

namespace LorentzMirror.Affine

open Moments DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

/-- The inverse of the actual symmetric grounded operator. -/
def groundedInverse (hg : G.ReachesGround) : (I → ℝ) ≃ₗ[ℝ] (I → ℝ) :=
  (LinearEquiv.ofBijective G.groundedLinear (by
    constructor
    · intro u v h
      exact G.grounded_injective hg (by simpa only [G.groundedLinear_apply] using h)
    · intro r
      simpa only [G.groundedLinear_apply] using (G.grounded_existsUnique hg r).exists)).symm

@[simp]
theorem grounded_inverse_apply (hg : G.ReachesGround) (r : I → ℝ) :
    G.grounded (groundedInverse G hg r) = r := by
  have h := (groundedInverse G hg).symm_apply_apply r
  rw [← G.groundedLinear_apply]
  exact h

/-- The exact squared dual norm of a charge on grounded tests. -/
def dualEnergy (hg : G.ReachesGround) (r : I → ℝ) : ℝ :=
  G.energy (groundedInverse G hg r)

theorem pair_le_dualEnergy (hg : G.ReachesGround) (r t : I → ℝ) :
    |∑ x, t x * r x| ≤ √(dualEnergy G hg r) * √(G.energy t) := by
  let z := groundedInverse G hg r
  have hp : (∑ x, t x * r x) = G.energyPair t z := by
    rw [← G.grounded_green, grounded_inverse_apply G hg]
  rw [hp]
  change |G.energyPair t z| ≤ √(G.energy z) * √(G.energy t)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (G.gradient (zeroExtend t)) (G.gradient (zeroExtend z))
  have h : (G.energyPair t z)^2 ≤ G.energy t * G.energy z := by
    simpa only [energy, energyPair, sq] using hc
  rw [← Real.sqrt_mul (G.energy_nonneg _), mul_comm (G.energy z),
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

/-- The linear charge representing one grounded edge gradient. -/
def edgeCharge (e : E) (x : I) : ℝ := by
  classical
  exact (if G.head e = .inl x then 1 else 0) -
    (if G.tail e = .inl x then 1 else 0)

theorem pair_edgeCharge (e : E) (t : I → ℝ) :
    (∑ x, t x * edgeCharge G e x) = G.gradient (zeroExtend t) e := by
  classical
  cases hh : G.head e <;> cases ht : G.tail e <;>
    simp [edgeCharge, hh, ht, gradient, mul_sub, mul_ite, Finset.sum_sub_distrib]

/-- Reciprocity expresses edge evaluation of the inverse through the fixed
grounded solution of that edge's unit charge. These tests are fixed by the
unsigned network even if the optimized charge depends on random signs. -/
theorem gradient_inverse_eq_pair (hg : G.ReachesGround) (e : E) (r : I → ℝ) :
    G.gradient (zeroExtend (groundedInverse G hg r)) e =
      ∑ x, groundedInverse G hg (edgeCharge G e) x * r x := by
  rw [← pair_edgeCharge G]
  let z := groundedInverse G hg r
  let v := groundedInverse G hg (edgeCharge G e)
  have hz : G.grounded z = r := grounded_inverse_apply G hg r
  have hv : G.grounded v = edgeCharge G e := grounded_inverse_apply G hg _
  calc
    _ = G.energyPair z v := by rw [← G.grounded_green, hv]
    _ = G.energyPair v z := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by rw [← G.grounded_green, hz]

/-- Summing a pointwise covariance bound over fixed unit-edge tests gives
a bound on the squared dual norm of a random charge. No maximizing test
is conditioned on the signs. The comparison charges can be cell-endpoint
evaluation charges from the same unsigned network. -/
theorem integral_dualEnergy_le_of_test_variance {Ω J : Type*} [Fintype Ω] [Fintype J]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hg : G.ReachesGround) (r : Ω → I → ℝ) (q : J → I → ℝ) (w : J → ℝ) (C : ℝ)
    (htest : ∀ t : I → ℝ,
      (∫ o, (∑ x, t x * r o x)^2 ∂μ) ≤ C * ∑ j, w j * (∑ x, t x * q j x)^2) :
    (∫ o, dualEnergy G hg (r o) ∂μ) ≤ C * ∑ j, w j * dualEnergy G hg (q j) := by
  have hi (e : E) :
      Integrable (fun o => (G.gradient (zeroExtend (groundedInverse G hg (r o))) e)^2) μ :=
    (SimpleFunc.ofFinite _).integrable_of_isFiniteMeasure
  simp only [dualEnergy, energy, energyPair, ← sq]
  rw [integral_finsetSum _ (fun e _ => hi e)]
  calc
    _ ≤ ∑ e, C * ∑ j, w j * (G.gradient (zeroExtend (groundedInverse G hg (q j))) e)^2 := by
      apply Finset.sum_le_sum
      intro e _
      simpa only [gradient_inverse_eq_pair G hg] using htest (groundedInverse G hg (edgeCharge G e))
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [← Finset.mul_sum]

open Classical in
/-- Exact conditional second moment of the grounded dual norm for signed
edge charges. Contributions along one physical path are added before
squaring. The underlying grounded network is fixed throughout. -/
theorem integral_dualEnergy_path_charges {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d)
    {J : Type*} [Fintype J] (hg : G.ReachesGround)
    (path : J → V.PathRepresentative ω) (q : J → I → ℝ) :
    (∫ c, dualEnergy G hg (fun x => ∑ j, q j x * V.coinSign ω (path j) c) ∂V.pathCoinLaw ω) =
      ∑ k : V.PathRepresentative ω, dualEnergy G hg (fun x => ∑ j, if path j = k then q j x else 0) := by
  classical
  let test (e : E) := groundedInverse G hg (edgeCharge G e)
  let r (c : V.PathCoins ω) (x : I) := ∑ j, q j x * V.coinSign ω (path j) c
  let w (k : V.PathRepresentative ω) (x : I) := ∑ j, if path j = k then q j x else 0
  have hi (e : E) : Integrable (fun c => (G.gradient (zeroExtend (groundedInverse G hg (r c))) e)^2)
      (V.pathCoinLaw ω) := (SimpleFunc.ofFinite _).integrable_of_isFiniteMeasure
  have hr (e : E) (c : V.PathCoins ω) :
      G.gradient (zeroExtend (groundedInverse G hg (r c))) e =
        ∑ j, (∑ x, test e x * q j x) * V.coinSign ω (path j) c := by
    rw [gradient_inverse_eq_pair G hg]
    simp only [r, test, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
    rw [Finset.sum_comm]
  have hw (e : E) (k : V.PathRepresentative ω) :
      G.gradient (zeroExtend (groundedInverse G hg (w k))) e =
        ∑ j, if path j = k then (∑ x, test e x * q j x) else 0 := by
    rw [gradient_inverse_eq_pair G hg]
    simp only [w, test, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp_all
  change (∫ c, dualEnergy G hg (r c) ∂V.pathCoinLaw ω) =
    ∑ k, dualEnergy G hg (w k)
  simp only [dualEnergy, energy, energyPair, ← sq]
  rw [integral_finsetSum _ (fun e _ => hi e), Finset.sum_comm]
  simp_rw [hr, hw, integral_sq_grouped_flux]

end

end LorentzMirror.Affine
