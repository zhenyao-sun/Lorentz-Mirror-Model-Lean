import LorentzMirror.Homogenization.FiniteGreen
import LorentzMirror.Homogenization.ResidualHarmonic
import LorentzMirror.Moments.ExitGreen
import Mathlib.Tactic.Linarith

open Filter
open scoped BigOperators Matrix Topology Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

def reverseNetwork : DirectedNetwork I T E := ⟨G.head, G.tail⟩

private theorem reverse_dirichlet (u : I → ℝ) :
    (reverseNetwork G).dirichlet u = G.reverseDirichlet u := by
  funext x
  unfold dirichlet reverseDirichlet outFlux inFlux
  simp [reverseNetwork, gradient, neg_sub]

private theorem reverse_ground (hg : G.ReachesGround) : (reverseNetwork G).ReachesGround := by
  intro x
  obtain ⟨t, ht⟩ := hg x
  have hAdj : G.Adj ≤ (reverseNetwork G).Adj := by
    rintro a b ⟨e, h | h⟩
    · exact ⟨e, Or.inr h⟩
    · exact ⟨e, Or.inl h⟩
  exact ⟨t, Relation.ReflTransGen.mono hAdj _ _ ht⟩

private theorem reverse_balance (hb : G.Balanced) : (reverseNetwork G).Balanced :=
  fun x => (hb x).symm

private theorem green_column (hg : G.ReachesGround) (hb : G.Balanced) (x : I) :
    G.dirichlet (G.countingLaplacian⁻¹.col x) = Pi.single x 1 := by
  have hd := isUnit_iff_ne_zero.mpr (G.countingLaplacian_det_ne_zero hg hb)
  rw [← G.countingLaplacian_mulVec, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]

/-- Reversing all arrows exchanges the two indices of the Green matrix.
This applies when the two distinct terminals enter at the same vertex. -/
theorem reverse_green_entry (hg : G.ReachesGround) (hb : G.Balanced) (x z : I) :
    (G.countingLaplacian⁻¹) z x = ((reverseNetwork G).countingLaplacian⁻¹) x z := by
  have hu := green_column G hg hb x
  have hv := green_column (reverseNetwork G) (reverse_ground G hg) (reverse_balance G hb) z
  rw [reverse_dirichlet G] at hv
  have hs (i : I) : (Pi.single i (1 : ℝ) : I → ℝ) = fun j => if j = i then 1 else 0 := by
    funext j
    by_cases h : j = i <;> simp [Pi.single, h]
  rw [hs] at hu hv
  simpa only [Matrix.col_apply] using green_entries_reverse G hb _ _ x z hu hv

private theorem prefix_add (f g : T → ℝ) (n : ℕ) :
    G.exitPrefix (f + g) n = G.exitPrefix f n + G.exitPrefix g n := by
  induction n with
  | zero => ext x; simp [exitPrefix]
  | succ n ih =>
    have hp : potential (G.exitPrefix (f + g) n) (f + g) =
        potential (G.exitPrefix f n) f + potential (G.exitPrefix g n) g := by
      rw [ih]
      ext a
      cases a <;> rfl
    simp only [exitPrefix, hp]
    funext x
    unfold outAverage
    change G.outFlux ((fun e => potential (G.exitPrefix f n) f (G.head e)) +
      (fun e => potential (G.exitPrefix g n) g (G.head e))) x / G.outDegree x = _
    rw [← G.outFluxLinear_apply, map_add]
    exact add_div ..

private theorem prefix_payoff_mono {f g : T → ℝ} (h : f ≤ g) (n : ℕ) :
    G.exitPrefix f n ≤ G.exitPrefix g n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    intro x
    rw [exitPrefix, exitPrefix, outAverage, outAverage]
    have hdeg : 0 ≤ G.outDegree x := by
      unfold outDegree outFlux
      exact Finset.sum_nonneg fun e _ => by split <;> norm_num
    apply div_le_div_of_nonneg_right _ hdeg
    unfold outFlux
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases he : G.tail a = .inl x
    · simp only [he, ite_true]
      cases hH : G.head a with
      | inl y => exact ih y
      | inr t => exact h t
    · simp [he]

/-- The two reversed exit probabilities for distinct old source labels
are nonnegative and sum to at most one, even at a common entrance.
These are the coefficients in the residual two-source covariance step. -/
theorem reverse_exit_pair_bounds (hg : G.ReachesGround) (hb : G.Balanced)
    (a b : E) (s t : T) (hneq : s ≠ t) (x z w : I)
    (ha : G.tail a = .inr s) (hb' : G.tail b = .inr t)
    (hx : G.head a = .inl x) (hz : G.head b = .inl z)
    (hs : ∀ c, G.tail c = .inr s → c = a)
    (ht : ∀ c, G.tail c = .inr t → c = b) :
    0 ≤ (G.countingLaplacian⁻¹) x w ∧ 0 ≤ (G.countingLaplacian⁻¹) z w ∧
      (G.countingLaplacian⁻¹) x w + (G.countingLaplacian⁻¹) z w ≤ 1 := by
  let R := reverseNetwork G
  have hG : R.ReachesGround := reverse_ground G hg
  have hB : R.Balanced := reverse_balance G hb
  have hA := R.exitPrefix_tendsto_green hG hB a s x ha hx hs w
  have hC := R.exitPrefix_tendsto_green hG hB b t z hb' hz ht w
  rw [← reverse_green_entry G hg hb w x] at hA
  rw [← reverse_green_entry G hg hb w z] at hC
  have h0 (t : T) : (0 : T → ℝ) ≤ sinkPayoff t := by
    intro v
    simp [sinkPayoff, apply_ite]
  have hbnd : sinkPayoff s + sinkPayoff t ≤ fun _ => (1 : ℝ) := by
    intro v
    by_cases hs' : v = s
    · subst v
      simp [sinkPayoff, hneq]
    · by_cases ht' : v = t <;> simp [sinkPayoff, hs', ht', hneq.symm]
  have hzero (n : ℕ) : R.exitPrefix 0 n = 0 := by
    have h := prefix_add R 0 0 n
    simp only [add_zero] at h
    funext x
    have hx := congrFun h x
    simp only [Pi.add_apply] at hx
    change R.exitPrefix 0 n x = 0
    linarith
  refine ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hA (fun n => ?_),
    le_of_tendsto_of_tendsto' tendsto_const_nhds hC (fun n => ?_), ?_⟩
  · simpa only [hzero, Pi.zero_apply] using prefix_payoff_mono R (h0 s) n w
  · simpa only [hzero, Pi.zero_apply] using prefix_payoff_mono R (h0 t) n w
  · apply le_of_tendsto_of_tendsto' (hA.add hC) (R.exitPrefix_one_tendsto_one hG hB w)
    intro n
    have he := prefix_payoff_mono R hbnd n w
    rw [prefix_add] at he
    exact he


/-- Convert the one-departure residual equations into the antiparallel
increments in the conditional covariance proof. The two source labels
remain distinct even if both of their interior entrances are the same. -/
theorem entrance_increments_of_residual_rhs (hg : G.ReachesGround) (hb : G.Balanced)
    (a b : E) (s t : T) (hneq : s ≠ t) (x z : I)
    (ha : G.tail a = .inr s) (hb' : G.tail b = .inr t)
    (hx : G.head a = .inl x) (hz : G.head b = .inl z)
    (hs : ∀ c, G.tail c = .inr s → c = a)
    (ht : ∀ c, G.tail c = .inr t → c = b)
    (old updated : I → ℂ) (newFirst : ℂ)
    (hRe : G.dirichlet (fun i => (updated i - old i).re) =
      fun i => if i = x then (updated x - newFirst).re else 0)
    (hIm : G.dirichlet (fun i => (updated i - old i).im) =
      fun i => if i = x then (updated x - newFirst).im else 0) :
    ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧
      updated z - old z = (-(r : ℂ)) * (newFirst - old x) := by
  classical
  let D := updated x - newFirst
  let column := G.countingLaplacian⁻¹.col x
  have hresponse (f : I → ℝ) (c : ℝ)
      (h : G.dirichlet f = fun i => if i = x then c else 0) : f = c • column := by
    apply G.dirichlet_injective hg hb
    rw [h, ← G.dirichletLinear_apply, map_smul, G.dirichletLinear_apply, green_column G hg hb]
    funext i
    by_cases hi : i = x <;> simp [Pi.single, hi]
  have hr := hresponse _ D.re hRe
  have hi := hresponse _ D.im hIm
  have hvalue (v : I) : updated v - old v = ((G.countingLaplacian⁻¹ v x : ℝ) : ℂ) * D := by
    apply Complex.ext
    · simpa [Complex.mul_re, column, Matrix.col_apply, mul_comm] using congrFun hr v
    · simpa [Complex.mul_im, column, Matrix.col_apply, mul_comm] using congrFun hi v
  obtain ⟨ha₀, hb₀, hab⟩ := reverse_exit_pair_bounds G hg hb a b s t hneq x z x ha hb' hx hz hs ht
  exact entrance_mean_increments ha₀ hb₀ hab (old x) (old z) newFirst (updated z)
    (updated x) (hvalue x) (hvalue z)

end LorentzMirror.Homogenization
