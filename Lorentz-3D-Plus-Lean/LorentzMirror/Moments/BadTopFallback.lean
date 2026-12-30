import LorentzMirror.Moments.GroundedHeat
import LorentzMirror.Moments.GroundedSpectrum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace LorentzMirror.Moments.DirectedNetwork
open scoped Classical BigOperators
open SimpleGraph

variable {I T E : Type*} [Fintype I] [Fintype T] [Fintype E] (G : DirectedNetwork I T E)

/-- Underlying simple graph of the finite physical cut graph. Loops
cannot help a path reach a terminal. -/
def groundSimpleGraph : SimpleGraph (I ⊕ T) where
  Adj x y := x ≠ y ∧ G.Adj x y
  symm := by
    constructor
    rintro x y ⟨hne,e,h | h⟩
    · exact ⟨hne.symm,e,Or.inr h.symm⟩
    · exact ⟨hne.symm,e,Or.inl h.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem groundSimpleGraph_reachable {x y : I ⊕ T}
    (h : Relation.ReflTransGen G.Adj x y) : G.groundSimpleGraph.Reachable x y := by
  induction h with
  | refl => exact .refl x
  | @tail u v _ huv ih =>
    by_cases he : u = v
    · exact he ▸ ih
    · exact ih.trans (SimpleGraph.Adj.reachable (G := G.groundSimpleGraph) ⟨he,huv⟩)

private theorem adj_difference_le_sqrt_energy (u : I → ℝ) {x y : I ⊕ T} (h : G.Adj x y) :
    |zeroExtend u x - zeroExtend u y| ≤ Real.sqrt (G.energy u) := by
  obtain ⟨e, hp⟩ := h
  have he : (G.gradient (zeroExtend u) e)^2 ≤ G.energy u := by
    rw [energy, energyPair, pow_two]
    exact Finset.single_le_sum (fun e _ => mul_self_nonneg (G.gradient (zeroExtend u) e))
      (Finset.mem_univ e)
  have hl : |G.gradient (zeroExtend u) e| ≤ Real.sqrt (G.energy u) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt he
  rcases hp with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · simpa only [gradient,hx,hy,abs_sub_comm] using hl
  · simpa only [gradient,hx,hy] using hl

private theorem walk_difference_le_sqrt_energy (u : I → ℝ) {x y : I ⊕ T}
    (P : G.groundSimpleGraph.Walk x y) :
    |zeroExtend u x - zeroExtend u y| ≤ (P.length : ℝ) * Real.sqrt (G.energy u) := by
  induction P with
  | nil => simp
  | @cons a b c h P ih =>
    refine (abs_sub_le (zeroExtend u a) (zeroExtend u b) (zeroExtend u c)).trans ?_
    rw [Walk.length_cons, Nat.cast_succ, add_mul]
    simpa only [one_mul, add_comm] using add_le_add (G.adj_difference_le_sqrt_energy u h.2) ih

/-- Every physical vertex has a grounding path of length at most the
number of labelled vertices. This deterministic estimate also covers
configurations with a bad top. -/
theorem abs_le_card_mul_sqrt_energy (hg : G.ReachesGround) (u : I → ℝ) (x : I) :
    |u x| ≤ (Fintype.card I + Fintype.card T : ℝ) * Real.sqrt (G.energy u) := by
  obtain ⟨t,ht⟩ := hg x
  classical
  obtain ⟨p⟩ := G.groundSimpleGraph_reachable ht
  have hl : (p.toPath.val.length : ℝ) ≤ (Fintype.card I + Fintype.card T : ℝ) := by
    exact_mod_cast (by simpa only [Fintype.card_sum] using p.toPath.property.length_lt.le :
      p.toPath.val.length ≤ Fintype.card I + Fintype.card T)
  have hp := G.walk_difference_le_sqrt_energy u p.toPath.val
  simp only [zeroExtend, sub_zero] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _))

theorem mass_sq_le_card_energy (hg : G.ReachesGround) (u : I → ℝ) :
    (∑ x, u x)^2 ≤
      ((Fintype.card I : ℝ) * (Fintype.card I + Fintype.card T : ℝ))^2 * G.energy u := by
  have h := (Finset.abs_sum_le_sum_abs u Finset.univ).trans
    (Finset.sum_le_sum fun x _ => G.abs_le_card_mul_sqrt_energy hg u x)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at h
  have hp := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (G.energy_nonneg u)] at hp

/-- A deterministic polynomial bound for the all-ones grounded
resolvent on arbitrary finite physical cut graphs. -/
theorem grounded_ones_card_bound (hg : G.ReachesGround)
    (u : I → ℝ) (hu : G.grounded u = fun _ => 1) :
    (∑ x, u x) ≤ ((Fintype.card I : ℝ) * (Fintype.card I + Fintype.card T : ℝ))^2 := by
  have he := G.sum_pair_grounded u u
  rw [hu] at he
  simp only [mul_one] at he
  have h := G.mass_sq_le_card_energy hg u
  change (∑ x, u x) = G.energy u at he
  rw [← he] at h
  by_contra! hn
  have hpos : 0 < ∑ x, u x := (sq_nonneg _).trans_lt hn
  nlinarith only [h, mul_lt_mul_of_pos_right hn hpos]

/-- Size alone gives a spectral gap on any ground-reaching finite graph. -/
theorem one_le_size_mul_groundedEigenvalue [DecidableEq I] (hg : G.ReachesGround) (i : I) :
    1 ≤ ((Fintype.card I : ℝ) * (Fintype.card I + Fintype.card T : ℝ)^2) *
      G.groundedEigenvalues i := by
  let v := G.groundedMatrix_hermitian.eigenvectorBasis i
  let u : I → ℝ := v
  have hvec : G.grounded u = G.groundedEigenvalues i • u := by
    rw [← G.groundedMatrix_mulVec]
    exact G.groundedMatrix_hermitian.mulVec_eigenvectorBasis i
  have hv : v ≠ 0 := G.groundedMatrix_hermitian.eigenvectorBasis.orthonormal.ne_zero i
  have hp : 0 < ∑ x, (u x)^2 := by
    obtain ⟨x, hx⟩ : ∃ x, u x ≠ 0 := by
      by_contra! hn
      apply hv
      ext x
      exact hn x
    exact (sq_pos_of_ne_zero hx).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ x))
  have henergy : G.energy u = G.groundedEigenvalues i * ∑ x, (u x)^2 := by
    rw [energy, ← G.sum_pair_grounded, hvec, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by simp [Pi.smul_apply, smul_eq_mul]; ring)
  have hpoint (x : I) : (u x)^2 ≤ (Fintype.card I + Fintype.card T : ℝ)^2 * G.energy u := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (G.abs_le_card_mul_sqrt_energy hg u x) 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt (G.energy_nonneg u)] at h
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpoint x)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [henergy] at hsum
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_one]
  convert hsum using 1 <;> ring

/-- Exceptional geometries still have heat-trace decay, with a coefficient
polynomial in the graph size. -/
theorem groundedHeat_trace_size_bound [DecidableEq I] (hg : G.ReachesGround)
    {α t : ℝ} (hα : 0 ≤ α) (ht : 0 < t) :
    (G.groundedHeat t).trace ≤
      ((Fintype.card I : ℝ) * (((Fintype.card I : ℝ) *
        (Fintype.card I + Fintype.card T : ℝ)^2)^α)) *
        Real.Gamma (α + 1) * (1 / t)^α := by
  let P := (Fintype.card I : ℝ) * (Fintype.card I + Fintype.card T : ℝ)^2
  have hP : 0 ≤ P := by dsimp [P]; positivity
  apply G.groundedHeat_trace_le_of_lowCount (by linarith) ht
  intro s hs
  by_cases h : 1 ≤ P * s
  · have hcard : (lowCount G.groundedEigenvalues s : ℝ) ≤ Fintype.card I := by
      have hn := (Finset.card_filter_le (Finset.univ : Finset I)
        (fun i => G.groundedEigenvalues i < s)).trans_eq Finset.card_univ
      change lowCount G.groundedEigenvalues s ≤ Fintype.card I at hn
      exact_mod_cast hn
    calc
      _ ≤ (Fintype.card I : ℝ) := hcard
      _ = (Fintype.card I : ℝ) * 1 := (mul_one _).symm
      _ ≤ (Fintype.card I : ℝ) * (P * s)^α := mul_le_mul_of_nonneg_left
        (by simpa using Real.rpow_le_rpow zero_le_one h hα) (Nat.cast_nonneg _)
      _ = _ := by rw [Real.mul_rpow hP hs.le, mul_assoc]
  · have hzero : lowCount G.groundedEigenvalues s = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      exact h ((G.one_le_size_mul_groundedEigenvalue hg i).trans
        (mul_le_mul_of_nonneg_left hi'.le hP))
    rw [hzero, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hP _)) (Real.rpow_nonneg hs.le _)

end LorentzMirror.Moments.DirectedNetwork
