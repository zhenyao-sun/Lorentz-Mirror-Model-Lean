import LorentzMirror.Moments.GroundedHeat
import Mathlib.Analysis.MeanInequalities

namespace LorentzMirror.Moments.DirectedNetwork

open scoped Classical BigOperators Matrix

variable {I T E : Type*} [Fintype I] [Fintype E] [DecidableEq I] (G : DirectedNetwork I T E)

theorem abs_sub_rpow_le (a b r : ℝ) (hr : 1 ≤ r) :
    |a-b|^r ≤ (2 : ℝ)^(r-1) * (|a|^r+|b|^r) := by
  let f (i : Bool) := if i then |a| else |b|
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ (f := f) hr
    (fun i _ => by cases i <;> simp [f])
  have h' : (|a|+|b|)^r ≤ (2 : ℝ)^(r-1) * (|a|^r+|b|^r) := by
    simpa [f, Fintype.sum_bool, add_comm] using h
  exact (Real.rpow_le_rpow (abs_nonneg _) (by simpa using abs_sub_le a 0 b) (by linarith)).trans h'

/-- A uniform high gradient moment follows from the exact killed
heat contraction and the physical incidence degree bound. -/
theorem groundedHeat_gradient_rpow_le (D r : ℝ) (hD : 0 ≤ D) (hr : 1 ≤ r)
    (degree : ∀ x, G.outDegree x + G.inDegree x ≤ D)
    {t : ℝ} (ht : 0 ≤ t) (u : I → ℝ) :
    (∑ e, |G.gradient (zeroExtend (G.groundedHeat t *ᵥ u)) e|^r) ≤
      (2 : ℝ)^(r-1) * D * ∑ i, |u i|^r := by
  let y := G.groundedHeat t *ᵥ u
  let v := fun i => |y i|^r
  have hv (x : I ⊕ T) : |zeroExtend y x|^r = zeroExtend v x := by
    cases x <;> simp [v, Real.zero_rpow (show r ≠ 0 by linarith)]
  have hsum : (∑ e, (zeroExtend v (G.head e) + zeroExtend v (G.tail e))) ≤
      D * ∑ i, v i := by
    have ho := G.sum_mul_outFlux v (fun _ => 1)
    have hi := G.sum_mul_inFlux v (fun _ => 1)
    change (∑ x, v x * G.outDegree x) = ∑ e, zeroExtend v (G.tail e) * 1 at ho
    change (∑ x, v x * G.inDegree x) = ∑ e, zeroExtend v (G.head e) * 1 at hi
    simp only [mul_one] at ho hi
    rw [Finset.sum_add_distrib, ← ho, ← hi, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      rw [← mul_add, mul_comm D]
      exact mul_le_mul_of_nonneg_left (by simpa only [add_comm] using degree x) (Real.rpow_nonneg (abs_nonneg _) _)
  calc
    _ ≤ ∑ e, (2 : ℝ)^(r-1) * (zeroExtend v (G.head e) + zeroExtend v (G.tail e)) :=
      Finset.sum_le_sum fun e _ => by
        rw [← hv, ← hv]
        exact abs_sub_rpow_le _ _ _ hr
    _ ≤ (2 : ℝ)^(r-1) * (D * ∑ i, v i) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (G.groundedHeat_rpow_contraction ht hr u) (by positivity)

/-- Keep both incidences of a loop as separate labels. -/
noncomputable def vertexIncidences (x : I) : Finset (E × Bool) :=
  Finset.univ.filter fun e => (if e.2 then G.tail e.1 else G.head e.1) = .inl x

theorem sum_vertexIncidences (x : I) (a : E → ℝ) :
    (∑ e ∈ G.vertexIncidences x, a e.1) = G.incidence a x := by
  simp [vertexIncidences, Finset.sum_filter, Fintype.sum_prod_type,
    incidence, inFlux, outFlux, Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro e _ <;> split_ifs <;> rfl

theorem card_vertexIncidences (x : I) :
    ((G.vertexIncidences x).card : ℝ) = G.outDegree x + G.inDegree x := by
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, incidence, outDegree, inDegree] using
    G.sum_vertexIncidences x (fun _ => 1)

/-- Unsigned incidence sends edge coefficients to vertex forcing.
The same finite-degree moment comparison handles the forcing and
the squared coefficients in the conditional covariance diagonal. -/
theorem incidence_rpow_mass_le (a : E → ℝ) (D r : ℝ) (hD : 1 ≤ D) (hr : 1 ≤ r)
    (degree : ∀ x, G.outDegree x + G.inDegree x ≤ D) :
    (∑ x, |G.incidence a x|^r) ≤ 2 * D^(r-1) * ∑ e, |a e|^r := by
  have hpos (x : I) : 0 ≤ G.incidence (fun e => |a e|^r) x := by
    rw [← G.sum_vertexIncidences]
    exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hpoint (x : I) : |G.incidence a x|^r ≤ D^(r-1) * G.incidence (fun e => |a e|^r) x := by
    have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (G.vertexIncidences x)
      (f := fun e : E × Bool => |a e.1|) hr (fun e _ => abs_nonneg _)
    rw [G.sum_vertexIncidences x (fun e => |a e|), G.sum_vertexIncidences x (fun e => |a e|^r),
      G.card_vertexIncidences] at h
    have ha : |G.incidence a x| ≤ G.incidence (fun e => |a e|) x := by
      rw [← G.sum_vertexIncidences x a, ← G.sum_vertexIncidences x (fun e => |a e|)]
      exact Finset.abs_sum_le_sum_abs _ _
    refine ((Real.rpow_le_rpow (abs_nonneg _) ha (by linarith)).trans h).trans ?_
    apply mul_le_mul_of_nonneg_right _ (hpos x)
    rw [← G.card_vertexIncidences]
    exact Real.rpow_le_rpow (by positivity) (by simpa only [G.card_vertexIncidences] using degree x) (by linarith)
  let b e := |a e|^r
  have hsum : (∑ x, G.incidence b x) ≤ 2 * ∑ e, b e := by
    have ho := G.sum_mul_outFlux (fun _ => 1) b
    have hi := G.sum_mul_inFlux (fun _ => 1) b
    have he (x : I ⊕ T) : zeroExtend (fun _ => (1 : ℝ)) x ≤ 1 := by cases x <;> simp
    have hle (x : I ⊕ T) (e : E) :
        zeroExtend (fun _ => (1 : ℝ)) x * b e ≤ b e := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (he x) (Real.rpow_nonneg (abs_nonneg _) _)
    simp only [one_mul] at ho hi
    simp only [incidence, Finset.sum_add_distrib, ho, hi, two_mul]
    apply add_le_add <;> exact Finset.sum_le_sum fun e _ => hle _ e
  calc
    _ ≤ ∑ x, D^(r-1) * G.incidence b x := Finset.sum_le_sum fun x _ => hpoint x
    _ ≤ D^(r-1) * (2 * ∑ e, b e) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by linarith) _)
    _ = _ := by ring

end LorentzMirror.Moments.DirectedNetwork
