import LorentzMirror.Moments.HeatHighMoment
import LorentzMirror.Moments.WalkMartingale

namespace LorentzMirror.Moments.DirectedNetwork
open scoped Classical BigOperators

variable {I T E : Type*} [Fintype I] [Fintype E]
  (G : DirectedNetwork I T E)

private theorem outMean_rpow_flux_le (hs : G.ReachesSink) (a : E → ℝ) (r : ℝ)
    (hr : 1 ≤ r) (x : I) :
    |G.outMean a x|^r * G.outDegree x ≤ G.outFlux (fun e => |a e|^r) x := by
  let S := Finset.univ.filter fun e => G.tail e = .inl x
  have hflux (f : E → ℝ) : (∑ e ∈ S, f e) = G.outFlux f x := by
    simp [S, Finset.sum_filter, outFlux]
  have hd : G.outDegree x = S.card := by
    rw [outDegree, ← hflux, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hp := G.positive_outDegree hs x
  have h := Real.rpow_sum_le_const_mul_sum_rpow S a hr
  rw [← hd] at h
  have hf : |G.outFlux a x| ≤ ∑ e ∈ S, |a e| := by
    rw [← hflux]
    exact Finset.abs_sum_le_sum_abs _ _
  have hpow := (Real.rpow_le_rpow (abs_nonneg _) hf (show 0 ≤ r by linarith)).trans h
  unfold outMean
  rw [abs_div, abs_of_pos hp, Real.div_rpow (abs_nonneg _) hp.le,
    show |G.outFlux a x|^r / (G.outDegree x)^r * G.outDegree x =
      |G.outFlux a x|^r / (G.outDegree x)^(r-1) by
      rw [Real.rpow_sub hp, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hp r).ne'], ← hflux (fun e => |a e|^r)]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).2
  simpa only [mul_comm] using hpow

private theorem outMean_rpow_edge_le (hs : G.ReachesSink) (a : E → ℝ) (r : ℝ) (hr : 1 ≤ r) :
    (∑ e, |zeroExtend (G.outMean a) (G.tail e)|^r) ≤ ∑ e, |a e|^r := by
  let v x := |G.outMean a x|^r
  have hz (t : I ⊕ T) : |zeroExtend (G.outMean a) t|^r = zeroExtend v t := by
    cases t <;> simp [v,Real.zero_rpow (show r ≠ 0 by linarith)]
  simp_rw [hz]
  have h₁ := G.sum_mul_outFlux v (fun _ => 1)
  simp only [mul_one] at h₁
  rw [← h₁]
  calc
    _ ≤ ∑ x, G.outFlux (fun e => |a e|^r) x :=
      Finset.sum_le_sum fun x _ => G.outMean_rpow_flux_le hs a r hr x
    _ = ∑ e, zeroExtend (fun _ : I => (1 : ℝ)) (G.tail e) * |a e|^r := by
      simpa only [one_mul] using G.sum_mul_outFlux (fun _ => 1) (fun e => |a e|^r)
    _ ≤ _ := Finset.sum_le_sum fun e _ => by
      have ht : zeroExtend (fun _ : I => (1 : ℝ)) (G.tail e) ≤ 1 := by
        cases G.tail e <;> simp
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg (abs_nonneg _) _)

/-- Centering adds no new edge moment assumption. The outgoing mean is
contractive on the departing incidences, including a zero value at terminal tails. -/
theorem outgoingCenter_rpow_le (hs : G.ReachesSink) (a : E → ℝ) (y : I → ℝ)
    (r : ℝ) (hr : 1 ≤ r) :
    (∑ e, |G.outgoingCenter a y e|^r) ≤
      ((2 : ℝ)^(r-1))^2 * 2 *
        ((∑ e, |a e|^r) + ∑ e, |G.gradient (zeroExtend y) e|^r) := by
  let b e := a e + G.gradient (zeroExtend y) e
  let K := (2 : ℝ)^(r-1)
  have hK : 0 ≤ K := by positivity
  have hb : (∑ e, |b e|^r) ≤ K * ((∑ e, |a e|^r) + ∑ e, |G.gradient (zeroExtend y) e|^r) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    simpa [b, K, sub_neg_eq_add, abs_neg] using
      abs_sub_rpow_le (a e) (-G.gradient (zeroExtend y) e) r hr
  calc
    _ ≤ ∑ e, K * (|b e|^r + |zeroExtend (G.outMean b) (G.tail e)|^r) := by
      exact Finset.sum_le_sum fun e _ => abs_sub_rpow_le _ _ r hr
    _ ≤ K * ((∑ e, |b e|^r) + ∑ e, |b e|^r) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (G.outMean_rpow_edge_le hs b r hr)) hK
    _ ≤ _ := by
      change K * (_ + _) ≤ K^2 * 2 * _
      convert mul_le_mul_of_nonneg_left (add_le_add hb hb) hK using 1 <;> ring

/-- The same displacement and grounded gradient powers control centering
for the opposite walk direction. -/
theorem reverse_outgoingCenter_rpow_le (hs : G.reverseNetwork.ReachesSink)
    (a : E → ℝ) (y : I → ℝ) (r : ℝ) (hr : 1 ≤ r) :
    (∑ e, |G.reverseNetwork.outgoingCenter a y e|^r) ≤
      ((2 : ℝ)^(r-1))^2 * 2 *
        ((∑ e, |a e|^r) + ∑ e, |G.gradient (zeroExtend y) e|^r) := by
  have h := G.reverseNetwork.outgoingCenter_rpow_le hs a y r hr
  have hgrad (e : E) : G.reverseNetwork.gradient (zeroExtend y) e =
      -G.gradient (zeroExtend y) e := by
    rw [gradient, gradient, reverseNetwork]
    exact (neg_sub _ _).symm
  simpa only [hgrad, abs_neg] using h

end LorentzMirror.Moments.DirectedNetwork
