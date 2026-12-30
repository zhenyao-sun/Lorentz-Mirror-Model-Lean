import LorentzMirror.Moments.ReportEdgeBudget
import LorentzMirror.Moments.AnnealedCompletedEndpoint

namespace LorentzMirror.Moments.PositiveMomentReport
open MeasureTheory Retention Homogenization DirectedNetwork
open scoped Classical BigOperators unitInterval

noncomputable section
variable {d : ℕ} (sites : Finset (Site d)) (p : ℝ) (rate : I)
  (selectCore : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
    BoxBits (sampleVolume sites c) → Finset (Site d))

/-- Reindex exactly the weighted completed payoff used to recover the
original endpoint moment. -/
theorem walkAverage_eq_positiveReportSum (n : ℕ) :
    retainedReportWalkAverage sites p rate selectCore n =
      ∑ z : PositiveMomentReport sites p selectCore, z.mass rate * ∑ j : Fin d,
        ∑ q : z.graph.CompleteSourceTape n, z.graph.sourceTapeWeight q.val *
          z.graph.completedEndpointPower (41/20) (z.coord j) q.val := by
  rw [sum_mass_mul]
  unfold retainedReportWalkAverage
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  by_cases hb : momentReportLaw sites p c (momentReportFibre sites selectCore c b) ≠ 0
  · simp only [momentReportWalkPayoff, dite_eq_left hb]
    rfl
  · simp only [momentReportWalkPayoff, dite_eq_right hb, Finset.sum_const_zero]

/-- Once the three physical normalized estimates are available, this
is the exact annealed completed-walk bound at exponent (41/20). -/
theorem walkAverage_le_of_normalized_graph_moments {A Y U : ℝ} (hv : 0 < sites.card)
    (hr : 0 < (rate : ℝ))
    (hU : (∑ z : PositiveMomentReport sites p selectCore,
      z.normalizedMass rate * ∑ x, z.onesPotential x) ≤ U / (rate : ℝ))
    (hA : ∀ j : Fin d, (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
      ∑ e, |z.displacement j e|^(17/8 : ℝ)) ≤ A)
    (hY : ∀ j : Fin d, (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
      ∑ e, |z.graph.gradient (zeroExtend (z.correction j)) e|^(17/8 : ℝ)) ≤ Y)
    (n : ℕ) :
    let K := ((2 : ℝ)^((82/39 : ℝ)-1))^2 * 2 * ((4 * d + A) + (4 * d + Y))
    let D := 4 * (d : ℝ) + 4 * (d : ℝ)^2 * U
    let C := (d : ℝ) * (2 : ℝ)^((41/20 : ℝ)-1) *
      ((4 * d + K) + traversalConstant * D^(1/40 : ℝ) * K^(39/40 : ℝ))
    retainedReportWalkAverage sites p rate selectCore n ≤
      C * sites.card * (rate : ℝ)^(-(1/40) : ℝ) := by
  intro K D C
  let Z := PositiveMomentReport sites p selectCore
  let G (z : Z) := z.graph
  let R (z : Z) := z.graph.reverseNetwork
  let m (z : Z) := z.normalizedMass rate
  let C₀ := (2 : ℝ)^((41/20 : ℝ)-1) *
    ((4 * d + K) + traversalConstant * D^(1/40 : ℝ) * K^(39/40 : ℝ))
  let Q := C₀ * (rate : ℝ)^(-(1/40) : ℝ)
  have hw (j : Fin d) :
      (∑ z : Z, m z * ∑ q : z.graph.CompleteSourceTape n, z.graph.sourceTapeWeight q.val *
        z.graph.completedEndpointPower (41/20) (z.coord j) q.val) ≤ Q := by
    have hc := normalized_arrow_count_le (p := p) (selectCore := selectCore) rate
    obtain ⟨hfDur,hrDur⟩ := normalized_duration_le (p := p) (selectCore := selectCore) rate hv hr hU n
    obtain ⟨hfEdge,hrEdge⟩ := normalized_centered_edge_powers_le (sites := sites)
      (p := p) (selectCore := selectCore) rate j (hA j) (hY j)
    have hf := annealedCenteredBudget_le_rate_of_edgeBudget G
      (fun z => z.graph.reachesSink_of_balanced z.balanced z.ground)
      (fun z => z.displacement j) (fun z => z.correction j) n m (fun z => z.normalizedMass_nonneg rate)
      hr rate.property.2 hc hfDur hfEdge
    have hb := annealedCenteredBudget_le_rate_of_edgeBudget R
      (fun z => z.graph.incomingWalk_reachesSink z.balanced z.ground)
      (fun z => z.displacement j) (fun z => z.correction j) n m (fun z => z.normalizedMass_nonneg rate)
      hr rate.property.2 hc hrDur hrEdge
    have h := annealed_completedEndpointMoment_le G (fun z => z.ground) (fun z => z.balanced)
      (fun z => z.coord j) (fun z => z.correction j) (fun z => z.grounded_correction j)
      n m (fun z => z.normalizedMass_nonneg rate)
    refine h.trans ?_
    change (annealedCenteredBudget G (fun z => z.displacement j) _ _ _ +
      annealedCenteredBudget R (fun z => z.displacement j) _ _ _) / 2 ≤ Q
    change annealedCenteredBudget G (fun z => z.displacement j) _ _ _ ≤ Q at hf
    change annealedCenteredBudget R (fun z => z.displacement j) _ _ _ ≤ Q at hb
    exact (div_le_div_of_nonneg_right (add_le_add hf hb) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (by ring)
  rw [walkAverage_eq_positiveReportSum]
  let f (z : Z) (j : Fin d) := ∑ q : z.graph.CompleteSourceTape n, z.graph.sourceTapeWeight q.val *
    z.graph.completedEndpointPower (41/20) (z.coord j) q.val
  change (∑ z : Z, z.mass rate * ∑ j, f z j) ≤ C * sites.card * (rate : ℝ)^(-(1/40) : ℝ)
  have hv' : (sites.card : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hmass (z : Z) : z.mass rate = (sites.card : ℝ) * m z := by
    simp [m,normalizedMass,mul_div_assoc',hv']
  have hbound : (∑ j : Fin d, ∑ z : Z, m z * f z j) ≤ d * Q := by
    simpa using (Finset.sum_le_sum (fun j _ => hw j) :
      (∑ j : Fin d, ∑ z : Z, m z * f z j) ≤ ∑ _ : Fin d, Q)
  simp_rw [hmass, mul_assoc]
  rw [← Finset.mul_sum]
  have he (z : Z) : m z * (∑ j, f z j) = ∑ j, m z * f z j := by
    rw [Finset.mul_sum]
  simp_rw [he]
  rw [Finset.sum_comm]
  exact (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)).trans_eq (by
    dsimp [C,Q,C₀]
    ring)

end
end LorentzMirror.Moments.PositiveMomentReport
