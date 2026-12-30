import LorentzMirror.Escape.Retention.PlaneProbeLateCharges
import LorentzMirror.Escape.Retention.PlaneProbeSelectedContinuation

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks PlaneProbeSchedule
open scoped Classical BigOperators Matrix

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

theorem forward_mass_pairing (p : ℝ) (n : ℕ)
    (mass reward : UnionVelocity width → ℝ) :
    (∑ x, mass x * (report.exteriorLinks.forwardApply p)^[n] reward x) =
      ∑ y, (propagateMass (report.exteriorLinks.forwardMatrix p))^[n] mass y * reward y := by
  have hstep (m f : UnionVelocity width → ℝ) :
      (∑ x, m x * report.exteriorLinks.forwardApply p f x) =
        ∑ y, propagateMass (report.exteriorLinks.forwardMatrix p) m y * f y := by
    rw [← report.exteriorLinks.forwardMatrix_mulVec]
    unfold propagateMass Matrix.mulVec dotProduct
    simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm
  induction n generalizing mass with
  | zero => rfl
  | succ n ih =>
      conv_lhs => rw [Function.iterate_succ_apply']
      conv_rhs => rw [Function.iterate_succ_apply]
      rw [hstep,ih]

/-- Original normalized uniform-box mass of the actual successful
early words followed by a late physical state test. The fixed
selection is made only once. -/
noncomputable def selectedBoxWeightedPayoff {B k : ℕ} (p : ℝ) (desired : Fin (k+1) ↪ Fin d)
    (N R s : ℕ) (start : I → Fin B × Fin B → UnionVelocity width)
    (reward : UnionVelocity width → ℝ) : ℝ :=
  ∑ j, (1/(Fintype.card I : ℝ)) * ∑ x, (1/(B : ℝ)^2) *
    ∑ u : ProbeWords d R, ∑ v : ProbeWords d s,
      if selectedProbeWord (start j x).2 u.ports N desired then
        report.exteriorLinks.wordPayoff p reward (u.ports++v.ports) (start j x) else 0

theorem selectedBoxWeightedPayoff_eq_propagate {B k : ℕ} (p : ℝ) (desired : Fin (k+1) ↪ Fin d)
    (N R s : ℕ) (start : I → Fin B × Fin B → UnionVelocity width)
    (reward : UnionVelocity width → ℝ) :
    report.selectedBoxWeightedPayoff p desired N R s start reward =
      ∑ y, (propagateMass (report.exteriorLinks.forwardMatrix p))^[s]
        (report.selectedBoxMass p desired N R start) y * reward y := by
  rw [← report.forward_mass_pairing]
  let f := (report.exteriorLinks.forwardApply p)^[s] reward
  unfold selectedBoxWeightedPayoff selectedBoxMass
  simp_rw [report.selectedArrivalMass_continue]
  change
    (∑ j, (1/(Fintype.card I : ℝ)) * ∑ x, (1/(B : ℝ)^2) *
      ∑ y, report.selectedArrivalMass p desired N R (start j x) y * f y) =
      ∑ y, (∑ j, (1/(Fintype.card I : ℝ)) * ∑ x, (1/(B : ℝ)^2) *
        report.selectedArrivalMass p desired N R (start j x) y) * f y
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  conv_rhs => rw [Finset.sum_comm (s := (Finset.univ : Finset (UnionVelocity width)))
    (t := (Finset.univ : Finset I))]
  apply Finset.sum_congr rfl
  intro j hj
  exact Finset.sum_comm

/-- Site hit during the continuation, evaluated in actual labeled
arrival coordinates. -/
noncomputable def selectedOldSiteReward (old : Finset (Σ j, ClippedGrid (width j)))
    (x : UnionVelocity width) : ℝ := if x.1 ∈ old then 1 else 0

/-- Pay the actual transverse departure at the candidate return
pivot, retaining only live following decisions. -/
noncomputable def selectedPivotDepartureReward (p : ℝ) (x : UnionVelocity width) : ℝ :=
  if report.transversePivot x.1 then ∑ b : Port d,
    if b.1 ≠ x.2.1 ∧ report.exteriorLinks.move (x.1,b) ≠ none then
      freshScatter p x.2.opposite b else 0 else 0

theorem selectedPivotDepartureReward_le {p : ℝ}
    (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1) (x : UnionVelocity width) :
    report.selectedPivotDepartureReward p x ≤ if report.transversePivot x.1 then p else 0 := by
  by_cases hx : report.transversePivot x.1
  · simp only [selectedPivotDepartureReward,hx,ite_true]
    let S := Finset.univ.erase x.2
    have hs (b : Port d) : (if b.1 ≠ x.2.1 ∧ report.exteriorLinks.move (x.1,b) ≠ none then
        freshScatter p x.2.opposite b else 0) ≤ if b ∈ S then freshScatter p x.2.opposite b else 0 := by
      by_cases hb : b = x.2
      · subst b
        simp [S]
      · simp only [S,Finset.mem_erase,Finset.mem_univ,and_true,hb,ne_eq,not_false_eq_true,ite_true]
        split
        · exact le_rfl
        · exact freshScatter_nonneg hp _ _
    refine (Finset.sum_le_sum fun b _ => hs b).trans ?_
    rw [← Finset.sum_filter]
    have hfilter : (Finset.univ.filter fun b => b ∈ S) = S := by ext; simp
    rw [hfilter]
    have hS := Finset.sum_erase_add (Finset.univ : Finset (Port d))
      (freshScatter p x.2.opposite) (Finset.mem_univ x.2)
    change (∑ a ∈ S, freshScatter p x.2.opposite a) + _ = _ at hS
    rw [freshScatter_row_sum,freshScatter_forward_eq_flight,ite_eq_left rfl] at hS
    linarith only [hS,freshTransverseProb_le_density hd hp.1]
  · simp [selectedPivotDepartureReward,hx]


/-- The pivot test is the exact sum of original one-decision
word masses at its source, with no probability conditional on
the proposed live hop. -/
theorem selectedPivotDepartureReward_eq_word_sum (p : ℝ) (x : UnionVelocity width) :
    report.selectedPivotDepartureReward p x =
      ∑ b : Port d, if report.transversePivot x.1 ∧ b.1 ≠ x.2.1 then
        report.exteriorLinks.wordPayoff p (fun _ => 1) [b] x else 0 := by
  by_cases hx : report.transversePivot x.1
  · simp only [selectedPivotDepartureReward,hx,ite_true,true_and]
    apply Finset.sum_congr rfl
    intro b _
    by_cases ht : b.1 ≠ x.2.1
    · cases hm : report.exteriorLinks.move (x.1,b) <;> simp [ht,hm,wordPayoff]
    · simp [ht]
  · simp [selectedPivotDepartureReward,hx]

/-- The normalized selected word law pays all late disclosed-site
hits and earlier pivot turn sources with the actual atom bound. -/
theorem selectedBoxWeighted_late_faults_le [Nonempty I] {B k N R : ℕ}
    (origin : I → Site d) (hRB : R ≤ B)
    (hface : ∀ {a y : UnionVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Ioc 0 1) (hBp : 1 ≤ (B : ℝ)*p)
    (axis : Fin k ⊕ Bool ≃ Fin d) (initial : I → Port d) (offset : I → Site d)
    (start : I → Fin B × Fin B → UnionVelocity width)
    (hstart : ∀ j x, (start j x).1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (hsite : ∀ j x, unionPhysicalSite (lower := lower) (positive := positive) (start j x).1 =
      offset j + probePlaneFrame axis ((x.1.val : ℤ),(x.2.val : ℤ),0))
    (hport : ∀ j x, (start j x).2 = initial j)
    (old : Finset (Σ j, ClippedGrid (width j))) (T W : ℕ) (hW : ∀ j i, width j i ≤ W) :
    let cap := p^(k+2)/(Fintype.card I : ℝ)
    (∑ n ∈ Finset.range T, report.selectedBoxWeightedPayoff p (desiredAxes axis) N R n start
      (selectedOldSiteReward old)) +
    (∑ n ∈ Finset.range T, report.selectedBoxWeightedPayoff p (desiredAxes axis) N R n start
      (report.selectedPivotDepartureReward p)) ≤
      (T : ℝ)*(old.card : ℝ)*(2*d : ℝ)*cap +
      p*((T : ℝ)*((Fintype.card I*(2*d)*W^(d-1) : ℕ) : ℝ)*(2*d : ℝ)*cap) := by
  intro cap
  let mass := report.selectedBoxMass p (desiredAxes axis) N R start
  let m (n : ℕ) := (propagateMass (report.exteriorLinks.forwardMatrix p))^[n] mass
  have hm (n : ℕ) (a : UnionVelocity width) : 0 ≤ m n a := by
    induction n generalizing a with
    | zero => exact report.selectedBoxMass_nonneg ⟨hp.1.le,hp.2⟩ _ _ _ _ _
    | succ n ih =>
        unfold m
        rw [Function.iterate_succ_apply']
        exact Finset.sum_nonneg fun x _ =>
          mul_nonneg (ih x) (report.exteriorLinks.kernel_nonneg ⟨hp.1.le,hp.2⟩ _ _)
  have hold (n : ℕ) :
      report.selectedBoxWeightedPayoff p (desiredAxes axis) N R n start (selectedOldSiteReward old) =
        ∑ x ∈ old, ∑ v : Port d, m n (x,v) := by
    rw [report.selectedBoxWeightedPayoff_eq_propagate,Fintype.sum_prod_type]
    change (∑ x, ∑ v : Port d, m n (x,v)*selectedOldSiteReward old (x,v)) = _
    have es : Finset.univ.filter (fun x => x ∈ old) = old := by ext; simp
    conv_rhs => rw [← es,Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ old <;> simp [selectedOldSiteReward,hx]
  have hpivot (n : ℕ) :
      report.selectedBoxWeightedPayoff p (desiredAxes axis) N R n start (report.selectedPivotDepartureReward p) ≤
        p*(∑ x ∈ Finset.univ.filter report.transversePivot, ∑ v : Port d, m n (x,v)) := by
    rw [report.selectedBoxWeightedPayoff_eq_propagate,Fintype.sum_prod_type]
    change (∑ x, ∑ v : Port d, m n (x,v)*report.selectedPivotDepartureReward p (x,v)) ≤ _
    rw [Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.mul_sum]
    by_cases hx : report.transversePivot x
    · rw [ite_eq_left hx]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [mul_comm p]
      exact mul_le_mul_of_nonneg_left (by simpa [hx] using
        report.selectedPivotDepartureReward_le hd ⟨hp.1.le,hp.2⟩ (x,v)) (hm _ _)
    · rw [ite_eq_right hx]
      simp [selectedPivotDepartureReward,hx]
  simp_rw [hold]
  refine (add_le_add le_rfl (Finset.sum_le_sum fun n _ => hpivot n)).trans ?_
  rw [← Finset.mul_sum]
  exact report.selectedBoxMass_late_charges_le (N := N) origin hRB hface hd hp hBp axis initial
    offset start hstart hsite hport old T W hW

end LorentzMirror.Retention.ClippedUnionExterior
