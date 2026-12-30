import LorentzMirror.Escape.Retention.PlaneProbeScheduleClock
import LorentzMirror.Escape.Retention.PlaneProbeScheduleNormalize

namespace LorentzMirror.Retention.PlaneProbeSchedule

open ExteriorLinks PlaneProbeSeed
open scoped Classical BigOperators

variable {d k N R B : ℕ}

/-- The deterministic-clock observation from a uniform elementary plane. -/
def endpointSite (axis : Fin k ⊕ Bool ≃ Fin d) (initial : Port d)
    (relabel : Port d → Port d) (offset : Site d) (x : Fin B × Fin B)
    (s : PlaneProbeSchedule d N R) : Site d :=
  offset + probePlaneFrame axis ((x.1.val : ℤ),(x.2.val : ℤ),0) +
    ((s.render initial).map fun b => (relabel b).displacement).sum

noncomputable def atomTerm (p : ℝ) (axis : Fin k ⊕ Bool ≃ Fin d) (initial : Port d)
    (relabel : Port d → Port d) (offset target : Site d) (x : Fin B × Fin B)
    (s : PlaneProbeSchedule d N R) : ℝ :=
  if s.valid (desiredAxes axis) ∧ endpointSite axis initial relabel offset x s = target
  then (1/(B : ℝ)^2) * s.weight p initial else 0

set_option maxHeartbeats 500000 in
private theorem atomClass_le {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Ioc 0 1)
    (axis : Fin k ⊕ Bool ≃ Fin d) (initial : Port d)
    (relabel : Port d → Port d) (hr : ∀ b, (relabel b).1 = b.1)
    (offset target : Site d) (first : Fin (R+1)) (depart : Fin N → Port d)
    (next : Port d) (pad : ProbeWords d R) :
    let t := freshTransverseProb d p
    (∑ len : Fin N → Fin (R+1), ∑ x : Fin B × Fin B,
      atomTerm p axis initial relabel offset target x
        (first,depart,len,next,pad)) ≤
      directionTailWeight p initial depart next pad * geometricWeight t first.val *
        ((1/(B : ℝ)^2)*t^k) := by
  classical
  intro t
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := transverseProb_mem hd ⟨hp.1.le,hp.2⟩
  have ht' : t ∈ Set.Ioc 0 1 := ⟨transverseProb_pos hd hp.1,ht.2⟩
  have hq := sub_nonneg.mpr ht.2
  let c := directionTailWeight p initial depart next pad * geometricWeight t first.val
  have hc : 0 ≤ c :=
    mul_nonneg (directionTailWeight_nonneg hd ⟨hp.1.le,hp.2⟩ _ _ _ _)
      (mul_nonneg ht.1 (pow_nonneg hq _))
  let bound := (1/(B : ℝ)^2)*t^k
  have hb : 0 ≤ bound := mul_nonneg (by positivity) (pow_nonneg ht.1 _)
  by_cases cover : (directionHistory depart).hasAllAxes (desiredAxes axis)
  · let e := classOrder axis depart cover
    let part := lengthPartition e (R+1)
    let P := fun u : Fin (N-(k+1)) → Fin (R+1) =>
      ClockPlan.fromPhysical axis e (fun i => relabel (depart i))
        (fun j => (u j).val+1) ((next::pad.ports).map relabel)
    let fixed := offset + first.val • (relabel initial).displacement
    let dest := probePlaneCoordinates axis (target - fixed)
    let geom := fun u : Fin (N-(k+1)) → Fin (R+1) =>
      ∏ j, geometricWeight t (u j).val
    have hgeom (u : Fin (N-(k+1)) → Fin (R+1)) : 0 ≤ geom u :=
      Finset.prod_nonneg fun _ _ => mul_nonneg ht.1 (pow_nonneg hq _)
    let term := fun u (z : PlaneProbeSeed k B (R+1)) =>
      if endpoint (P u).normalSign (P u).tangentSign ((P u).otherAt (R-first.val)) z = dest
      then (1/(B : ℝ)^2)*t^(k+1)*(1-t)^z.extraLength else 0
    have hterm (u) (z : PlaneProbeSeed k B (R+1)) :
        atomTerm p axis initial relabel offset target z.1
          (first,depart,part (z.2,u),next,pad) ≤ c * geom u * term u z := by
      let s : PlaneProbeSchedule d N R := (first,depart,part (z.2,u),next,pad)
      change atomTerm p axis initial relabel offset target z.1 s ≤ _
      by_cases h : s.valid (desiredAxes axis) ∧ endpointSite axis initial relabel offset z.1 s = target
      · have hclock := h.1.1
        have he := render_endpoint_class axis initial relabel hr depart cover first next pad z u hclock
        have hloc : fixed + probePlaneFrame axis
            (endpoint (P u).normalSign (P u).tangentSign ((P u).otherAt (R-first.val)) z) =
              target := by
          simpa only [fixed,endpointSite,add_assoc] using
            (congrArg (offset + ·) he.symm).trans (by simpa only [endpointSite,add_assoc] using h.2)
        have hl :
            endpoint (P u).normalSign (P u).tangentSign ((P u).otherAt (R-first.val)) z =
              dest := by
          apply probePlaneFrame_injective axis
          rw [show probePlaneFrame axis dest = target - fixed from probePlaneFrame_coordinates axis _]
          apply eq_sub_of_add_eq
          simpa only [add_comm] using hloc
        rw [atomTerm,if_pos h,weight_eq_product]
        change _ ≤ c * geom u * (if _ then _ else _)
        rw [if_pos hl]
        have hprod := lengthPartition_product e (R+1) (z.2,u) t
        change (1/(B : ℝ)^2) * (c * (∏ i, geometricWeight t (part (z.2,u) i).val)) ≤ _
        simp only [geometricWeight] at ⊢
        rw [hprod]
        change (1/(B : ℝ)^2) * (c * (t^(k+1)*(1-t)^z.extraLength * geom u)) ≤ _
        exact le_of_eq (by ring)
      · rw [atomTerm,if_neg h]
        exact mul_nonneg (mul_nonneg hc (hgeom u))
          (by
            unfold term
            split
            · exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht.1 _)) (pow_nonneg hq _)
            · exact le_rfl)
    have hm (u) : (∑ z, term u z) ≤ bound := by
      unfold term
      rw [← Finset.sum_filter]
      exact endpoint_mass_le _ _ _ dest Finset.univ t ht'
    have hsum (u) : (∑ z : PlaneProbeSeed k B (R+1),
        atomTerm p axis initial relabel offset target z.1
          (first,depart,part (z.2,u),next,pad)) ≤ c * geom u * bound := by
      refine (Finset.sum_le_sum fun z _ => hterm u z).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hm u) (mul_nonneg hc (hgeom u))
    rw [← Equiv.sum_comp part,Fintype.sum_prod_type,Finset.sum_comm]
    have hs :
        (∑ u : Fin (N-(k+1)) → Fin (R+1), ∑ v : (Fin k → Fin (R+1)) × Fin (R+1),
          ∑ x : Fin B × Fin B, atomTerm p axis initial relabel offset target x
            (first,depart,part (v,u),next,pad)) =
        ∑ u : Fin (N-(k+1)) → Fin (R+1), ∑ z : PlaneProbeSeed k B (R+1),
          atomTerm p axis initial relabel offset target z.1
            (first,depart,part (z.2,u),next,pad) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      simp only [PlaneProbeSeed,Fintype.sum_prod_type]
    rw [hs]
    refine (Finset.sum_le_sum fun u _ => hsum u).trans ?_
    change _ ≤ c * bound
    simp only [mul_assoc,← Finset.mul_sum,← Finset.sum_mul]
    have hg := geometricWeight_product_sum_le (J := Fin (N-(k+1))) (R+1) ht
    change (∑ u, geom u) ≤ 1 at hg
    have hgb : (∑ u, geom u) * bound ≤ bound := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hg hb
    exact mul_le_mul_of_nonneg_left hgb hc
  · have hz (len : Fin N → Fin (R+1)) (x : Fin B × Fin B) :
        atomTerm p axis initial relabel offset target x (first,depart,len,next,pad) = 0 := by
      unfold atomTerm
      apply if_neg
      exact fun h => cover h.1.2
    simp_rw [hz,Finset.sum_const_zero]
    exact mul_nonneg hc hb

set_option maxHeartbeats 450000 in
/-- The full weighted mixture of all valid padded schedules has the
same atom cap as each selected clock class. No conditional normalization
or maximum over possible schedules is used. -/
theorem scheduleAtom_le {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Ioc 0 1)
    (axis : Fin k ⊕ Bool ≃ Fin d) (initial : Port d)
    (relabel : Port d → Port d) (hr : ∀ b, (relabel b).1 = b.1)
    (offset target : Site d) :
    (∑ s : PlaneProbeSchedule d N R, ∑ x : Fin B × Fin B,
      atomTerm p axis initial relabel offset target x s) ≤
      (1/(B : ℝ)^2)*(freshTransverseProb d p)^k := by
  let t := freshTransverseProb d p
  let bound := (1/(B : ℝ)^2)*t^k
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := transverseProb_mem hd ⟨hp.1.le,hp.2⟩
  have hb : 0 ≤ bound := mul_nonneg (by positivity) (pow_nonneg ht.1 _)
  let term := fun (first : Fin (R+1)) (depart : Fin N → Port d)
      (len : Fin N → Fin (R+1)) (next : Port d) (pad : ProbeWords d R) =>
    ∑ x : Fin B × Fin B, atomTerm p axis initial relabel offset target x
      (first,depart,len,next,pad)
  have he :
      (∑ s : PlaneProbeSchedule d N R, ∑ x : Fin B × Fin B,
        atomTerm p axis initial relabel offset target x s) =
      ∑ first, ∑ depart, ∑ len, ∑ next, ∑ pad, term first depart len next pad := by
    simp only [PlaneProbeSchedule,Fintype.sum_prod_type,term]
  rw [he]
  have horder (first : Fin (R+1)) (depart : Fin N → Port d) :
      (∑ len, ∑ next, ∑ pad, term first depart len next pad) =
      ∑ next, ∑ pad, ∑ len, term first depart len next pad := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro next _
    exact Finset.sum_comm
  simp_rw [horder]
  unfold term
  refine (Finset.sum_le_sum fun first _ => Finset.sum_le_sum fun depart _ =>
    Finset.sum_le_sum fun next _ => Finset.sum_le_sum fun pad _ =>
      atomClass_le hd hp axis initial relabel hr offset target first depart next pad).trans ?_
  change (∑ first : Fin (R+1), ∑ depart : Fin N → Port d, ∑ next : Port d,
    ∑ pad : ProbeWords d R, directionTailWeight p initial depart next pad *
      geometricWeight t first.val * bound) ≤ bound
  simp only [mul_assoc,← Finset.sum_mul,directionTailWeight_sum hd,one_mul]
  exact (mul_le_mul_of_nonneg_right (geometricWeight_sum_le _ ht) hb).trans_eq (one_mul _)

end LorentzMirror.Retention.PlaneProbeSchedule
