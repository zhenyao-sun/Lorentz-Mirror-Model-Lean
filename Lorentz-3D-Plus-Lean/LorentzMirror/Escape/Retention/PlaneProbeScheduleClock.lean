import LorentzMirror.Escape.Retention.PlaneProbeScheduleMixture
import Mathlib.Logic.Equiv.Fin.Basic

namespace LorentzMirror.Retention.PlaneProbeSchedule

open PlaneProbeSeed
open scoped Classical BigOperators

variable {d N R k : ℕ}

/-- The desired slots are the normal axes and the first tangential axis. -/
def desiredAxes (axis : Fin k ⊕ Bool ≃ Fin d) : Fin (k+1) ↪ Fin d where
  toFun i := axis ((finSumFinEquiv (m := k) (n := 1)).symm i |>.map id (fun _ => true))
  inj' i j h := by
    have hh := axis.injective h
    apply (finSumFinEquiv (m := k) (n := 1)).symm.injective
    rcases hi : (finSumFinEquiv (m := k) (n := 1)).symm i with a | a <;>
      rcases hj : (finSumFinEquiv (m := k) (n := 1)).symm j with b | b
    · simpa [hi,hj] using hh
    · simp [hi,hj] at hh
    · simp [hi,hj] at hh
    · exact congrArg Sum.inr (Subsingleton.elim a b)

@[simp] theorem desiredAxes_normal (axis : Fin k ⊕ Bool ≃ Fin d) (i : Fin k) :
    desiredAxes axis ((finSumFinEquiv (m := k) (n := 1)) (.inl i)) = axis (.inl i) := by
  change axis (Sum.map id (fun _ => true)
    (finSumFinEquiv.symm (finSumFinEquiv (.inl i) : Fin (k+1)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem desiredAxes_tangent (axis : Fin k ⊕ Bool ≃ Fin d) :
    desiredAxes axis ((finSumFinEquiv (m := k) (n := 1)) (.inr 0)) = axis (.inr true) := by
  change axis (Sum.map id (fun _ => true)
    ((finSumFinEquiv (m := k) (n := 1)).symm
      ((finSumFinEquiv (m := k) (n := 1)) (.inr 0)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Freeze only the ordered direction word before choosing slots. -/
def directionHistory (dirs : Fin N → Port d) : ProbeTurnPrefix d N :=
  ⟨0,dirs,fun _ => 0⟩

noncomputable def classOrder (axis : Fin k ⊕ Bool ≃ Fin d) (depart : Fin N → Port d)
    (cover : (directionHistory depart).hasAllAxes (desiredAxes axis)) :
    Fin N ≃ Fin k ⊕ (Unit ⊕ Fin (N-(k+1))) := by
  let H := directionHistory depart
  let e := H.flightIndexPartition (desiredAxes axis) cover
  let q := Fintype.equivFin {j : Fin N // j ∉ Set.range (H.selectedFlight (desiredAxes axis) cover)}
  let cardEq := H.unselected_flight_card (desiredAxes axis) cover
  exact e.trans (((Equiv.sumCongr (finSumFinEquiv (m := k) (n := 1)).symm
    (q.trans (finCongr cardEq))).trans (Equiv.sumAssoc _ _ _)).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr finOneEquiv (Equiv.refl _))))

theorem classOrder_normal (axis : Fin k ⊕ Bool ≃ Fin d) (depart : Fin N → Port d)
    (cover : (directionHistory depart).hasAllAxes (desiredAxes axis)) (i : Fin k) :
    (depart ((classOrder axis depart cover).symm (.inl i))).1 = axis (.inl i) := by
  have h := (directionHistory depart).selectedFlight_axis (desiredAxes axis) cover
    ((finSumFinEquiv (m := k) (n := 1)) (.inl i))
  change (depart ((directionHistory depart).flightIndexPartition (desiredAxes axis) cover |>.symm
    (.inl ((finSumFinEquiv (m := k) (n := 1)) (.inl i))))).1 = _
  rw [ProbeTurnPrefix.flightIndexPartition_selected]
  exact h.trans (desiredAxes_normal axis i)

theorem classOrder_tangent (axis : Fin k ⊕ Bool ≃ Fin d) (depart : Fin N → Port d)
    (cover : (directionHistory depart).hasAllAxes (desiredAxes axis)) :
    (depart ((classOrder axis depart cover).symm (.inr (.inl ())))).1 = axis (.inr true) := by
  have h := (directionHistory depart).selectedFlight_axis (desiredAxes axis) cover
    ((finSumFinEquiv (m := k) (n := 1)) (.inr 0))
  change (depart ((directionHistory depart).flightIndexPartition (desiredAxes axis) cover |>.symm
    (.inl ((finSumFinEquiv (m := k) (n := 1)) (.inr (finOneEquiv.symm ())))))).1 = _
  have he : finOneEquiv.symm () = 0 := Subsingleton.elim _ _
  rw [he,ProbeTurnPrefix.flightIndexPartition_selected]
  exact h.trans (desiredAxes_tangent axis)

/-- Product coordinates for the length cube after fixing directions. -/
noncomputable def lengthPartition {Q : Type*} (e : Fin N ≃ Fin k ⊕ (Unit ⊕ Q))
    (M : ℕ) : ((Fin k → Fin M) × Fin M) × (Q → Fin M) ≃ (Fin N → Fin M) where
  toFun z i :=
    match e i with
    | .inl j => z.1.1 j
    | .inr (.inl _) => z.1.2
    | .inr (.inr j) => z.2 j
  invFun f := ((fun i => f (e.symm (.inl i)), f (e.symm (.inr (.inl ())))),
    fun i => f (e.symm (.inr (.inr i))))
  left_inv z := by
    rcases z with ⟨⟨n,t⟩,u⟩
    simp
  right_inv f := by
    funext i
    cases hi : e i with
    | inl a => simpa [hi] using congrArg f (by simpa using congrArg e.symm hi.symm)
    | inr a =>
      cases a with
      | inl a =>
        cases a
        simpa [hi] using congrArg f (by simpa using congrArg e.symm hi.symm)
      | inr a => simpa [hi] using congrArg f (by simpa using congrArg e.symm hi.symm)

theorem lengthPartition_product {Q : Type*} [Fintype Q]
    (e : Fin N ≃ Fin k ⊕ (Unit ⊕ Q)) (M : ℕ)
    (z : ((Fin k → Fin M) × Fin M) × (Q → Fin M)) (t : ℝ) :
    (∏ i, t*(1-t)^((lengthPartition e M z i).val)) =
      (t^(k+1)*(1-t)^((∑ i, (z.1.1 i).val) + (z.1.2.val))) *
        ∏ j, t*(1-t)^(z.2 j).val := by
  rw [← Equiv.prod_comp e.symm]
  simp [lengthPartition,Fintype.prod_sum_type,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,pow_succ,pow_add]
  ring

/-- A schedule's observation is the clock-plan endpoint for its
selected tuple, with the initial straight displacement added.
All unselected lengths and the padded continuation are fixed in
this class. -/
theorem render_endpoint_class {B : ℕ}
    (axis : Fin k ⊕ Bool ≃ Fin d) (initial : Port d)
    (relabel : Port d → Port d) (hr : ∀ b, (relabel b).1 = b.1)
    (depart : Fin N → Port d)
    (cover : (directionHistory depart).hasAllAxes (desiredAxes axis))
    (first : Fin (R+1)) (next : Port d) (pad : ProbeWords d R)
    (z : PlaneProbeSeed k B (R+1)) (u : Fin (N-(k+1)) → Fin (R+1))
    (hclock : (PlaneProbeSchedule.history (d := d) (N := N) (R := R)
      (first,depart,lengthPartition (classOrder axis depart cover) (R+1) (z.2,u),
        next,pad)).timeThroughFollowingTurn ≤ R) :
    let e := classOrder axis depart cover
    let P := ClockPlan.fromPhysical axis e (fun i => relabel (depart i))
      (fun j => (u j).val+1) ((next::pad.ports).map relabel)
    let s : PlaneProbeSchedule d N R := (first,depart,lengthPartition e (R+1) (z.2,u),next,pad)
    probePlaneFrame axis ((z.1.1.val : ℤ),(z.1.2.val : ℤ),0) +
        ((s.render initial).map fun b => (relabel b).displacement).sum =
      first.val • (relabel initial).displacement +
        probePlaneFrame axis (endpoint P.normalSign P.tangentSign (P.otherAt (R-first.val)) z) := by
  intro e P s
  have hlen (i : Fin N) : (s.2.2.1 i).val+1 = P.lengthAt z i := by
    change (lengthPartition e (R+1) (z.2,u) i).val+1 = _
    cases he : e i with
    | inl a => simp [P,ClockPlan.fromPhysical,ClockPlan.lengthAt,lengthPartition,he]
    | inr a => cases a with
      | inl a => cases a; simp [P,ClockPlan.fromPhysical,ClockPlan.lengthAt,lengthPartition,he]
      | inr a => simp [P,ClockPlan.fromPhysical,ClockPlan.lengthAt,lengthPartition,he]
  have ht := s.prefix_length initial
  change s.history.timeThroughFollowingTurn ≤ R at hclock
  have hfirst : first.val ≤ R := by
    change first.val + (∑ i, ((s.2.2.1 i).val+1)) + 1 ≤ R at hclock
    omega
  have hf : P.fixedTime+z.extraLength ≤ R-first.val := by
    have hP := P.prefix_length z
    have hh : (P.flightPrefix z).length = ∑ i, ((s.2.2.1 i).val+1) := by
      rw [ClockPlan.flightPrefix,List.length_flatten,List.map_ofFn,List.sum_ofFn]
      simp [hlen]
    change first.val+(∑ i, ((s.2.2.1 i).val+1))+1 ≤ R at hclock
    rw [← hP,hh]
    omega
  have hrender : (s.render initial).map relabel = List.replicate first.val (relabel initial) ++
      P.physicalWord (fun i => relabel (depart i)) ((next::pad.ports).map relabel) z (R-first.val) := by
    unfold render schedulePrefix ClockPlan.physicalWord
    simp only [List.append_assoc]
    rw [List.take_append,List.take_of_length_le (by simpa [s] using hfirst)]
    simp only [List.map_append,List.map_take,List.map_replicate,List.length_replicate,
      List.singleton_append,List.flatMap_def,List.map_flatten,List.map_ofFn,
      Function.comp_def,ProbeFlight.word]
    congr 3
    congr 1
    congr 1
    funext i
    simp only [List.map_cons,List.map_replicate,← List.replicate_succ,hlen i]; rfl
  have hword := ClockPlan.fromPhysical_word_displacement axis e (fun i => relabel (depart i))
    (fun j => (u j).val+1) ((next::pad.ports).map relabel)
    (fun i => (hr _).trans (classOrder_normal axis depart cover i))
    ((hr _).trans (classOrder_tangent axis depart cover)) z (R-first.val)
  change (P.physicalWord (fun i => relabel (depart i)) ((next::pad.ports).map relabel)
      z (R-first.val)).map Port.displacement =
        ((P.flightPrefix z ++ P.tail).take (R-first.val)).map (probePlaneFrame axis) at hword
  change probePlaneFrame axis _ + ((s.render initial).map (Port.displacement ∘ relabel)).sum = _
  rw [← List.map_map,hrender,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
    hword,← map_list_sum]
  rw [← add_assoc,add_comm (probePlaneFrame axis _),add_assoc,← map_add,P.endpoint_at_clock _ _ hf]

end LorentzMirror.Retention.PlaneProbeSchedule
