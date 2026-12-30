import LorentzMirror.Escape.Retention.ClippedFlightPrefixCost
import LorentzMirror.Escape.Retention.PlaneProbeScheduleNormalize
import LorentzMirror.Escape.Retention.ProbePrefixBudget

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks PlaneProbeSchedule
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

private theorem freshScatter_transverse_sum (p : ℝ) (a : Port d) :
    (∑ b : Port d, if b.1 ≠ a.1 then freshScatter p a.opposite b else 0) =
      freshTransverseProb d p := by
  have he (b : Port d) :
      freshScatter p a.opposite b =
        (if b.1 ≠ a.1 then freshScatter p a.opposite b else 0) +
        (if b = a then 1-freshTransverseProb d p else 0) := by
    by_cases h : b = a
    · subst b
      simp [freshScatter_forward_eq_flight]
    · by_cases h' : b.1 ≠ a.1
      · simp [h,h']
      · simp [freshScatter_forward_eq_flight,h,h']
  have hs := freshScatter_row_sum p a.opposite
  conv at hs => lhs; arg 2; ext b; rw [he b]
  rw [Finset.sum_add_distrib] at hs
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hs
  linarith only [hs]

abbrev FlightChoice (d C : ℕ) := Fin C × Port d

/-- The original mass for a completed transverse choice at a
specified clock on the actual clipped straight continuation. -/
noncomputable def flightChoiceWeight {C : ℕ} (p : ℝ) (x : FlightVelocity width)
    (a : FlightChoice d C) : ℝ :=
  (report.flightTrace x a.1.val).elim 0 fun y =>
    if a.2.1 ≠ y.2.1 then
      (1-freshTransverseProb d p)^a.1.val * freshScatter p y.2.opposite a.2 else 0

/-- Next arrival following the selected transverse departure. -/
noncomputable def flightChoiceNext {C : ℕ} (x : FlightVelocity width)
    (a : FlightChoice d C) : Option (FlightVelocity width) :=
  (report.flightTrace x a.1.val).bind fun y =>
    (report.exteriorLinks.move (y.1,a.2)).map (fun z => (z.1,z.2.opposite))

theorem flightChoiceWeight_nonneg {C : ℕ} {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (x : FlightVelocity width) (a : FlightChoice d C) : 0 ≤ report.flightChoiceWeight p x a := by
  have ht := transverseProb_mem hd hp
  unfold flightChoiceWeight
  cases h : report.flightTrace x a.1.val with
  | none => exact le_rfl
  | some y =>
      simp only [Option.elim_some]
      split
      · exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (freshScatter_nonneg hp _ _)
      · exact le_rfl

theorem flightChoiceWeight_sum_le {C : ℕ} {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (x : FlightVelocity width) :
    (∑ a : FlightChoice d C, report.flightChoiceWeight p x a) ≤ 1 := by
  let t := freshTransverseProb d p
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := transverseProb_mem hd hp
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum (g := fun i : Fin C => geometricWeight t i.val) fun i _ => ?_).trans
    (geometricWeight_sum_le C ht)
  unfold flightChoiceWeight
  cases h : report.flightTrace x i.val with
  | none =>
      simp only [h,Option.elim_none,Finset.sum_const_zero]
      exact mul_nonneg ht.1 (pow_nonneg (sub_nonneg.mpr ht.2) _)
  | some y =>
      simp only [h,Option.elim_some]
      change (∑ b : Port d, if b.1 ≠ y.2.1 then
        (1-t)^i.val*freshScatter p y.2.opposite b else 0) ≤ _
      have factor (b : Port d) :
          (if b.1 ≠ y.2.1 then (1-t)^i.val*freshScatter p y.2.opposite b else 0) =
            (1-t)^i.val * (if b.1 ≠ y.2.1 then freshScatter p y.2.opposite b else 0) := by
        split <;> simp
      simp_rw [factor]
      rw [← Finset.mul_sum,freshScatter_transverse_sum]
      change _ ≤ geometricWeight t _
      unfold geometricWeight
      rw [mul_comm]

/-- The charged forbidden-turn cost is exactly the original
first-turn weights placed at candidate indices. -/
theorem forbiddenTurnCost_eq_choice_sum {C : ℕ} (p : ℝ) (listed : Finset (ProbeLine d))
    (x : FlightVelocity width) (i : Fin C) :
    report.forbiddenTurnCost p listed x i.val =
      ∑ b : Port d, (report.flightTrace x i.val).elim 0 fun y =>
        if ∃ ℓ ∈ listed, y.2.1 ≠ ℓ.axis ∧
          ℓ.Contains (clippedSite (lower y.1.1) (positive y.1.1) y.1.2)
        then report.flightChoiceWeight p x (i,b) else 0 := by
  cases h : report.flightTrace x i.val with
  | none => simp [forbiddenTurnCost,h]
  | some y =>
      unfold forbiddenTurnCost flightChoiceWeight
      simp only [h,Option.elim_some]
      by_cases he : ∃ ℓ ∈ listed, y.2.1 ≠ ℓ.axis ∧
        ℓ.Contains (clippedSite (lower y.1.1) (positive y.1.1) y.1.2)
      · simp only [he,ite_true]
        have factor (b : Port d) :
            (if b.1 ≠ y.2.1 then (1-freshTransverseProb d p)^i.val*freshScatter p y.2.opposite b else 0) =
              (1-freshTransverseProb d p)^i.val *
                (if b.1 ≠ y.2.1 then freshScatter p y.2.opposite b else 0) := by
          split <;> simp
        simp_rw [factor,← Finset.mul_sum,freshScatter_transverse_sum]
      · simp only [he,ite_false,Finset.sum_const_zero]

/-- Replay recorded flight choices in chronological order. -/
noncomputable def flightChoiceReplay {C : ℕ} (x : FlightVelocity width) :
    List (FlightChoice d C) → Option (FlightVelocity width)
  | [] => some x
  | a::h => (flightChoiceReplay x h).bind fun y => report.flightChoiceNext y a

noncomputable def adaptiveFlightKernel {C : ℕ} (p : ℝ) (x : FlightVelocity width)
    (h : List (FlightChoice d C)) (a : FlightChoice d C) : ℝ :=
  (report.flightChoiceReplay x h).elim 0 fun y => report.flightChoiceWeight p y a

noncomputable def adaptiveForbiddenCost {C : ℕ} (p : ℝ) (x : FlightVelocity width)
    (listed : List (FlightChoice d C) → Finset (ProbeLine d))
    (h : List (FlightChoice d C)) : ℝ :=
  (report.flightChoiceReplay x h).elim 0 fun y =>
    ∑ n : Fin C, report.forbiddenTurnCost p (listed h) y n.val

/-- Sum the actual first-turn costs through an adaptive sequence of
flights, allowing the finite candidate row list to depend on the
full earlier flight record. No conditional reweighting occurs. -/
theorem adaptiveForbiddenCost_prefix_sum_le {p : ℝ}
    (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (C F L : ℕ) (hwidth : ∀ j i, C ≤ width j i) (x : FlightVelocity width)
    (listed : List (FlightChoice d C) → Finset (ProbeLine d))
    (hlist : ∀ h, (listed h).card ≤ L) :
    (∑ n ∈ Finset.range F, probePayoff (report.adaptiveFlightKernel p x)
      (report.adaptiveForbiddenCost p x listed) n []) ≤
      (F : ℝ)*(2*(L : ℝ)*freshTransverseProb d p) := by
  let t := freshTransverseProb d p
  have ht : 0 ≤ t := (transverseProb_mem hd hp).1
  let K := report.adaptiveFlightKernel (C := C) p x
  let cost := report.adaptiveForbiddenCost p x listed
  let bound := 2*(L : ℝ)*t
  have hbound : 0 ≤ bound := mul_nonneg (by positivity) ht
  have hK (h) (a) : 0 ≤ K h a := by
    unfold K adaptiveFlightKernel
    cases report.flightChoiceReplay x h
    · exact le_rfl
    · exact report.flightChoiceWeight_nonneg hd hp _ a
  have hmass (h) : (∑ a, K h a) ≤ 1 := by
    unfold K adaptiveFlightKernel
    cases he : report.flightChoiceReplay x h with
    | none => simp
    | some y => exact report.flightChoiceWeight_sum_le hd hp y
  have hcost (h) : cost h ≤ bound := by
    unfold cost adaptiveForbiddenCost
    cases hh : report.flightChoiceReplay x h with
    | none => exact hbound
    | some y =>
        obtain ⟨i,hi⟩ := velocity_eq_flightState y
        rw [← hi]
        refine (report.forbiddenTurnCost_sum_le p hd hp (listed h) C hwidth _ _ _ _ i).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hlist h) (by norm_num)) ht
  have hpay (n : ℕ) (h) : probePayoff K cost n h ≤ bound := by
    induction n generalizing h with
    | zero => exact hcost h
    | succ n ih =>
        unfold probePayoff
        refine (Finset.sum_le_sum (g := fun a => K h a*bound) fun a _ =>
          mul_le_mul_of_nonneg_left (ih (a::h)) (hK h a)).trans ?_
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right (hmass h) hbound).trans_eq (one_mul _)
  change (∑ n ∈ Finset.range F, probePayoff K cost n []) ≤ _
  refine (Finset.sum_le_sum fun n _ => hpay n []).trans_eq ?_
  simp [bound,t,nsmul_eq_mul]

end LorentzMirror.Retention.ClippedUnionExterior
