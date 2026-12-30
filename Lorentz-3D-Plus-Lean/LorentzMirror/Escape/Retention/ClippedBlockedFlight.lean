import LorentzMirror.Escape.Retention.ClippedFlightRowStock

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Mass of a completed transverse choice whose proposed short
continuation meets the retired row list, including after a link. -/
noncomputable def blockedFlightChoiceCost {C : ℕ} (p : ℝ) (cap : ℕ)
    (retired : Finset (ClippedProbeRow (d := d) width))
    (start : FlightVelocity width) (a : FlightChoice d C) : ℝ :=
  (report.flightTrace start a.1.val).elim 0 fun y =>
    if ((report.flightRowStock cap (y.1,a.2)) ∩ retired).Nonempty
    then report.flightChoiceWeight p start a else 0

/-- Bound the actual blocked turn, including the possibility that
only its hypothetical second fragment would reuse a retired row. -/
theorem blockedFlightChoiceCost_sum_le (p : ℝ) (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (C cap : ℕ) (hC : ∀ j i, C ≤ width j i) (hcap : ∀ j i, cap ≤ width j i)
    (reverseLink : ∀ a b, report.link a = some b → report.link b = some a)
    (retired : Finset (ClippedProbeRow (d := d) width))
    (start : FlightVelocity width) :
    (∑ a : FlightChoice d C, report.blockedFlightChoiceCost p cap retired start a) ≤
      6*(retired.card : ℝ)*freshTransverseProb d p := by
  rw [Fintype.sum_prod_type (α₁ := Fin C) (α₂ := Port d)]
  refine (Finset.sum_le_sum (g := fun n : Fin C =>
    report.forbiddenTurnCost p (report.rowNeighborPhysicalLines retired) start n.val) fun n _ => ?_).trans
    (report.forbiddenTurnCost_neighbor_rows_le hd hp retired C hC start)
  rw [report.forbiddenTurnCost_eq_choice_sum p _ start n]
  refine Finset.sum_le_sum fun b _ => ?_
  cases ht : report.flightTrace start n.val with
  | none => simp [blockedFlightChoiceCost,ht]
  | some y =>
      simp only [blockedFlightChoiceCost,ht,Option.elim_some]
      by_cases hblock : ((report.flightRowStock cap (y.1,b)) ∩ retired).Nonempty
      · rw [ite_eq_left hblock]
        by_cases hb : y.2.1 ≠ b.1
        · have hh := report.blockedFlight_hazard cap hcap reverseLink retired (y.1,b) y.2 hb hblock
          rw [ite_eq_left hh]
        · simp [flightChoiceWeight,ht,Ne.symm,show b.1 = y.2.1 from (not_ne_iff.mp hb).symm]
      · rw [ite_eq_right hblock]
        split
        · exact report.flightChoiceWeight_nonneg hd hp _ _
        · rfl

/-- All blocked turn costs over the exact adaptive flight kernel.
The retired stock is recomputed from the earlier physical flight
record, and no conditioning on surviving a choice enters the sum. -/
theorem adaptiveBlockedFlightCost_prefix_sum_le {p : ℝ}
    (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (C cap F L : ℕ) (hC : ∀ j i, C ≤ width j i) (hcap : ∀ j i, cap ≤ width j i)
    (reverseLink : ∀ a b, report.link a = some b → report.link b = some a)
    (x : FlightVelocity width)
    (retired : List (FlightChoice d C) → Finset (ClippedProbeRow (d := d) width))
    (hlist : ∀ h, (retired h).card ≤ L) :
    (∑ n ∈ Finset.range F, probePayoff (report.adaptiveFlightKernel p x)
      (fun h => (report.flightChoiceReplay x h).elim 0 fun y =>
        ∑ a : FlightChoice d C, report.blockedFlightChoiceCost p cap (retired h) y a) n []) ≤
      (F : ℝ)*(6*(L : ℝ)*freshTransverseProb d p) := by
  let K := report.adaptiveFlightKernel (C := C) p x
  let cost (h : List (FlightChoice d C)) := (report.flightChoiceReplay x h).elim 0 fun y =>
    ∑ a : FlightChoice d C, report.blockedFlightChoiceCost p cap (retired h) y a
  let bound := 6*(L : ℝ)*freshTransverseProb d p
  have ht := (PlaneProbeSchedule.transverseProb_mem hd hp).1
  have hbound : 0 ≤ bound := mul_nonneg (by positivity) ht
  have hK (h a) : 0 ≤ K h a := by
    unfold K adaptiveFlightKernel
    cases report.flightChoiceReplay x h
    · exact le_rfl
    · exact report.flightChoiceWeight_nonneg hd hp _ a
  have hmass (h) : (∑ a, K h a) ≤ 1 := by
    unfold K adaptiveFlightKernel
    cases report.flightChoiceReplay x h with
    | none => simp
    | some y => exact report.flightChoiceWeight_sum_le hd hp y
  have hcost (h) : cost h ≤ bound := by
    unfold cost
    cases report.flightChoiceReplay x h with
    | none => exact hbound
    | some y =>
        refine (report.blockedFlightChoiceCost_sum_le p hd hp C cap hC hcap reverseLink (retired h) y).trans ?_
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
  simp [bound,nsmul_eq_mul]

end LorentzMirror.Retention.ClippedUnionExterior
