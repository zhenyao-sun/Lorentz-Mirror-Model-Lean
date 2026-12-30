import LorentzMirror.Escape.Retention.ClippedFlightExclusions
import LorentzMirror.Escape.Retention.PlaneProbeScheduleMixture

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

abbrev FlightVelocity (width : I → Fin d → ℕ) := (Σ j, ClippedGrid (width j)) × Port d

/-- The actual hypothetical straight continuation up to the turning
decision, including a possible change of box and velocity at a link. -/
noncomputable def flightTrace (x : FlightVelocity width) (n : ℕ) : Option (FlightVelocity width) :=
  (fun a => a.bind report.straightNext)^[n] (some x)

/-- Mass of a first transverse decision after exactly n straight
decisions, charged only at live states whose transverse row list
contains the current position. This pays all transverse choices
at a candidate site, so it also bounds a restricted departure test. -/
noncomputable def forbiddenTurnCost (p : ℝ) (listed : Finset (ProbeLine d))
    (x : FlightVelocity width) (n : ℕ) : ℝ :=
  (report.flightTrace x n).elim 0 fun a =>
    if ∃ ℓ ∈ listed, a.2.1 ≠ ℓ.axis ∧
      ℓ.Contains (clippedSite (lower a.1.1) (positive a.1.1) a.1.2)
    then (1-freshTransverseProb d p)^n * freshTransverseProb d p else 0

private theorem rowFirstTurn_cost_le (p : ℝ) (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (listed : Finset (ProbeLine d)) (start : FlightVelocity width)
    (j : I) (i : Fin d) (x : ClippedGrid (width j)) (sign : Bool) (offset k Q : ℕ)
    (hQ : k+Q ≤ width j i)
    (hrow : ∀ a : Fin Q,
      report.flightTrace start (offset+a.val) =
        some (flightState j i x sign ⟨k+a.val,by omega⟩)) :
    (∑ a : Fin Q, report.forbiddenTurnCost p listed start (offset+a.val)) ≤
      (listed.card : ℝ)*freshTransverseProb d p := by
  let arrive : Fin Q ↪ Site d :=
    (show Fin Q ↪ Fin (width j i) from
      ⟨fun a => ⟨k+a.val,by omega⟩,fun a b he => Fin.ext (by
        have hh := congrArg Fin.val he
        change k+a.val = k+b.val at hh
        omega)⟩).trans (flightPositions lower positive j i x sign le_rfl)
  let line : ProbeLine d := ⟨i,clippedSite (lower j) (positive j) x⟩
  let pass (a : Fin Q) := ∃ ℓ ∈ listed, line.axis ≠ ℓ.axis ∧ ℓ.Contains (arrive a)
  have hline (a : Fin Q) : line.Contains (arrive a) :=
    flightPositions_on_row lower positive j i x sign le_rfl _
  have ht := PlaneProbeSchedule.transverseProb_mem hd hp
  have hweight (a : Fin Q) : report.forbiddenTurnCost p listed start (offset+a.val) ≤
      if pass a then freshTransverseProb d p else 0 := by
    unfold forbiddenTurnCost
    rw [hrow a]
    simp only [Option.elim_some]
    have hcond : (∃ ℓ ∈ listed, (flightState j i x sign ⟨k+a.val,by omega⟩).2.1 ≠ ℓ.axis ∧
        ℓ.Contains (clippedSite
          (lower (flightState j i x sign ⟨k+a.val,by omega⟩).1.1)
          (positive (flightState j i x sign ⟨k+a.val,by omega⟩).1.1)
          (flightState j i x sign ⟨k+a.val,by omega⟩).1.2)) ↔ pass a := Iff.rfl
    by_cases h : pass a
    · rw [ite_eq_left h,ite_eq_left (hcond.mpr h)]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (sub_nonneg.mpr ht.2)
        (by linarith [ht.1])) ht.1).trans_eq (one_mul _)
    · rw [ite_eq_right h,ite_eq_right (fun hh => h (hcond.mp hh))]
  refine (Finset.sum_le_sum fun a _ => hweight a).trans ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast probeFragment_forbidden_count line arrive hline listed)
    ht.1

private theorem trace_hop (x : FlightVelocity width) (n : ℕ) (hn : report.flightTrace x n = none)
    (m : ℕ) : report.flightTrace x (n+m) = none := by
  unfold flightTrace at *
  rw [Nat.add_comm,Function.iterate_add_apply,hn]
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',ih]; rfl

/-- A fresh flight truncated before a full destination-row traversal
pays at most two transverse forbidden-row contributions. Both
fragments follow the actual exterior continuation. -/
theorem forbiddenTurnCost_sum_le (p : ℝ) (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (listed : Finset (ProbeLine d)) (C : ℕ) (hwidth : ∀ j i, C ≤ width j i)
    (j : I) (i : Fin d) (x : ClippedGrid (width j)) (sign : Bool) (k : Fin (width j i)) :
    (∑ n : Fin C, report.forbiddenTurnCost p listed (flightState j i x sign k) n.val) ≤
      2*(listed.card : ℝ)*freshTransverseProb d p := by
  let start := flightState j i x sign k
  let steps := width j i-k.val
  have hpos : 0 < steps := Nat.sub_pos_of_lt k.isLt
  have ht := (PlaneProbeSchedule.transverseProb_mem hd hp).1
  have hc : 0 ≤ (listed.card : ℝ)*freshTransverseProb d p := mul_nonneg (by positivity) ht
  have hbefore (s : ℕ) (hs : s < steps) :
      report.flightTrace start s = some (flightState j i x sign ⟨k.val+s,by omega⟩) :=
    report.straightNext_iterate_from_flightState j i x sign k s (by omega)
  by_cases hC : C ≤ steps
  · have H := report.rowFirstTurn_cost_le p hd hp listed start j i x sign 0 k.val C (by omega)
      (fun a => by simpa only [zero_add] using hbefore a.val (by omega))
    change _ ≤ 2*(listed.card : ℝ)*freshTransverseProb d p
    simp only [zero_add] at H
    linarith only [H,hc]
  · let left := C-steps
    have hsum : steps+left = C := by omega
    let last : Fin (width j i) := ⟨k.val+steps-1,by omega⟩
    have hclock : report.flightTrace start steps =
        (report.link (flightState j i x sign last)).map (fun y => (y.1,y.2.opposite)) := by
      have he : steps = (steps-1)+1 := by omega
      conv_lhs => rw [he]
      unfold flightTrace
      rw [Function.iterate_succ_apply']
      change (report.flightTrace start (steps-1)).bind report.straightNext = _
      rw [hbefore (steps-1) (by omega)]
      have hlast : last.val+1 = width j i := by
        change k.val+steps-1+1 = width j i
        omega
      have hidx : (⟨k.val+(steps-1),by omega⟩ : Fin (width j i)) = last := by
        apply Fin.ext
        change k.val+(steps-1) = k.val+steps-1
        omega
      rw [hidx]
      simpa only [Option.bind_some] using report.straightNext_at_flight_end j i x sign last hlast
    have hsplit :
        (∑ n : Fin C, report.forbiddenTurnCost p listed start n.val) =
        (∑ n : Fin steps, report.forbiddenTurnCost p listed start n.val) +
          ∑ n : Fin left, report.forbiddenTurnCost p listed start (steps+n.val) := by
      let e := (finSumFinEquiv : Fin steps ⊕ Fin left ≃ Fin (steps+left)).trans (finCongr hsum)
      rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
      rfl
    rw [hsplit]
    have hfirst := report.rowFirstTurn_cost_le p hd hp listed start j i x sign 0 k.val steps
      (by omega) (fun a => by simpa only [zero_add] using hbefore a.val a.isLt)
    have hlast : (∑ a : Fin left, report.forbiddenTurnCost p listed start (steps+a.val)) ≤
        (listed.card : ℝ)*freshTransverseProb d p := by
      cases he : report.link (flightState j i x sign last) with
      | none =>
          have hn : report.flightTrace start steps = none := by simp [hclock,he]
          have hf (a : Fin left) : report.forbiddenTurnCost p listed start (steps+a.val) = 0 := by
            rw [forbiddenTurnCost,report.trace_hop start steps hn a.val]
            rfl
          simpa only [hf,Finset.sum_const_zero] using hc
      | some y =>
          rcases y with ⟨⟨j',x'⟩,⟨i',s'⟩⟩
          have hs : report.flightTrace start steps = some (⟨j',x'⟩,(i',!s')) := by
            simp [hclock,he,Port.opposite]
          have hleft : left ≤ width j' i' := (Nat.sub_le _ _).trans (hwidth j' i')
          refine report.rowFirstTurn_cost_le p hd hp listed start j' i' x' (!s') steps 0 left
            (by omega) fun a => ?_
          have hn : a.val < width j' i' := a.isLt.trans_le hleft
          unfold flightTrace at hs ⊢
          rw [Nat.add_comm,Function.iterate_add_apply,hs,report.exteriorArrival_starts_flight he]
          simpa only [zero_add] using report.straightNext_iterate_flightState j' i' x' (!s') (by omega) a.val hn
    simp only [zero_add] at hfirst
    linarith only [hfirst,hlast]

end LorentzMirror.Retention.ClippedUnionExterior
