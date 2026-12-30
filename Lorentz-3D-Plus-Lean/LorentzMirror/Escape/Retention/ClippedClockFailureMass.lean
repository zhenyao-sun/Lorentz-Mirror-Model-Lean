import LorentzMirror.Escape.Retention.ClippedProtectedStop

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- A straight run of positive length fits within the observed
decision word, so its starting index is included in the clock sum. -/
private theorem wordStraightRun_start_lt (L : ExteriorLinks I d) (s C : ℕ)
    (hC : 0 < C) (w : List (Port d)) (x : I × Port d)
    (h : L.wordStraightRun s C w x) : s < w.length := by
  cases C with
  | zero => omega
  | succ C =>
      induction w generalizing s x with
      | nil =>
          cases s <;> simp [wordStraightRun] at h
      | cons b w ih =>
          cases s with
          | zero => simp
          | succ s =>
              cases hm : L.move (x.1,b) with
              | none => simp [wordStraightRun,hm] at h
              | some y =>
                  simp only [wordStraightRun,hm,Option.elim_some] at h
                  exact Nat.succ_lt_succ (ih _ _ h)

private theorem wordPayoff_some_long_le {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (C n : ℕ) (hC : 0 < C) (x : FlightVelocity width) :
    (∑ w : ProbeWords d n, if ∃ s, report.exteriorLinks.wordStraightRun s C w.ports x then
      report.exteriorLinks.wordPayoff p (fun _ => 1) w.ports x else 0) ≤
      (n : ℝ)*(1-freshTransverseProb d p)^C := by
  let cost (w : ProbeWords d n) (s : ℕ) :=
    if report.exteriorLinks.wordStraightRun s C w.ports x then
      report.exteriorLinks.wordPayoff p (fun _ => 1) w.ports x else 0
  have hnon (w : ProbeWords d n) (s : ℕ) : 0 ≤ cost w s := by
    unfold cost
    split
    · exact report.exteriorLinks.wordPayoff_nonneg hp _ (fun _ => zero_le_one) w.ports x
    · exact le_rfl
  calc
    _ ≤ ∑ w : ProbeWords d n, ∑ s ∈ Finset.range n, cost w s := by
      apply Finset.sum_le_sum
      intro w _
      split
      · rename_i hs
        obtain ⟨s,hs⟩ := hs
        have hm : s ∈ Finset.range n := by
          have hn := wordStraightRun_start_lt report.exteriorLinks s C hC w.ports x hs
          exact Finset.mem_range.mpr (by simpa using hn)
        exact (show report.exteriorLinks.wordPayoff p (fun _ => 1) w.ports x = cost w s by simp [cost,hs]).le.trans
          (Finset.single_le_sum (fun s _ => hnon w s) hm)
      · exact Finset.sum_nonneg fun s _ => hnon w s
    _ = ∑ s ∈ Finset.range n, ∑ w : ProbeWords d n, cost w s := Finset.sum_comm
    _ ≤ ∑ _ ∈ Finset.range n, (1-freshTransverseProb d p)^C :=
      Finset.sum_le_sum fun s _ => report.exteriorLinks.wordStraightRun_mass_le hd hp s C n x
    _ = _ := by simp [nsmul_eq_mul]

/-- Under any more restrictive stop gate, positive live decisions
which already violate either physical clock cutoff cost at most
the original fresh turn and straight-run tails. -/
theorem comparisonClockFailure_prefix_cost_le
    (physical : (Σ j, ClippedGrid (width j)) → Site d)
    {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (C F M : ℕ) (hC : 0 < C) (x : FlightVelocity width)
    (stop : List (Port d) → Prop) :
    let start := some (x.1,x.2.opposite)
    let P := physicalProbeFreshKernel report.exteriorLinks physical p start
    let K := probeSafeKernel P stop
    let reward h := if (physicalProbeReplay report.exteriorLinks physical start h).2 ≠ none ∧
      (F+1 ≤ report.exteriorLinks.wordTurnCount h.reverse x ∨
        ∃ s, report.exteriorLinks.wordStraightRun s C h.reverse x) then (1 : ℝ) else 0
    (∑ j ∈ Finset.range M, probePayoff K reward j []) ≤
      (M : ℝ)*(Real.exp (freshTransverseProb d p*(M : ℝ))/(2 : ℝ)^(F+1) +
        (M : ℝ)*(1-freshTransverseProb d p)^C) := by
  intro start P K reward
  have hP := physicalProbeFreshKernel_nonneg report.exteriorLinks physical hp start
  have hK (h : List (Port d)) (b : Port d) : 0 ≤ K h b := by
    unfold K probeSafeKernel
    split
    · exact le_rfl
    · exact hP _ _
  have hmono (h : List (Port d)) (b : Port d) : K h b ≤ P h b := by
    unfold K probeSafeKernel
    split
    · exact hP _ _
    · rfl
  have hr (h : List (Port d)) : 0 ≤ reward h := by unfold reward; split <;> norm_num
  have hdead (h : List (Port d)) (he : (physicalProbeReplay report.exteriorLinks physical start h).2 = none) :
      reward h = 0 := by simp [reward,he]
  let clock := Real.exp (freshTransverseProb d p*(M : ℝ))/(2 : ℝ)^(F+1) +
        (M : ℝ)*(1-freshTransverseProb d p)^C
  calc
    _ ≤ ∑ j ∈ Finset.range M, probePayoff P reward j [] :=
      Finset.sum_le_sum fun j _ => probePayoff_mono_nonnegative hK hmono hr j []
    _ ≤ ∑ _ ∈ Finset.range M, clock := by
      apply Finset.sum_le_sum
      intro j hj
      rw [report.comparisonFreshPayoff_eq_live_words physical p x reward j hdead]
      have hsplit :
          (∑ w : ProbeWords d j, report.exteriorLinks.wordPayoff p (fun _ => 1) w.ports x *
            reward w.ports.reverse) ≤
            (∑ w : ProbeWords d j, if F+1 ≤ report.exteriorLinks.wordTurnCount w.ports x then
              report.exteriorLinks.wordPayoff p (fun _ => 1) w.ports x else 0) +
            (∑ w : ProbeWords d j, if ∃ s, report.exteriorLinks.wordStraightRun s C w.ports x then
              report.exteriorLinks.wordPayoff p (fun _ => 1) w.ports x else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro w _
        have hnon := report.exteriorLinks.wordPayoff_nonneg hp (fun _ => 1) (fun _ => zero_le_one) w.ports x
        by_cases ht : F+1 ≤ report.exteriorLinks.wordTurnCount w.ports x <;>
          by_cases hs : ∃ s, report.exteriorLinks.wordStraightRun s C w.ports x <;>
          simp [reward,List.reverse_reverse,ht,hs] <;> split <;> linarith
      have hj' : (j : ℝ) ≤ M := by exact_mod_cast (Finset.mem_range.mp hj).le
      refine hsplit.trans (add_le_add ?_ ?_)
      · refine (report.exteriorLinks.wordPayoff_excessive_turns_le hd hp (F+1) j x).trans ?_
        have ht := (PlaneProbeSchedule.transverseProb_mem hd hp).1
        exact div_le_div_of_nonneg_right (Real.exp_monotone (mul_le_mul_of_nonneg_left hj' ht)) (by positivity)
      · exact (report.wordPayoff_some_long_le hd hp C j hC x).trans
          (mul_le_mul_of_nonneg_right hj' (pow_nonneg
            (sub_nonneg.mpr (PlaneProbeSchedule.transverseProb_mem hd hp).2) C))
    _ = _ := by simp [clock,nsmul_eq_mul,mul_add]

end LorentzMirror.Retention.ClippedUnionExterior
