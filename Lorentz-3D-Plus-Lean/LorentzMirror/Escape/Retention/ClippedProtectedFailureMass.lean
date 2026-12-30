import LorentzMirror.Escape.Retention.ClippedClockFailureMass

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

private theorem prefixMass_mono {A : Type*} [Fintype A] {K P : List A → A → ℝ}
    (hK : ∀ h a, 0 ≤ K h a) (hKP : ∀ h a, K h a ≤ P h a) (h w : List A) :
    probePrefixMass K h w ≤ probePrefixMass P h w := by
  have hP (h a) := (hK h a).trans (hKP h a)
  induction w generalizing h with
  | nil => exact le_rfl
  | cons a w ih =>
      exact mul_le_mul (hKP h a) (ih _) (probePrefixMass_nonneg K hK _ _) (hP h a)

private theorem probePayoff_add_reward {A : Type*} [Fintype A]
    (K : List A → A → ℝ) (r s : List A → ℝ) (n : ℕ) (h : List A) :
    probePayoff K (fun h => r h+s h) n h = probePayoff K r n h+probePayoff K s n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp [probePayoff,ih,mul_add,Finset.sum_add_distrib]

/-- The actual protected-record rejection costs the sum of the two
clock tails and the uniquely charged earlier physical row failures.
The first-unsafe gate can simultaneously stop on other classes. -/
theorem comparisonProtectedReject_prefix_cost_le
    {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (C F M : ℕ) (hC0 : 0 < C) (hC : ∀ j i, C+1 ≤ width j i)
    (hrev : ∀ a b, report.link a = some b → report.link b = some a)
    (x : FlightVelocity width)
    (rows : Finset (ClippedProbeRow (d := d) width))
    (sites : Finset (Σ j, ClippedGrid (width j)))
    (hinit : Disjoint (report.flightRowStock C x) (rows ∪ markedCanonicalRows sites))
    (stop : List (Port d) → Prop)
    (hstop : ∀ h, report.clippedPaidRowFault C F x rows sites h → stop h) :
    let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
    let start := some (x.1,x.2.opposite)
    let P := physicalProbeFreshKernel report.exteriorLinks physical p start
    let K := probeSafeKernel P stop
    (∑ j ∈ Finset.range M, probePayoff K (fun h =>
      @ite ℝ (report.protectedProbeReject C F x rows sites h) (Classical.propDecidable _) 1 0) j []) ≤
      (M : ℝ)*(Real.exp (freshTransverseProb d p*(M : ℝ))/(2 : ℝ)^(F+1) +
        (M : ℝ)*(1-freshTransverseProb d p)^C) +
      (F : ℝ)*(6*((((rows ∪ markedCanonicalRows sites).card)+(F+1)*(d+2) : ℕ) : ℝ)*
        freshTransverseProb d p) := by
  intro physical start P K
  let reject (h : List (Port d)) := if report.protectedProbeReject C F x rows sites h then (1 : ℝ) else 0
  let clock (h : List (Port d)) := if (physicalProbeReplay report.exteriorLinks physical start h).2 ≠ none ∧
      (F+1 ≤ report.exteriorLinks.wordTurnCount h.reverse x ∨
        ∃ s, report.exteriorLinks.wordStraightRun s C h.reverse x) then (1 : ℝ) else 0
  let row (h : List (Port d)) := if report.clippedPaidRowFault C F x rows sites h then (1 : ℝ) else 0
  have hnon (h : List (Port d)) (a : Port d) : 0 ≤ K h a := by
    unfold K probeSafeKernel
    split
    · exact le_rfl
    · exact physicalProbeFreshKernel_nonneg report.exteriorLinks physical hp start h a
  have hKP (h : List (Port d)) (a : Port d) : K h a ≤ P h a := by
    unfold K probeSafeKernel
    split
    · exact physicalProbeFreshKernel_nonneg report.exteriorLinks physical hp start h a
    · rfl
  have hclock := report.comparisonClockFailure_prefix_cost_le physical hd hp C F M hC0 x stop
  have hrow := report.comparisonFirstStop_paid_row_le hd hp C F M hC hrev x rows sites hinit stop hstop
  have hpay (j : ℕ) : probePayoff K reject j [] ≤ probePayoff K clock j []+probePayoff K row j [] := by
    rw [← probePayoff_add_reward]
    simp only [probePayoff_eq_prefix_mass_sum,List.append_nil]
    apply Finset.sum_le_sum
    intro w _
    have hmass := probePrefixMass_nonneg K hnon [] w.ports
    by_cases hpos : 0 < probePrefixMass K [] w.ports
    · apply mul_le_mul_of_nonneg_left _ hmass
      by_cases hbad : report.protectedProbeReject C F x rows sites w.ports.reverse
      · have hkeep := hbad
        obtain ⟨y,hy,_⟩ := hkeep
        rw [List.reverse_reverse] at hy
        have hfresh : 0 < probePrefixMass P [] w.ports :=
          hpos.trans_le (prefixMass_mono hnon hKP [] w.ports)
        rw [report.comparisonFreshPrefixMass_of_live physical p start [] _ x y rfl hy] at hfresh
        have hcases := report.protectedProbeReject_clock_or_row C F x rows sites w.ports.reverse
          (by simpa using hfresh) hbad
        have hl : (physicalProbeReplay report.exteriorLinks physical start w.ports.reverse).2 ≠ none := by
          intro he
          have h := (report.comparisonReplay_eq_wordVisits physical x w.ports.reverse).1
          change (physicalProbeReplay report.exteriorLinks physical start w.ports.reverse).2.map _ = _ at h
          rw [he,List.reverse_reverse,hy] at h
          cases h
        simp only [List.reverse_reverse] at hcases
        rcases hcases with ht | hs | hrow'
        · simp [reject,hbad,clock,hl,Nat.succ_le_iff.mp ht,row]
          split <;> norm_num
        · simp [reject,hbad,clock,hl,hs,row]
          split <;> norm_num
        · simp [reject,hbad,row,hrow',clock]
          split <;> norm_num
      · simp only [reject,hbad,ite_false]
        exact add_nonneg (by unfold clock; split <;> norm_num) (by unfold row; split <;> norm_num)
    · have hz := le_antisymm (le_of_not_gt hpos) hmass
      simp [hz]
  exact (Finset.sum_le_sum fun j _ => hpay j).trans
    (by rw [Finset.sum_add_distrib]; exact add_le_add hclock hrow)

end LorentzMirror.Retention.ClippedUnionExterior
