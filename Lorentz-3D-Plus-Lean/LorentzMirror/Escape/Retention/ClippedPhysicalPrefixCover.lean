import LorentzMirror.Escape.Retention.ClippedStoppedSurvival
import LorentzMirror.Escape.Retention.ProbeFirstStopPrefixCover

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ProbabilityTheory

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- The fresh comparison kernel's chronological prefix mass is
the original killed-word mass whenever that prefix is live. -/
theorem comparisonFreshPrefixMass_of_live
    (physical : (Σ j, ClippedGrid (width j)) → Site d)
    (p : ℝ) (start : Option (FlightVelocity width))
    (h w : List (Port d)) (x y : FlightVelocity width)
    (hstart : (physicalProbeReplay report.exteriorLinks physical start h).2 = some (x.1,x.2.opposite))
    (hlive : report.exteriorLinks.wordArrival w x = some y) :
    probePrefixMass (physicalProbeFreshKernel report.exteriorLinks physical p start) h w =
      report.exteriorLinks.wordPayoff p (fun _ => 1) w x := by
  induction w generalizing h x with
  | nil => rfl
  | cons b w ih =>
      cases hm : report.exteriorLinks.move (x.1,b) with
      | none => simp [wordArrival,hm] at hlive
      | some z =>
          simp only [wordArrival,hm,Option.bind_some] at hlive
          have hn : (physicalProbeReplay report.exteriorLinks physical start (b::h)).2 =
              some (z.1,(z.2.opposite).opposite) := by
            simp [physicalProbeReplay,hstart,hm]
          rw [probePrefixMass,ih (b::h) (z.1,z.2.opposite) hn hlive]
          simp [physicalProbeFreshKernel,hstart,wordPayoff,hm]

private theorem probePayoff_zero_reward {A : Type*} [Fintype A]
    (K : List A → A → ℝ) (n : ℕ) (h : List A) :
    probePayoff K (fun _ => 0) n h = 0 := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp [probePayoff,ih]

/-- Charge every first unsafe physical prefix to one earlier
live decision word in a covering family. The family's physical
word masses are each paid only once, regardless of the clocks
at which its extensions reach the unsafe test. -/
theorem comparisonFirstStop_le_physical_prefixCover
    (physical : (Σ j, ClippedGrid (width j)) → Site d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (x : FlightVelocity width)
    (stop : List (Port d) → Prop) (n : ℕ) (S : Finset (List (Port d))) :
    let start := some (x.1,x.2.opposite)
    let P := physicalProbeFreshKernel report.exteriorLinks physical p start
    let K := probeSafeKernel P stop
    (∀ u ∈ S, ∃ y, report.exteriorLinks.wordArrival u x = some y) →
    (∀ w, w.length < n → 0 < probePrefixMass P [] w →
      stop w.reverse → ∃ u ∈ S, u <+: w) →
    (∑ j ∈ Finset.range n, probePayoff K
      (fun h => @ite ℝ (stop h) (Classical.propDecidable _) 1 0) j []) ≤
      ∑ u ∈ S, report.exteriorLinks.wordPayoff p (fun _ => 1) u x := by
  intro start P K hlive hcover
  have hK := physicalProbeFreshKernel_nonneg report.exteriorLinks physical hp start
  have hmass (h : List (Port d)) : ∑ a, P h a ≤ 1 := by
    unfold P physicalProbeFreshKernel
    cases hcase : (physicalProbeReplay report.exteriorLinks physical start h).2 with
    | none => simp
    | some a => simpa using (freshScatter_row_sum p a.2).le
  have h := probeFirstStop_le_prefixCover P stop hK hmass n [] S (by simpa using hcover)
  rw [probeUntilUnsafe_eq_safe_add_charge,probePayoff_zero_reward,zero_add,probeCharge_eq_sum_prefix] at h
  refine h.trans_eq (Finset.sum_congr rfl fun u hu => ?_)
  obtain ⟨y,hy⟩ := hlive u hu
  exact report.comparisonFreshPrefixMass_of_live physical p start [] u x y rfl hy

end LorentzMirror.Retention.ClippedUnionExterior
