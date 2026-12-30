import LorentzMirror.Escape.Retention.ClippedPhysicalPrefixCover
import LorentzMirror.Escape.Retention.ClippedRecordClock

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

theorem probePayoff_eq_prefix_mass_sum (K : List (Port d) → Port d → ℝ)
    (reward : List (Port d) → ℝ) (n : ℕ) (h : List (Port d)) :
    probePayoff K reward n h =
      ∑ w : ProbeWords d n, probePrefixMass K h w.ports * reward (w.ports.reverse++h) := by
  induction n generalizing h with
  | zero =>
      change reward h = ∑ _ : Unit, 1 * reward h
      simp
  | succ n ih =>
      change (∑ b, K h b*probePayoff K reward n (b::h)) =
        ∑ q : Port d × ProbeWords d n,
          probePrefixMass K h (q.1::q.2.ports) * reward ((q.1::q.2.ports).reverse++h)
      rw [Fintype.sum_prod_type (α₁ := Port d) (α₂ := ProbeWords d n)]
      apply Finset.sum_congr rfl
      intro b _
      rw [ih,Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by
        simp [probePrefixMass,List.reverse_cons,List.append_assoc,mul_assoc]

/-- The live prefix payoff of the actual comparison agrees with
the deterministic-clock killed word law. A killed last departure
has no live-query reward at the next clock. -/
theorem comparisonFreshPayoff_eq_live_words
    (physical : (Σ j, ClippedGrid (width j)) → Site d)
    (p : ℝ) (x : FlightVelocity width) (reward : List (Port d) → ℝ) (n : ℕ)
    (hdead : ∀ h, (physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite)) h).2 = none →
      reward h = 0) :
    probePayoff (physicalProbeFreshKernel report.exteriorLinks physical p (some (x.1,x.2.opposite)))
        reward n [] =
      ∑ w : ProbeWords d n, report.exteriorLinks.wordPayoff p (fun _ => 1) w.ports x *
        reward w.ports.reverse := by
  rw [probePayoff_eq_prefix_mass_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [List.append_nil]
  cases hw : report.exteriorLinks.wordArrival w.ports x with
  | none =>
      have ho := (report.comparisonReplay_eq_wordVisits physical x w.ports.reverse).1
      rw [List.reverse_reverse,hw] at ho
      have he : (physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite))
          w.ports.reverse).2 = none := by
        cases hr : (physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite))
          w.ports.reverse).2 with
        | none => rfl
        | some a => simp [hr] at ho
      simp [hdead _ he]
  | some y =>
      rw [report.comparisonFreshPrefixMass_of_live physical p _ [] _ x y rfl hw]

end LorentzMirror.Retention.ClippedUnionExterior
