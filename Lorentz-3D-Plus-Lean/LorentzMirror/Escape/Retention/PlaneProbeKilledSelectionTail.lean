import LorentzMirror.Escape.Retention.PlaneProbeActualSelectionTail
import LorentzMirror.Escape.Retention.PlaneProbeSelectedLaw

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

private theorem wordPayoff_one_early_le_free (origin : I → Site d) (B : ℕ)
    (hface : ∀ {a y : UnionVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (j : I) (w : List (Port d)) (m : ℕ)
    (hm : m+w.length ≤ B) (x : UnionVelocity width)
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j m) :
    report.exteriorLinks.wordPayoff p (fun _ => 1) w x ≤ freeWordWeight p w x.2 := by
  have hpos (w : List (Port d)) (a : Port d) : 0 ≤ freeWordWeight p w a := by
    induction w generalizing a with
    | nil => exact zero_le_one
    | cons b w ih => exact mul_nonneg (freshScatter_nonneg hp _ _) (ih _)
  induction w generalizing m x with
  | nil => exact le_rfl
  | cons b w ih =>
      simp only [wordPayoff,freeWordWeight]
      apply mul_le_mul_of_nonneg_left _ (freshScatter_nonneg hp _ _)
      cases hmove : report.exteriorLinks.move (x.1,b) with
      | none => exact hpos _ _
      | some y =>
          have hm' : m < B := by simp only [List.length_cons] at hm; omega
          obtain ⟨hy,_,hv⟩ := report.earlyEnvelope_live_step origin B hface hm' hx hmove
          have hm'' : m+1+w.length ≤ B := by simp only [List.length_cons] at hm; omega
          simpa only [Option.elim_some,hv] using ih (m+1) hm'' (y.1,y.2.opposite) hy

/-- The actual killed path measure pays the rejected-clock or
missing-axis event once, at the deterministic early clock. -/
theorem killedSelectionFailure_le (origin : I → Site d) (B : ℕ)
    (hface : ∀ {a y : UnionVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1) (j : I) (x : UnionVelocity width)
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    {k : ℕ} (desired : Fin (k+1) ↪ Fin d) (n R : ℕ) (hR : R ≤ B) :
    (∑ w : ProbeWords d R, if ¬ selectedProbeWord x.2 w.ports (n+1) desired then
      report.exteriorLinks.wordPayoff p (fun _ => 1) w.ports x else 0) ≤
      (2 : ℝ)^(n+1) * Real.exp (-(freshTransverseProb d p*(R : ℝ))/2) +
        ((k+1 : ℕ) : ℝ)*(1-1/((d : ℝ)-1))^n := by
  refine (Finset.sum_le_sum
    (g := fun w : ProbeWords d R => if ¬ selectedProbeWord x.2 w.ports (n+1) desired
      then freeWordWeight p w.ports x.2 else 0) (fun w _ => ?_)).trans
    (selectedProbeWord_failure_mass_le hd hp desired n R x.2)
  split
  · exact wordPayoff_one_early_le_free report origin B hface hp j w.ports 0
      (by simpa only [zero_add,ProbeWords.ports_length] using hR) x hx
  · exact le_rfl

end LorentzMirror.Retention.ClippedUnionExterior
