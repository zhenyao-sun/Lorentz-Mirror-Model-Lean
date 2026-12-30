import LorentzMirror.Escape.Retention.ClippedProtectedFailureMass
import LorentzMirror.Escape.Retention.ClippedSelectedFaultMass

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks PlaneProbeSchedule
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Failure of the selection is tested exactly once, at the live
deterministic-time physical prefix. -/
noncomputable def clippedSelectionReward {k : ℕ}
    (physical : (Σ j, ClippedGrid (width j)) → Site d)
    (desired : Fin (k+1) ↪ Fin d) (N R : ℕ) (x : FlightVelocity width)
    (h : List (Port d)) : ℝ :=
  if h.length = R ∧
      (physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite)) h).2 ≠ none ∧
      ¬selectedProbeWord x.2 h.reverse N desired then 1 else 0

/-- The first-stop early selection costs only a single test under
the normalized original killed law, not one test at every later
clock of the physical replay. -/
theorem comparisonSelection_prefix_cost_le {k : ℕ}
    (physical : (Σ j, ClippedGrid (width j)) → Site d)
    (origin : I → Site d) (B : ℕ)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1) (j : I) (x : FlightVelocity width)
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (desired : Fin (k+1) ↪ Fin d) (N R M : ℕ) (hR : R ≤ B)
    (stop : List (Port d) → Prop) :
    let P := physicalProbeFreshKernel report.exteriorLinks physical p (some (x.1,x.2.opposite))
    let K := probeSafeKernel P stop
    (∑ t ∈ Finset.range M, probePayoff K (report.clippedSelectionReward physical desired (N+1) R x) t []) ≤
      (2 : ℝ)^(N+1) * Real.exp (-(freshTransverseProb d p*(R : ℝ))/2) +
        ((k+1 : ℕ) : ℝ)*(1-1/((d : ℝ)-1))^N := by
  intro P K
  let reward := report.clippedSelectionReward physical desired (N+1) R x
  have hnon (h : List (Port d)) (a : Port d) : 0 ≤ K h a := by
    unfold K probeSafeKernel
    split
    · exact le_rfl
    · exact physicalProbeFreshKernel_nonneg report.exteriorLinks physical hp _ h a
  have hle (h : List (Port d)) (a : Port d) : K h a ≤ P h a := by
    unfold K probeSafeKernel
    split
    · exact physicalProbeFreshKernel_nonneg report.exteriorLinks physical hp _ h a
    · rfl
  have hr (h : List (Port d)) : 0 ≤ reward h := by unfold reward clippedSelectionReward; split <;> norm_num
  have hdead (h : List (Port d)) (he : (physicalProbeReplay report.exteriorLinks physical
      (some (x.1,x.2.opposite)) h).2 = none) : reward h = 0 := by
    simp [reward,clippedSelectionReward,he]
  have href (t : ℕ) :
      probePayoff P reward t [] =
      ∑ w : ProbeWords d t, report.exteriorLinks.wordPayoff p (fun _ => 1) w.ports x * reward w.ports.reverse :=
    report.comparisonFreshPayoff_eq_live_words physical p x reward t hdead
  have hzero (t : ℕ) (ht : t ≠ R) : probePayoff P reward t [] = 0 := by
    rw [href]
    simp [reward,clippedSelectionReward,ht]
  have hfixed : probePayoff P reward R [] ≤
      (2 : ℝ)^(N+1) * Real.exp (-(freshTransverseProb d p*(R : ℝ))/2) +
        ((k+1 : ℕ) : ℝ)*(1-1/((d : ℝ)-1))^N := by
    rw [href]
    refine (Finset.sum_le_sum (g := fun w : ProbeWords d R => if ¬selectedProbeWord x.2 w.ports (N+1) desired
      then report.exteriorLinks.wordPayoff p (fun _ => 1) w.ports x else 0) fun w _ => ?_).trans
      (report.killedSelectionFailure_le origin B hface hd hp j x hx desired N R hR)
    have hnon := report.exteriorLinks.wordPayoff_nonneg hp _ (fun _ => zero_le_one) w.ports x
    by_cases hw : selectedProbeWord x.2 w.ports (N+1) desired
    · simp [reward,clippedSelectionReward,hw]
    · simp [reward,clippedSelectionReward,hw]
      split <;> linarith
  refine (Finset.sum_le_sum (fun t _ => probePayoff_mono_nonnegative hnon hle hr t [])).trans ?_
  by_cases hmem : R ∈ Finset.range M
  · rw [Finset.sum_eq_single R (fun t _ ht => hzero t ht) (fun h => (h hmem).elim)]
    exact hfixed
  · rw [Finset.sum_eq_zero (fun t ht => hzero t (fun he => hmem (he ▸ ht)))]
    have hc : 0 ≤ 1-1/((d : ℝ)-1) := by
      have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hdiv : 1/((d : ℝ)-1) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith
    positivity

end LorentzMirror.Retention.ClippedUnionExterior
