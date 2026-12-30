import LorentzMirror.Homogenization.PhysicalCovariance
import LorentzMirror.Homogenization.ExitScoreSampling
import LorentzMirror.Escape.Retention.SubdividedPosterior

open MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))


/-- The real scalar tested in the conditional variance argument, with
both one-source means still expressed on the initial reported graph. -/
noncomputable def fairVarianceScore (payoff : (B.physicalCompression flags known hW).Label → ℂ) (s t : (B.physicalCompression flags known hW).Label) (N : ℕ)
    (test : List.Vector (Option (B.physicalCompression flags known hW).Label) N → ℂ) (P : (B.physicalCompression flags known hW).graph.AcyclicAssignments) : ℝ :=
  let exit₁ := terminalPayoff B flags known hW payoff s P
  let exit₂ := terminalPayoff B flags known hW payoff t P
  let observe₀ (Q : (B.physicalCompression flags known hW).graph.AcyclicAssignments) :=
    traceHistory (Q.val.next (B.physicalCompression flags known hW).graph) s 0
  let u := posteriorMean (fun _ => 1) observe₀ (terminalPayoff B flags known hW payoff s) ⟨[],rfl⟩
  let v := posteriorMean (fun _ => 1) observe₀ (terminalPayoff B flags known hW payoff t) ⟨[],rfl⟩
  let g := test (traceHistory (P.val.next (B.physicalCompression flags known hW).graph) s N)
  exitScore exit₁ exit₂ g u v

variable (p : ℝ) (initial : fairProfileLaw region cuts p
  (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0)
  (s t : (B.physicalCompression flags known hW).Label) (hs : (B.physicalCompression flags known hW).graph.tail s = none) (ht : (B.physicalCompression flags known hW).graph.tail t = none) (hst : s ≠ t)
  (payoff : (B.physicalCompression flags known hW).Label → ℂ) (N : ℕ) (stop : ∀ P : (B.physicalCompression flags known hW).graph.AcyclicAssignments, traceLabel (P.val.next (B.physicalCompression flags known hW).graph) s N = none)
  (test : List.Vector (Option (B.physicalCompression flags known hW).Label) N → ℂ)

include initial hs ht hst stop in
/-- The finite scalar inequality under the actual conditional joint
marked-and-oriented physical law, with inactive completions averaged
out exactly. -/
theorem fairJoint_varianceScore_le_zero :
    (∑ X : (B.physicalCompression flags known hW).graph.AcyclicAssignments × B.InactiveCompletions flags known,
      (B.fairJointAtom flags known hW p X).toReal *
        fairVarianceScore B flags known hW payoff s t N test X.1) ≤ 0 := by
  let g := fairVarianceScore B flags known hW payoff s t N test
  let E := B.supportedCompletionsEquiv flags known hW
  refine (B.fairJoint_average_le_support flags known hW p initial
    (fun X => g X.1) (fun P => g (E.symm P)) (fun X => by
      change g X.1 ≤ g (E.symm (E X.1))
      rw [Equiv.symm_apply_apply])).trans ?_
  rw [← E.sum_comp (fun P => (B.fairSupportAtom flags known hW p P).toReal * g (E.symm P))]
  simp only [Equiv.symm_apply_apply, B.fairSupportAtom_toReal flags known hW p initial,
    ← Finset.mul_sum]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  have h := finitePhysical_two_source_variational B flags known hW p initial s t hs ht hst payoff N stop test
  simp only [g,fairVarianceScore,exitScore,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sub_nonpos]
  simpa only [finitePair,one_mul,Pi.sub_apply,Function.comp_apply] using h

set_option maxHeartbeats 1000000 in
include initial in
/-- The scalar average is preserved by inserting midpoint vertices with
forced assignments. This uses the checked physical subdivided posterior
and the same normalization as the unsplit fair experiment. -/
theorem fairJoint_score_eq_subdivided
    (score : (B.physicalCompression flags known hW).graph.AcyclicAssignments → ℝ) :
    let E := B.supportedCompletionsEquiv flags known hW
    let S := (ArrowGraph.supportGraph (B.physicalCompression flags known hW).graph).subdividedAcyclicEquiv
    (∑ X : (B.physicalCompression flags known hW).graph.AcyclicAssignments × B.InactiveCompletions flags known,
      (B.fairJointAtom flags known hW p X).toReal * score X.1) =
      ∑ P : (ArrowGraph.supportGraph (B.physicalCompression flags known hW).graph).subdivided.AcyclicAssignments,
        (B.subdividedFairAtom flags known hW p P).toReal * score (E.symm (S.symm P)) := by
  intro E S
  let avg := ∑ X : (B.physicalCompression flags known hW).graph.AcyclicAssignments ×
      B.InactiveCompletions flags known, (B.fairJointAtom flags known hW p X).toReal * score X.1
  let supportScore (P : (ArrowGraph.supportGraph
      (B.physicalCompression flags known hW).graph).AcyclicAssignments) := score (E.symm P)
  let supportAvg := ∑ P, (B.fairSupportAtom flags known hW p P).toReal * supportScore P
  have h₁ : avg ≤ supportAvg :=
    B.fairJoint_average_le_support flags known hW p initial (fun X => score X.1)
      supportScore (fun X => by
        change score X.1 ≤ score (E.symm (E X.1))
        rw [Equiv.symm_apply_apply])
  have h₂ := B.fairJoint_average_le_support flags known hW p initial (fun X => -score X.1)
    (fun P => -supportScore P) (fun X => by
      change -score X.1 ≤ -score (E.symm (E X.1))
      rw [Equiv.symm_apply_apply])
  have h₃ : supportAvg ≤ avg := by
    simpa only [avg,supportAvg,mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using h₂
  change avg = _
  rw [le_antisymm h₁ h₃, ← S.sum_comp
    (fun P => (B.subdividedFairAtom flags known hW p P).toReal * score (E.symm (S.symm P)))]
  unfold supportAvg supportScore
  refine Finset.sum_congr rfl fun P _ => ?_
  have hS (P : (ArrowGraph.supportGraph
      (B.physicalCompression flags known hW).graph).AcyclicAssignments) :
      S.symm (S P) = P := Equiv.symm_apply_apply S P
  rw [B.subdividedFairAtom_eq, hS P]

end LorentzMirror.Homogenization
