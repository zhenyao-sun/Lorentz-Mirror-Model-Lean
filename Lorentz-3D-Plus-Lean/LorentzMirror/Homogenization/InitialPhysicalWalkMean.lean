import LorentzMirror.Homogenization.FairVarianceTransport

open MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))

local notation "C" => B.physicalCompression flags known hW
local notation "G" => ArrowGraph.ReportCompression.graph (C)

/-- The initial source mean used by the finite score. -/
noncomputable def initialPhysicalSourceMean
    (payoff : (C).Label → ℂ) (s : (C).Label) : ℂ :=
  posteriorMean (fun _ => 1) (fun Q : (G).AcyclicAssignments =>
    traceHistory (Q.val.next (G)) s 0)
    (terminalPayoff B flags known hW payoff s) ⟨[],rfl⟩

/-- At the empty reveal, the conditional exit mean is the exact
uniform labelled-completion mean. -/
theorem initialPhysicalSourceMean_eq_uniform
    (payoff : (C).Label → ℂ) (s : (C).Label) :
    initialPhysicalSourceMean B flags known hW payoff s =
      (∑ Q : (G).AcyclicAssignments, terminalPayoff B flags known hW payoff s Q) /
        (Fintype.card (G).AcyclicAssignments : ℂ) := by
  let hist (Q : (G).AcyclicAssignments) := traceHistory (Q.val.next (G)) s 0
  let e : (G).AcyclicAssignments ≃ {Q : (G).AcyclicAssignments // hist Q = ⟨[],rfl⟩} :=
    ⟨fun Q => ⟨Q,rfl⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  exact posteriorMean_uniform_of_equiv hist _ _ e

/-- The actual fair joint report fibre has zero mean residual after
subtracting the initial one-source mean. Inactive pairings integrate out
under the exact uniform joint posterior. -/
theorem fairJoint_initialPhysicalSourceMean_centered (p : ℝ)
    (hpos : fairProfileLaw region cuts p (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0)
    (payoff : (C).Label → ℂ) (s : (C).Label) :
    (∑ X : (G).AcyclicAssignments × B.InactiveCompletions flags known,
      ((B.fairJointAtom flags known hW p X).toReal : ℂ) *
        (terminalPayoff B flags known hW payoff s X.1 -
          initialPhysicalSourceMean B flags known hW payoff s)) = 0 := by
  have hCard : Fintype.card (G).AcyclicAssignments ≠ 0 := by
    intro h
    have hI := Fintype.card_eq_zero_iff.mp h
    have hn : Finset.univ.map (B.compressedFairProfile flags known hW) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun _ hw =>
        let ⟨x, _, _⟩ := Finset.mem_map.mp hw
        hI.false x.1
    exact hpos (by simp [hn])
  simp_rw [B.fairJointAtom_toReal flags known hW p hpos]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, initialPhysicalSourceMean_eq_uniform]
  have hc : (Fintype.card (G).AcyclicAssignments : ℂ) ≠ 0 := by exact_mod_cast hCard
  rw [mul_div_cancel_of_imp' (fun h => (hc h).elim), sub_self, mul_zero, mul_zero]

private theorem initialMean_eq_fairHistoryMean (p : ℝ)
    (hpos : fairProfileLaw region cuts p (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0)
    (payoff : (C).Label → ℂ) (s : (C).Label) :
    initialPhysicalSourceMean B flags known hW payoff s =
      fairHistoryComplexPayoff B flags known hW
        (RevealHistory.nil : RevealHistory (G) (G)) p s payoff := by
  let r : RevealHistory (G) (G) := .nil
  have hr : fairProfileLaw region cuts p
      (Finset.univ.map (fairHistoryProfile B flags known hW r)) ≠ 0 := by
    have he : fairHistoryProfile B flags known hW r = B.compressedFairProfile flags known hW := by
      apply Function.Embedding.ext
      intro x
      rfl
    rwa [he]
  let hist (Q : (G).AcyclicAssignments) := traceHistory (Q.val.next (G)) s 0
  let e : (G).AcyclicAssignments ≃ {Q : (G).AcyclicAssignments // hist Q = ⟨[],rfl⟩} :=
    ⟨fun Q => ⟨Q,rfl⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  change posteriorMean (fun _ => 1) hist (terminalPayoff B flags known hW payoff s) ⟨[],rfl⟩ =
    fairHistoryComplexPayoff B flags known hW r p s payoff
  rw [posteriorMean_uniform_of_equiv hist _ _ e,
    fairHistoryComplexPayoff_eq_assignmentMean B flags known hW r p hr]
  rfl

/-- The score's unrevealed posterior mean is the harmonic Green payoff
at the actual occupied head of its source arrow. -/
theorem initialPhysicalSourceMean_eq_green (p : ℝ)
    (hpos : fairProfileLaw region cuts p (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0)
    (payoff : (C).Label → ℂ) (s : (G).Source) (x : (G).OccupiedSite)
    (hx : (G).head s.val = some x.val) :
    initialPhysicalSourceMean B flags known hW payoff s.val =
      labelledComplexGreenPayoff (G).supportGraph payoff x := by
  rw [initialMean_eq_fairHistoryMean B flags known hW p hpos]
  exact fairHistoryComplexPayoff_eq_green B flags known hW .nil p
    (show fairProfileLaw region cuts p
      (Finset.univ.map (fairHistoryProfile B flags known hW
        (RevealHistory.nil : RevealHistory (G) (G)))) ≠ 0 from hpos)
    s.val s.property x hx payoff

/-- A direct source-to-sink arrow has its own deterministic terminal
payoff in the score, so it uses no outgoing walk coin. -/
theorem initialPhysicalSourceMean_eq_direct (p : ℝ)
    (hpos : fairProfileLaw region cuts p (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0)
    (payoff : (C).Label → ℂ) (s : (C).Label) (hs : (G).head s = none) :
    initialPhysicalSourceMean B flags known hW payoff s = payoff s := by
  rw [initialMean_eq_fairHistoryMean B flags known hW p hpos]
  exact fairHistoryComplexPayoff_eq_direct B flags known hW .nil p
    (show fairProfileLaw region cuts p
      (Finset.univ.map (fairHistoryProfile B flags known hW
        (RevealHistory.nil : RevealHistory (G) (G)))) ≠ 0 from hpos)
    s hs payoff

/-- The measured finite score uses these two initial source means. -/
theorem fairVarianceScore_eq_initialMeans
    (payoff : (C).Label → ℂ) (a b : (C).Label) (N : ℕ)
    (test : List.Vector (Option (C).Label) N → ℂ) (P : (G).AcyclicAssignments) :
    fairVarianceScore B flags known hW payoff a b N test P =
      exitScore (terminalPayoff B flags known hW payoff a P)
        (terminalPayoff B flags known hW payoff b P)
        (test (traceHistory (P.val.next (G)) a N))
        (initialPhysicalSourceMean B flags known hW payoff a)
        (initialPhysicalSourceMean B flags known hW payoff b) := by
  rfl

end LorentzMirror.Homogenization
