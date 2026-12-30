import LorentzMirror.Escape.Retention.DefectPathCount
import LorentzMirror.Escape.Retention.SubdividedPosterior

namespace LorentzMirror.Retention.BoxOrientation

open ProbabilityTheory
open scoped Classical BigOperators

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))

local notation "C" => (B.physicalCompression flags known hW)
local notation "G" => ArrowGraph.supportGraph (ArrowGraph.ReportCompression.graph (B.physicalCompression flags known hW))

set_option maxHeartbeats 1000000 in
/-- The factor-four path-square estimate at inserted midpoint probes
gives a half-mass lower bound on assignments with many separate loaded
terminal paths. The terminal and probe labels in the event are those
of the original compressed physical report. -/
theorem fairSupport_half_mass_midpoint_paths (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0)
    {I : Type*} [Fintype I] (label : I ↪ (C).Label) (w : I → ℝ) {K : ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (hdual : ∀ u : (C).graph.OccupiedSite ⊕ (C).Label → ℝ,
      (∑ i, w i * u (.inr (label i)))^2 ≤ K * (G).subdivided.edgeEnergy u)
    (hK : 0 < K) :
    (1/2 : ℝ) ≤ ∑ Q : (G).AcyclicAssignments,
      if (∑ i, w i)^2 ≤ 8*K *
        ((Finset.univ.filter
          (fun z => (G).terminalPathMass Q.val Q.property label w z ≠ 0)).card : ℝ)
      then (B.fairSupportAtom flags known hW p Q).toReal else 0 := by
  have hnonempty : Nonempty (G).AcyclicAssignments :=
    ⟨B.supportedCompletionsEquiv flags known hW
      (B.representativeAssignment flags known hW)⟩
  have hcard : (Fintype.card (G).AcyclicAssignments : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := (G).AcyclicAssignments)
  refine half_mass_many_terminal_paths
    (fun Q : (G).AcyclicAssignments => (B.fairSupportAtom flags known hW p Q).toReal)
    (fun Q z => (G).terminalPathMass Q.val Q.property label w z) (∑ i, w i) K
    (fun _ => ENNReal.toReal_nonneg) ?_
    (fun Q => (G).sum_terminalPathMass_eq Q.val Q.property label w) hK ?_
  · simp_rw [B.fairSupportAtom_toReal flags known hW p hpos]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
  · exact B.fairSupport_pathMass_sq_le_subdivided_dual flags known hW p hpos label w K hw hdual hK.le

end LorentzMirror.Retention.BoxOrientation
