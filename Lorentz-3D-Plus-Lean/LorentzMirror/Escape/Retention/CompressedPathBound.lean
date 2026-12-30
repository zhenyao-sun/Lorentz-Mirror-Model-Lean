import LorentzMirror.Escape.Retention.FairPhysicalExposure
import LorentzMirror.Escape.Retention.AssignmentSupport
import LorentzMirror.Escape.Retention.PathDualBound

namespace LorentzMirror.Retention.BoxOrientation

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))


noncomputable def representativeAssignment : (B.physicalCompression flags known hW).graph.AcyclicAssignments :=
  B.compressedCompletionsEquiv flags known hW (Classical.choice hW)

noncomputable def supportedCompletionsEquiv :
    (B.physicalCompression flags known hW).graph.AcyclicAssignments ≃ (B.physicalCompression flags known hW).graph.supportGraph.AcyclicAssignments :=
  (B.physicalCompression flags known hW).graph.supportAcyclicEquiv (B.representativeAssignment flags known hW).val

noncomputable instance : Fintype (B.physicalCompression flags known hW).graph.supportGraph.AcyclicAssignments :=
  Fintype.ofEquiv _ (B.supportedCompletionsEquiv flags known hW)

noncomputable def supportFiber (Q : (B.physicalCompression flags known hW).graph.supportGraph.AcyclicAssignments) :
    Finset (B.physicalCompression flags known hW).graph.AcyclicAssignments :=
  {(B.supportedCompletionsEquiv flags known hW).symm Q}

/-- The posterior atom of a supported compressed assignment in the
actual fair physical exposure. Energy and graph counts can use this
finite occupied-site index without changing any labelled traversal. -/
noncomputable def fairSupportAtom (p : ℝ) (Q : (B.physicalCompression flags known hW).graph.supportGraph.AcyclicAssignments) : ℝ≥0∞ :=
  (fairProfileLaw region cuts p)[
    (↑(((B.supportFiber flags known hW Q) ×ˢ
      (Finset.univ : Finset (B.InactiveCompletions flags known))).map
      (B.compressedFairProfile flags known hW)) : Set (FairProfile region cuts)) |
    (↑(Finset.univ.map (B.compressedFairProfile flags known hW)) : Set (FairProfile region cuts))]

theorem fairSupportAtom_toReal (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0)
    (Q : (B.physicalCompression flags known hW).graph.supportGraph.AcyclicAssignments) :
    (B.fairSupportAtom flags known hW p Q).toReal =
      1 / (Fintype.card (B.physicalCompression flags known hW).graph.supportGraph.AcyclicAssignments : ℝ) := by
  rw [fairSupportAtom,B.compressedFairProfile_cond_active flags known hW p _ hpos]
  simp only [supportFiber,Finset.card_singleton,Nat.cast_one,ENNReal.toReal_div,
    ENNReal.toReal_one,ENNReal.toReal_natCast]
  rw [Fintype.card_congr (B.supportedCompletionsEquiv flags known hW)]

/-- The factor-four finite path bound under the actual fair-sign box
exposure. The expectation uses the physical posterior atoms on the
supported compressed graph. The energy input is a deterministic
squared dual estimate for the chosen one-in, one-out probe incidences. -/
theorem fairPhysical_pathMass_sq_le_four_dual (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0)
    {I : Type*} [Fintype I] (site : I ↪ (B.physicalCompression flags known hW).graph.OccupiedSite)
    (arrive depart : I → (B.physicalCompression flags known hW).Label) (w : I → ℝ) (K : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, (B.physicalCompression flags known hW).graph.supportGraph.head (arrive i) = some (site i))
    (hd : ∀ i, (B.physicalCompression flags known hW).graph.supportGraph.tail (depart i) = some (site i))
    (hAu : ∀ i e, (B.physicalCompression flags known hW).graph.supportGraph.head e = some (site i) → e = arrive i)
    (hDu : ∀ i e, (B.physicalCompression flags known hW).graph.supportGraph.tail e = some (site i) → e = depart i)
    (hdg : ∀ i, Fintype.card ((B.physicalCompression flags known hW).graph.supportGraph.ExitArrow (site i)) = 1)
    (hdual : ∀ u, (∑ i, w i * u (site i))^2 ≤ K * (B.physicalCompression flags known hW).graph.supportGraph.edgeEnergy u)
    (hK : 0 ≤ K) :
    (∑ Q : (B.physicalCompression flags known hW).graph.supportGraph.AcyclicAssignments,
      (B.fairSupportAtom flags known hW p Q).toReal *
        ∑ z, ((B.physicalCompression flags known hW).graph.supportGraph.terminalPathMass Q.val Q.property depart w z)^2) ≤ 4*K := by
  let R := B.supportedCompletionsEquiv flags known hW
    (B.representativeAssignment flags known hW)
  simp_rw [B.fairSupportAtom_toReal flags known hW p hpos,one_div,← div_eq_inv_mul]
  rw [← Finset.sum_div]
  exact (B.physicalCompression flags known hW).graph.supportGraph.expected_path_mass_sq_le_four_dual site arrive depart w K hw ha hd
    hAu hDu hdg (B.physicalCompression flags known hW).graph.support_has_exit ((B.physicalCompression flags known hW).graph.supportGraph.balanced_of_assignment R.val)
    ⟨R⟩ hdual hK

end LorentzMirror.Retention.BoxOrientation
