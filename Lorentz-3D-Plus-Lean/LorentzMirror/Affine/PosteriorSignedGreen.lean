import LorentzMirror.Affine.SignedGreenCount
import LorentzMirror.Escape.Retention.SubdividedPosterior

namespace LorentzMirror.Retention.BoxOrientation

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Matrix

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))

local notation "C" => (B.physicalCompression flags known hW)
local notation "G" => ArrowGraph.supportGraph (ArrowGraph.ReportCompression.graph (B.physicalCompression flags known hW))

/-- Signed path masses on the actual fair physical exposure posterior.
The exact signed Green comparison is on the subdivided supported
network, with all parallel arrows and both terminal incidences kept. -/
theorem fairSupport_signed_pathMass_sq_le_green (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0)
    (w : (C).Label → ℝ) :
    (∑ Q : (G).AcyclicAssignments, (B.fairSupportAtom flags known hW p Q).toReal *
      ∑ z, ((G).terminalPathMass Q.val Q.property id w z)^2) ≤
      2 * (∑ i, ∑ j, w i * w j * (G).subdivided.realLaplacian⁻¹ (.inr i) (.inr j)) -
        ∑ i, (w i)^2 := by
  let Z := (G).subdivided
  let site : (C).Label ↪ (C).graph.OccupiedSite ⊕ (C).Label := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩
  let P := (G).subdividedAcyclicEquiv
    (B.supportedCompletionsEquiv flags known hW (B.representativeAssignment flags known hW))
  have ha (i : (C).Label) : Z.head (.inl i) = some (site i) := rfl
  have hd (i : (C).Label) : Z.tail (.inr i) = some (site i) := rfl
  have hAu (i : (C).Label) (e : (C).Label ⊕ (C).Label) (h : Z.head e = some (site i)) :
      e = .inl i := by
    cases e with
    | inl e => exact congrArg Sum.inl (Sum.inr.inj (Option.some.inj h))
    | inr e =>
      change ((G).head e).map Sum.inl = some (.inr i) at h
      cases he : (G).head e <;> simp [he] at h
  have hDu (i : (C).Label) (e : (C).Label ⊕ (C).Label) (h : Z.tail e = some (site i)) :
      e = .inr i := by
    cases e with
    | inr e => exact congrArg Sum.inr (Sum.inr.inj (Option.some.inj h))
    | inl e =>
      change ((G).tail e).map Sum.inl = some (.inr i) at h
      cases he : (G).tail e <;> simp [he] at h
  have hn (v : (C).graph.OccupiedSite ⊕ (C).Label) : Nonempty (Z.ExitArrow v) := by
    cases v with
    | inr e => exact ⟨⟨.inr e,rfl⟩⟩
    | inl x =>
      obtain ⟨⟨e,he⟩⟩ := (C).graph.support_has_exit x
      exact ⟨⟨.inl e, by change ((G).tail e).map Sum.inl = _; rw [he]; rfl⟩⟩
  rw [B.fairSupport_pathMass_sq_eq_subdivided flags known hW]
  simp_rw [B.subdividedFairAtom_toReal flags known hW p hpos, one_div, ← div_eq_inv_mul]
  rw [← Finset.sum_div]
  exact Z.expected_signed_pathMass_sq_le_green site Sum.inr Sum.inl hd ha hDu hAu hn
    (Z.balanced_of_assignment P.val) P w

end LorentzMirror.Retention.BoxOrientation
