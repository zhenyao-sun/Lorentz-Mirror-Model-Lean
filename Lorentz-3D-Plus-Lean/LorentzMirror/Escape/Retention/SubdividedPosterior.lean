import LorentzMirror.Escape.Retention.SubdividedAssignments
import LorentzMirror.Escape.Retention.CompressedPathBound

namespace LorentzMirror.Retention.BoxOrientation

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))

local notation "C" => (B.physicalCompression flags known hW)
local notation "G" => ArrowGraph.supportGraph (ArrowGraph.ReportCompression.graph (B.physicalCompression flags known hW))

/-- The same physical report indexed by acyclic assignments with all
midpoint probes inserted. This is a relabelling of the actual event,
including its inactive-completion coordinate. -/
noncomputable def subdividedFairProfile :
    ((G).subdivided.AcyclicAssignments × B.InactiveCompletions flags known) ↪ FairProfile region cuts :=
  ((((G).subdividedAcyclicEquiv.symm).trans (B.supportedCompletionsEquiv flags known hW).symm).toEmbedding.prodMap
      (Function.Embedding.refl _)).trans (B.compressedFairProfile flags known hW)

noncomputable instance : Fintype (G).subdivided.AcyclicAssignments :=
  Fintype.ofEquiv _ (G).subdividedAcyclicEquiv

/-- The subdivided posterior atom is the conditional probability of the
actual physical configurations giving a specified subdivided assignment. -/
noncomputable def subdividedFairAtom (p : ℝ) (Q : (G).subdivided.AcyclicAssignments) : ℝ≥0∞ :=
  (fairProfileLaw region cuts p)[
    (↑(({Q} ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
      (B.subdividedFairProfile flags known hW)) : Set (FairProfile region cuts)) |
    (↑(Finset.univ.map (B.compressedFairProfile flags known hW)) : Set (FairProfile region cuts))]

theorem subdividedFairAtom_eq (p : ℝ) (Q : (G).subdivided.AcyclicAssignments) :
    B.subdividedFairAtom flags known hW p Q =
      B.fairSupportAtom flags known hW p ((G).subdividedAcyclicEquiv.symm Q) := by
  have he :
      ({Q} ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
        (B.subdividedFairProfile flags known hW) =
      ((B.supportFiber flags known hW ((G).subdividedAcyclicEquiv.symm Q)) ×ˢ
        (Finset.univ : Finset (B.InactiveCompletions flags known))).map
        (B.compressedFairProfile flags known hW) := by
    unfold subdividedFairProfile supportFiber
    rw [← Finset.map_map]
    congr 1
    ext a
    simp [Finset.mem_map, Finset.mem_product]
  unfold subdividedFairAtom fairSupportAtom
  rw [he]

theorem subdividedFairAtom_toReal (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0)
    (Q : (G).subdivided.AcyclicAssignments) :
    (B.subdividedFairAtom flags known hW p Q).toReal =
      1 / (Fintype.card (G).subdivided.AcyclicAssignments : ℝ) := by
  rw [B.subdividedFairAtom_eq flags known hW, B.fairSupportAtom_toReal flags known hW p hpos,
    Fintype.card_congr (G).subdividedAcyclicEquiv]

/-- The conditional mean of the physical path squares is preserved by
inserting all the probes. The weights may include both endpoint incidences
of any original arrow. -/
theorem fairSupport_pathMass_sq_eq_subdivided (p : ℝ)
    {I : Type*} [Fintype I] (label : I → (C).Label) (w : I → ℝ) :
    (∑ Q : (G).AcyclicAssignments, (B.fairSupportAtom flags known hW p Q).toReal *
      ∑ z, ((G).terminalPathMass Q.val Q.property label w z)^2) =
    ∑ Q : (G).subdivided.AcyclicAssignments, (B.subdividedFairAtom flags known hW p Q).toReal *
      ∑ z, ((G).subdivided.terminalPathMass Q.val Q.property (fun i => .inr (label i)) w z)^2 := by
  apply Fintype.sum_equiv (G).subdividedAcyclicEquiv
  intro Q
  rw [(G).subdivided_pathMass_sq Q label w, B.subdividedFairAtom_eq flags known hW, Equiv.symm_apply_apply]

/-- The factor-four bound for the loaded physical posterior after
inserting a separate one-in, one-out probe on each selected label. -/
theorem fairSupport_pathMass_sq_le_subdivided_dual (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0)
    {I : Type*} [Fintype I] (label : I ↪ (C).Label) (w : I → ℝ) (K : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hdual : ∀ u : (C).graph.OccupiedSite ⊕ (C).Label → ℝ,
      (∑ i, w i * u (.inr (label i)))^2 ≤ K * (G).subdivided.edgeEnergy u)
    (hK : 0 ≤ K) :
    (∑ Q : (G).AcyclicAssignments, (B.fairSupportAtom flags known hW p Q).toReal *
      ∑ z, ((G).terminalPathMass Q.val Q.property label w z)^2) ≤ 4 * K := by
  let Z := (G).subdivided
  let site : I ↪ (C).graph.OccupiedSite ⊕ (C).Label :=
    ⟨fun i => .inr (label i), fun _ _ h => label.injective (Sum.inr.inj h)⟩
  let P := (G).subdividedAcyclicEquiv
    (B.supportedCompletionsEquiv flags known hW (B.representativeAssignment flags known hW))
  have ha (i : I) : Z.head (.inl (label i)) = some (site i) := rfl
  have hd (i : I) : Z.tail (.inr (label i)) = some (site i) := rfl
  have hAu (i : I) (e : (C).Label ⊕ (C).Label) (h : Z.head e = some (site i)) :
      e = .inl (label i) := by
    cases e with
    | inl e => exact congrArg Sum.inl (Sum.inr.inj (Option.some.inj h))
    | inr e =>
      change ((G).head e).map Sum.inl = some (.inr (label i)) at h
      cases he : (G).head e <;> simp [he] at h
  have hDu (i : I) (e : (C).Label ⊕ (C).Label) (h : Z.tail e = some (site i)) :
      e = .inr (label i) := by
    cases e with
    | inr e => exact congrArg Sum.inr (Sum.inr.inj (Option.some.inj h))
    | inl e =>
      change ((G).tail e).map Sum.inl = some (.inr (label i)) at h
      cases he : (G).tail e <;> simp [he] at h
  have hdg (i : I) : Fintype.card (Z.ExitArrow (site i)) = 1 := by
    letI : Unique (Z.ExitArrow (site i)) :=
      ⟨⟨⟨.inr (label i), hd i⟩⟩, fun e => Subtype.ext (hDu i e.val e.property)⟩
    exact Fintype.card_unique
  have hn (v : (C).graph.OccupiedSite ⊕ (C).Label) : Nonempty (Z.ExitArrow v) := by
    cases v with
    | inr e => exact ⟨⟨.inr e,rfl⟩⟩
    | inl x =>
      obtain ⟨⟨e,he⟩⟩ := (C).graph.support_has_exit x
      exact ⟨⟨.inl e, by change ((G).tail e).map Sum.inl = _; rw [he]; rfl⟩⟩
  rw [B.fairSupport_pathMass_sq_eq_subdivided flags known hW]
  simp_rw [B.subdividedFairAtom_toReal flags known hW p hpos, one_div, ← div_eq_inv_mul]
  rw [← Finset.sum_div]
  exact Z.expected_path_mass_sq_le_four_dual site (fun i => .inl (label i))
    (fun i => .inr (label i)) w K hw ha hd hAu hDu hdg hn
    (Z.balanced_of_assignment P.val) ⟨P⟩ hdual hK

/-- Conditional mass of a single physical profile in the observed
exposure. Both the active assignment and the inactive matching are fixed. -/
noncomputable def fairJointAtom (p : ℝ)
    (X : (C).graph.AcyclicAssignments × B.InactiveCompletions flags known) : ℝ≥0∞ :=
  (fairProfileLaw region cuts p)[
    (↑(({X} : Finset _).map (B.compressedFairProfile flags known hW)) : Set (FairProfile region cuts)) |
    (↑(Finset.univ.map (B.compressedFairProfile flags known hW)) : Set (FairProfile region cuts))]

theorem fairJointAtom_toReal (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0)
    (X : (C).graph.AcyclicAssignments × B.InactiveCompletions flags known) :
    (B.fairJointAtom flags known hW p X).toReal =
       1 / (Fintype.card ((C).graph.AcyclicAssignments × B.InactiveCompletions flags known) : ℝ) := by
  rw [fairJointAtom,B.compressedFairProfile_cond flags known hW p _ hpos]
  simp

/-- Averaging a pointwise upper bound which depends only on the active
assignment loses no factor from summing over the inactive matchings. -/
theorem fairJoint_average_le_support (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0)
    (F : (C).graph.AcyclicAssignments × B.InactiveCompletions flags known → ℝ)
    (g : (G).AcyclicAssignments → ℝ)
    (h : ∀ X, F X ≤ g (B.supportedCompletionsEquiv flags known hW X.1)) :
    (∑ X, (B.fairJointAtom flags known hW p X).toReal * F X) ≤
      ∑ Q, (B.fairSupportAtom flags known hW p Q).toReal * g Q := by
  let E := B.supportedCompletionsEquiv flags known hW
  let I := B.InactiveCompletions flags known
  have hn : (Fintype.card I : ℝ) ≠ 0 := by
    intro hzero
    have hI : IsEmpty I := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hzero)
    have hu : (Finset.univ : Finset ((C).graph.AcyclicAssignments × I)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun x _ => hI.false x.2)
    exact hpos (by rw [hu]; simp)
  calc
    _ ≤ ∑ X : (C).graph.AcyclicAssignments × I,
        (B.fairJointAtom flags known hW p X).toReal * g (E X.1) :=
      Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (h X) ENNReal.toReal_nonneg
    _ = ∑ Q : (C).graph.AcyclicAssignments,
        (B.fairSupportAtom flags known hW p (E Q)).toReal * g (E Q) := by
      simp only [B.fairJointAtom_toReal flags known hW p hpos,
        B.fairSupportAtom_toReal flags known hW p hpos, Fintype.sum_prod_type,
        Fintype.card_prod, Nat.cast_mul]
      apply Finset.sum_congr rfl
      intro Q _
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Fintype.card_congr E]
      let n : ℝ := Fintype.card (C).graph.AcyclicAssignments
      change (Fintype.card I : ℝ) * (1 / (n * (Fintype.card I : ℝ)) * g (E Q)) = 1 / n * g (E Q)
      rw [← mul_assoc, mul_one_div, mul_comm n]
      have hc := mul_div_mul_left (1 : ℝ) n hn
      simpa only [mul_one] using congrArg (· * g (E Q)) hc
    _ = _ := Fintype.sum_equiv E _ _ (fun _ => rfl)

end LorentzMirror.Retention.BoxOrientation
