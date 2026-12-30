import LorentzMirror.Escape.Retention.DefectPathCount

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Retention.BoxOrientation

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))

noncomputable def inactiveSlice (I : B.InactiveCompletions flags known) :
    Finset (FairProfile region cuts) :=
  (Finset.univ ×ˢ {I}).map (B.compressedFairProfile flags known hW)

/-- Conditioning on a specific inactive completion preserves the
uniform law on literal compressed acyclic assignments. -/
theorem inactiveSlice_cond_active (p : ℝ) (I : B.InactiveCompletions flags known)
    (D : Finset (B.physicalCompression flags known hW).graph.AcyclicAssignments)
    (hpos : fairProfileLaw region cuts p (B.inactiveSlice flags known hW I) ≠ 0) :
    (fairProfileLaw region cuts p)[
      (↑((D ×ˢ {I}).map (B.compressedFairProfile flags known hW)) : Set (FairProfile region cuts)) |
      (↑(B.inactiveSlice flags known hW I) : Set (FairProfile region cuts))] =
      (D.card : ℝ≥0∞) /
        (Fintype.card (B.physicalCompression flags known hW).graph.AcyclicAssignments : ℝ≥0∞) := by
  unfold inactiveSlice at hpos ⊢
  rw [fairProfileLaw_cond_of_flags region cuts p _ _
    (Finset.map_subset_map.mpr (Finset.product_subset_product (Finset.subset_univ _) le_rfl))
    (flags := flags) _ hpos]
  · simp [inactiveSlice]
  · intro a ha
    exact ((B.mem_compressedFairProfile_iff flags known hW a).mp
      (Finset.map_subset_map.mpr (Finset.subset_univ _) ha)).1.1

/-- The same slice law on the supported graph is independent of the
particular inactive matching pairs. -/
theorem inactiveSlice_cond_support (p : ℝ) (I : B.InactiveCompletions flags known)
    (D : Finset (B.physicalCompression flags known hW).graph.supportGraph.AcyclicAssignments)
    (hpos : fairProfileLaw region cuts p (B.inactiveSlice flags known hW I) ≠ 0) :
    let e := B.supportedCompletionsEquiv flags known hW
    (fairProfileLaw region cuts p)[
      (↑(((D.map e.symm.toEmbedding) ×ˢ {I}).map
        (B.compressedFairProfile flags known hW)) : Set (FairProfile region cuts)) |
      (↑(B.inactiveSlice flags known hW I) : Set (FairProfile region cuts))] =
      (D.card : ℝ≥0∞) /
        (Fintype.card (B.physicalCompression flags known hW).graph.supportGraph.AcyclicAssignments : ℝ≥0∞) := by
  intro e
  rw [B.inactiveSlice_cond_active flags known hW p I _ hpos,Finset.card_map,Fintype.card_congr e]

/-- On the original fair slice, the probability of at most k occupied
terminal labels is controlled by the physical dual energy. This
arbitrary-tail form handles a growing central observation. -/
theorem inactiveSlice_few_terminal_paths_toReal (p : ℝ)
    (J : B.InactiveCompletions flags known)
    (hpos : fairProfileLaw region cuts p (B.inactiveSlice flags known hW J) ≠ 0)
    {I : Type*} [Fintype I] (site : I ↪ (B.physicalCompression flags known hW).graph.OccupiedSite)
    (arrive depart : I → (B.physicalCompression flags known hW).Label) (w : I → ℝ)
    (K : ℝ) (k : ℕ)
    (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, (B.physicalCompression flags known hW).graph.supportGraph.head (arrive i) = some (site i))
    (hd : ∀ i, (B.physicalCompression flags known hW).graph.supportGraph.tail (depart i) = some (site i))
    (hAu : ∀ i e, (B.physicalCompression flags known hW).graph.supportGraph.head e = some (site i) → e = arrive i)
    (hDu : ∀ i e, (B.physicalCompression flags known hW).graph.supportGraph.tail e = some (site i) → e = depart i)
    (hdg : ∀ i, Fintype.card ((B.physicalCompression flags known hW).graph.supportGraph.ExitArrow (site i)) = 1)
    (hdual : ∀ u, (∑ i, w i * u (site i))^2 ≤ K *
      (B.physicalCompression flags known hW).graph.supportGraph.edgeEnergy u)
    (hK : 0 ≤ K) (hWpos : 0 < ∑ i, w i) :
    let H := (B.physicalCompression flags known hW).graph.supportGraph
    let D := (Finset.univ : Finset H.AcyclicAssignments).filter fun Q =>
      (Finset.univ.filter fun z => H.terminalPathMass Q.val Q.property depart w z ≠ 0).card ≤ k
    let e := B.supportedCompletionsEquiv flags known hW
    ((fairProfileLaw region cuts p)[
      (↑(((D.map e.symm.toEmbedding) ×ˢ {J}).map
        (B.compressedFairProfile flags known hW)) : Set (FairProfile region cuts)) |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile region cuts))]).toReal ≤
        (4*K*k)/(∑ i, w i)^2 := by
  intro H D e
  rw [B.inactiveSlice_cond_support flags known hW p J D hpos,ENNReal.toReal_div,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  let X := H.AcyclicAssignments
  let mass (Q : X) := H.terminalPathMass Q.val Q.property depart w
  let energy (Q : X) := ∑ z, (mass Q z)^2
  let W := ∑ i, w i
  let R := e (B.representativeAssignment flags known hW)
  have hX : (0:ℝ) < Fintype.card X := by
    haveI : Nonempty X := ⟨R⟩
    exact_mod_cast Fintype.card_pos (α := X)
  have henergy : (∑ Q : X, energy Q)/(Fintype.card X : ℝ) ≤ 4*K :=
    H.expected_path_mass_sq_le_four_dual site arrive depart w K hw ha hd hAu hDu hdg
      (B.physicalCompression flags known hW).graph.support_has_exit
      (H.balanced_of_assignment R.val) ⟨R⟩ hdual hK
  have hpoint (Q : X) (hQ : Q ∈ D) : W^2 ≤ (k:ℝ)*energy Q := by
    have ht := totalMass_sq_le_pathCount (mass Q)
    rw [show ∑ z, mass Q z = W from H.sum_terminalPathMass_eq Q.val Q.property depart w] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.mp hQ).2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsum : (D.card:ℝ)*W^2 ≤ k*∑ Q : X, energy Q := by
    calc
      _ = ∑ _ ∈ D, W^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ Q ∈ D, (k:ℝ)*energy Q := Finset.sum_le_sum hpoint
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun Q _ _ => mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  apply (le_div_iff₀ (sq_pos_of_pos hWpos)).mpr
  calc
    _ = ((D.card:ℝ)*W^2)/(Fintype.card X : ℝ) := by ring
    _ ≤ (k:ℝ)*((∑ Q : X, energy Q)/(Fintype.card X : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hsum hX.le
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left henergy (Nat.cast_nonneg k : (0:ℝ) ≤ k)
      linarith only [hh]

end LorentzMirror.Retention.BoxOrientation
