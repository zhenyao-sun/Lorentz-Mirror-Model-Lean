module

public import Lorentz.ExposureDepthRecurrence

@[expose] public section

namespace Lorentz.Exposure

open Classical MeasureTheory ArmCollisionSums

/-- Potential nominees in the physical core with blank arms through the
seed square. -/
noncomputable def potentialSeedAnchors {ι : Type*} [Fintype ι] (center : Vertex) (step seed : ℕ)
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ potentialAnchorMask D.time clocks i = true ∧
    ∃ x ∈ entranceAnchorCore center step, D.nomination i = some x ∧ ¬ blankReturn D.field x seed

/-- Seed anchors lost by a larger physical blank return. -/
noncomputable def anchorArmLoss {ι : Type*} [Fintype ι] (center : Vertex) (step seed large : ℕ)
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) : Finset ι :=
  (potentialSeedAnchors center step seed D clocks).filter fun i ↦
    ∃ x, D.nomination i = some x ∧ blankReturn D.field x large

/-- Seed anchors lost to the full historical clock eligibility test. -/
noncomputable def anchorEligibilityLoss {ι : Type*} [Fintype ι] (center : Vertex) (step seed : ℕ)
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) : Finset ι :=
  (potentialSeedAnchors center step seed D clocks) \ entranceEligibleCenters D clocks

theorem anchor_ball_mem_square {x y : Vertex} {r : ℕ}
    (h : dist x.toPoint y.toPoint ≤ r) : y ∈ square x r := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le] at h
  simp only [Vertex.toPoint] at h
  rw [mem_square]
  have h₁ : (x.1 : ℝ) - (r : ℝ) ≤ y.1 := by linarith [h.1.2]
  have h₂ : (y.1 : ℝ) ≤ x.1 + (r : ℝ) := by linarith [h.1.1]
  have h₃ : (x.2 : ℝ) - (r : ℝ) ≤ y.2 := by linarith [h.2.2]
  have h₄ : (y.2 : ℝ) ≤ x.2 + (r : ℝ) := by linarith [h.2.1]
  exact ⟨Int.cast_le.mp (by simpa only [Int.cast_sub, Int.cast_natCast] using h₁),
    Int.cast_le.mp (by simpa only [Int.cast_add, Int.cast_natCast] using h₂),
    Int.cast_le.mp (by simpa only [Int.cast_sub, Int.cast_natCast] using h₃),
    Int.cast_le.mp (by simpa only [Int.cast_add, Int.cast_natCast] using h₄)⟩

/-- A seed anchor surviving both types of loss is a qualified anchor in
the actual good-cell test. The short-return test is discharged by the
same large blank-arm event used to reach the cell boundary. -/
theorem potentialSeedAnchor_qualified {ι : Type*} [Fintype ι] (center : Vertex)
    (step seed large : ℕ) (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ)
    (hinside : (entranceAnchorCore center step : Set Vertex) ⊆ D.inside)
    (hlarge : 9 * step ≤ 2^large) (hα : 0 ≤ D.alpha) (hg : 0 ≤ D.threshold D.time)
    (hshort : D.alpha * D.threshold D.time ≤ ((2^large : ℕ) : ℝ))
    (hz : ∀ i, 0 ≤ clocks (.inr i)) :
    potentialSeedAnchors center step seed D clocks \
      (anchorArmLoss center step seed large D clocks ∪ anchorEligibilityLoss center step seed D clocks) ⊆
      armQualifiedAnchors center step D clocks := by
  classical
  intro i hi
  obtain ⟨hseed, hnot⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨_, x, hx, hnom, _⟩ := (Finset.mem_filter.mp hseed).2
  have hblank : ¬ blankReturn D.field x large := fun h ↦ hnot
    (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hseed, x, hnom, h⟩))
  have hel : i ∈ entranceEligibleCenters D clocks := by
    by_contra h
    exact hnot (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hseed, h⟩))
  have he : Eligible (fun j ↦ clocks (.inl j)) D.distance D.threshold (fun j ↦ clocks (.inr j))
      D.start D.time i := (Finset.mem_filter.mp hel).2
  have ht : D.alpha * (D.threshold D.time * Real.exp (-clocks (.inr i))) ≤ ((2^large : ℕ) : ℝ) := by
    have he : Real.exp (-clocks (.inr i)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hz i])
    have h := mul_le_mul_of_nonneg_left he hg
    exact ((mul_le_mul_of_nonneg_left h hα).trans_eq (by rw [mul_one])).trans hshort
  have hactive : activeAnchorMask D clocks i = true := by
    apply (activeAnchorMask_eq_true D clocks i).mpr
    refine ⟨he, x, hinside hx, hnom, ?_⟩
    intro hret
    have hs := (shortReturn_iff_in_ball D.field x _ _).mp hret
    apply hblank
    exact hs.mono (fun y hy ↦ anchor_ball_mem_square (hy.2.trans ht)) (fun _ _ ↦ trivial)
  have htest : (entranceTestSquare center step : Set Vertex) ⊆ square x (2^large) := by
    intro y hy
    have hx' := (mem_square _ _ _).mp hx
    have hy' := (mem_square _ _ _).mp hy
    have hl : (9 * (step : ℤ)) ≤ ((2 ^ large : ℕ) : ℤ) := by exact_mod_cast hlarge
    rw [Finset.mem_coe, mem_square]
    omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hactive, x, hx, hnom,
    fun h ↦ hblank (h.mono htest (fun _ _ ↦ trivial))⟩

theorem potentialSeedAnchors_card_le_qualified_add_losses {ι : Type*} [Fintype ι]
    (center : Vertex) (step seed large : ℕ) (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ)
    (hinside : (entranceAnchorCore center step : Set Vertex) ⊆ D.inside)
    (hlarge : 9 * step ≤ 2^large) (hα : 0 ≤ D.alpha) (hg : 0 ≤ D.threshold D.time)
    (hshort : D.alpha * D.threshold D.time ≤ ((2^large : ℕ) : ℝ))
    (hz : ∀ i, 0 ≤ clocks (.inr i)) :
    (potentialSeedAnchors center step seed D clocks).card ≤
      (armQualifiedAnchors center step D clocks).card + (anchorArmLoss center step seed large D clocks).card +
        (anchorEligibilityLoss center step seed D clocks).card := by
  classical
  let S := potentialSeedAnchors center step seed D clocks
  let bad := anchorArmLoss center step seed large D clocks ∪ anchorEligibilityLoss center step seed D clocks
  have hs : S ⊆ (S \ bad) ∪ bad := by
    intro i hi
    by_cases h : i ∈ bad
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
  exact (Finset.card_le_card hs).trans
    ((Finset.card_union_le _ _).trans (by
      have hc : (S \ bad).card ≤ (armQualifiedAnchors center step D clocks).card :=
        Finset.card_le_card (potentialSeedAnchor_qualified center step seed large D clocks
          hinside hlarge hα hg hshort hz)
      have hb : bad.card ≤ _ := Finset.card_union_le _ _
      omega))

/-- The actual qualified-anchor lower tail reduces to the lower tail of
the local seed count and the two physical loss-count upper tails. -/
theorem armQualifiedAnchors_failure_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (D : Ω → ClockTest ι) (clocks : Ω → ι ⊕ ι → ℝ)
    (center : Vertex) (step seed large : ℕ)
    (hvalid : ∀ᵐ z ∂μ, (entranceAnchorCore center step : Set Vertex) ⊆ (D z).inside ∧
      0 ≤ (D z).alpha ∧ 0 ≤ (D z).threshold (D z).time ∧
      (D z).alpha * (D z).threshold (D z).time ≤ ((2^large : ℕ) : ℝ) ∧
      ∀ i, 0 ≤ clocks z (.inr i))
    (hlarge : 9 * step ≤ 2^large) (A : ℝ) :
    μ.real {z | ((armQualifiedAnchors center step (D z) (clocks z)).card : ℝ) < A} ≤
      μ.real {z | ((potentialSeedAnchors center step seed (D z) (clocks z)).card : ℝ) < 3 * A} +
      μ.real {z | A < ((anchorArmLoss center step seed large (D z) (clocks z)).card : ℝ)} +
      μ.real {z | A < ((anchorEligibilityLoss center step seed (D z) (clocks z)).card : ℝ)} := by
  let E₁ := {z | ((potentialSeedAnchors center step seed (D z) (clocks z)).card : ℝ) < 3 * A}
  let E₂ := {z | A < ((anchorArmLoss center step seed large (D z) (clocks z)).card : ℝ)}
  let E₃ := {z | A < ((anchorEligibilityLoss center step seed (D z) (clocks z)).card : ℝ)}
  have hsub : {z | ((armQualifiedAnchors center step (D z) (clocks z)).card : ℝ) < A} ≤ᵐ[μ] (E₁ ∪ E₂) ∪ E₃ := by
    filter_upwards [hvalid] with z hz hlt
    by_contra! h
    simp only [E₁, E₂, E₃, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at h
    have hc : ((potentialSeedAnchors center step seed (D z) (clocks z)).card : ℝ) ≤
        ((armQualifiedAnchors center step (D z) (clocks z)).card : ℝ) +
        ((anchorArmLoss center step seed large (D z) (clocks z)).card : ℝ) +
        ((anchorEligibilityLoss center step seed (D z) (clocks z)).card : ℝ) := by
      exact_mod_cast potentialSeedAnchors_card_le_qualified_add_losses center step seed large
        (D z) (clocks z) hz.1 hlarge hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2
    exact (not_lt_of_ge (show A ≤ ((armQualifiedAnchors center step (D z) (clocks z)).card : ℝ) by
      linarith only [hc, h.1.1, h.1.2, h.2])) hlt
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))

end Lorentz.Exposure
