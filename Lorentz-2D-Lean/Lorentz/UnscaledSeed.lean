module

public import Lorentz.ScaledRegularSeed

@[expose] public section

namespace Lorentz.Geometry

/-- Move the normalized seed data to physical lattice units and absorb
the capture margins into the four effective gate lines. -/
noncomputable def unscaledSeed (a : SeedData) (mesh ε : ℝ) : SeedData :=
  (a.1,
    ((a.2.1.1+2*ε)/mesh,(a.2.1.2-2*ε)/mesh),
    ((a.2.2.1-2*ε)/mesh,(a.2.2.2+2*ε)/mesh))

private theorem seedLong_unscaled (a : SeedData) (o : Point) (mesh ε : ℝ) (v : Vertex) :
    seedLong a (seedLatticePoint o mesh v) =
      mesh * seedLong (unscaledSeed a mesh ε) (seedLatticePoint o 1 v) := by
  simp [seedLong,unscaledSeed,seedLatticePoint]
  ring

private theorem seedShort_unscaled (a : SeedData) (o : Point) (mesh ε : ℝ) (v : Vertex) :
    seedShort a (seedLatticePoint o mesh v) =
      mesh * seedShort (unscaledSeed a mesh ε) (seedLatticePoint o 1 v) := by
  simp [seedShort,unscaledSeed,seedLatticePoint]
  ring

theorem seedCut_unscaled (W : Finset Vertex) (o : Point) (a : SeedData) {mesh ε : ℝ}
    (hm : 0 < mesh) :
    seedCut W o mesh ε a = seedCut W o 1 0 (unscaledSeed a mesh ε) := by
  ext v
  simp only [seedCut,Finset.mem_filter,seedLong_unscaled a o mesh ε v,seedShort_unscaled a o mesh ε v]
  have h {x y : ℝ} : x < mesh*y ↔ x/mesh < y := by
    rw [mul_comm mesh y]
    exact (div_lt_iff₀ hm).symm
  have h' {x y : ℝ} : mesh*x < y ↔ x < y/mesh := by
    simpa only [mul_comm mesh x] using (lt_div_iff₀ hm).symm
  simp only [h,h',unscaledSeed,mul_zero,add_zero,sub_zero]

theorem seedGateCrossing_unscaled (o : Point) (a : SeedData) {mesh ε : ℝ}
    (hm : 0 < mesh) (l : List Dart) :
    SeedGateCrossing o mesh ε a l ↔ SeedGateCrossing o 1 0 (unscaledSeed a mesh ε) l := by
  unfold SeedGateCrossing
  apply exists_congr
  intro first
  apply exists_congr
  intro last
  rw [seedLong_unscaled a o mesh ε first.tail,seedLong_unscaled a o mesh ε last.head]
  have h {x y : ℝ} : x ≤ mesh*y ↔ x/mesh ≤ y := by
    rw [mul_comm mesh y]
    exact (div_le_iff₀ hm).symm
  have h' {x y : ℝ} : mesh*x ≤ y ↔ x ≤ y/mesh := by
    simpa only [mul_comm mesh x] using (le_div_iff₀ hm).symm
  simp only [h,h',unscaledSeed,mul_zero,add_zero,sub_zero]

/-- Converting units preserves the actual crossing count pointwise. -/
theorem seedCrossings_card_unscaled (W : Finset Vertex) (o : Point) (a : SeedData) {mesh ε : ℝ}
    (hm : 0 < mesh) (ω : Config) :
    (seedCrossings W o mesh ε a ω).card =
      (seedCrossings W o 1 0 (unscaledSeed a mesh ε) ω).card := by
  classical
  unfold seedCrossings
  generalize seedCut_unscaled W o a (ε := ε) hm = h
  generalize seedCut W o mesh ε a = cut at h ⊢
  rw [h]
  exact congrArg Finset.card (Finset.filter_congr fun a _ ↦ seedGateCrossing_unscaled o _ hm (a.trace ω))

/-- The effective seed has positive transverse width and keeps the
strict elongation after converting to physical units. -/
theorem unscaledSeed_geometry (a : SeedData) {δ mesh ε : ℝ}
    (ha : a ∈ seedDomain δ) (hm : 0 < mesh) (he : 0 < ε)
    (hAspect : (1 + δ/2) * (seedHeight a + 4*ε) ≤ seedWidth a - 4*ε) :
    0 < seedHeight (unscaledSeed a mesh ε) ∧
      (1+δ/2) * seedHeight (unscaledSeed a mesh ε) ≤ seedWidth (unscaledSeed a mesh ε) := by
  have hh : 0 ≤ seedHeight a := ha.2.2.2.1
  have hHeight : seedHeight (unscaledSeed a mesh ε) = (seedHeight a + 4*ε)/mesh := by
    unfold seedHeight unscaledSeed
    dsimp
    ring
  have hWidth : seedWidth (unscaledSeed a mesh ε) = (seedWidth a - 4*ε)/mesh := by
    unfold seedWidth unscaledSeed
    dsimp
    ring
  rw [hHeight,hWidth,← mul_div_assoc]
  exact ⟨div_pos (by linarith) hm,div_le_div_of_nonneg_right hAspect hm.le⟩

/-- Bounds in lattice units for the exact seed used as the initial
rectangle of the prolongation. These hold uniformly over all selected
templates at the finer index. -/
theorem unscaledSeed_width_height_regular_mesh (u : ℕ) (a : SeedData) {δ : ℝ}
    (ha : a ∈ seedDomain δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let A := unscaledSeed a (regularSeedMesh u) (δ/128)
    δ / 24 * (2 : ℝ)^u ≤ seedHeight A ∧ seedHeight A ≤ 44*(2 : ℝ)^u ∧
      (5/8 : ℝ)*(2 : ℝ)^u ≤ seedWidth A ∧ seedWidth A ≤ 44*(2 : ℝ)^u := by
  intro A
  let r : ℝ := 2^u
  have hr : 0 < r := by dsimp [r]; positivity
  have hh₀ : 0 ≤ seedHeight a := ha.2.2.2.1
  have hw₀ : (1/2 : ℝ) ≤ seedWidth a := ha.2.2.1
  have hBox := ha.1
  have hShortLow : (-16 : ℝ) ≤ a.2.2.1 := hBox.1.2.2.1
  have hShortHigh : a.2.2.2 ≤ (16 : ℝ) := hBox.2.2.2.2
  have hLongLow : (-16 : ℝ) ≤ a.2.1.1 := hBox.1.2.1.1
  have hLongHigh : a.2.1.2 ≤ (16 : ℝ) := hBox.2.2.1.2
  have hh₁ : seedHeight a ≤ 32 := by unfold seedHeight; linarith
  have hw₁ : seedWidth a ≤ 32 := by unfold seedWidth; linarith
  have hH : seedHeight A = ((seedHeight a + δ/32)*(4/3))*r := by
    dsimp [A,seedHeight,unscaledSeed,regularSeedMesh]
    change (a.2.2.2 + 2*(δ/128))/(3/(4*r)) - (a.2.2.1 - 2*(δ/128))/(3/(4*r)) = _
    rw [div_div_eq_mul_div,div_div_eq_mul_div]
    ring
  have hW : seedWidth A = ((seedWidth a - δ/32)*(4/3))*r := by
    dsimp [A,seedWidth,unscaledSeed,regularSeedMesh]
    change (a.2.1.2 - 2*(δ/128))/(3/(4*r)) - (a.2.1.1 + 2*(δ/128))/(3/(4*r)) = _
    rw [div_div_eq_mul_div,div_div_eq_mul_div]
    ring
  rw [hH,hW]
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    apply mul_le_mul_of_nonneg_right _ hr.le
    linarith

end Lorentz.Geometry
