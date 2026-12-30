module

public import Lorentz.ExactTubeParameters
public import Lorentz.NominatedSeedEstimate

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Geometry RectangleElongation ExactTubeParameters MeasureTheory

noncomputable def nominatedSeedProjectedBox (b : ℕ) : ProjectedBox :=
  let L : ℝ := (2 : ℝ) ^ (b + 12)
  let W : ℝ := (2 : ℝ) ^ (b - 8)
  ⟨-L-1/2,L+1/2,-W-1/2,W+1/2⟩

def nominatedSeedAxis : Axis → SeedData
  | .horizontal => axialDirection
  | .vertical => rotateSeed axialDirection

theorem nominatedSeedProjectedBox_dimensions (b : ℕ) (hb : 8 ≤ b) :
    let T := nominatedSeedProjectedBox b
    BoxBounds T (100*scale (b+7)) ∧ scale (b+7)/100000000 ≤ boxWidth T ∧
      boxWidth T ≤ 100*scale (b+7) ∧ scale (b+7)/32768 ≤ boxHeight T := by
  intro T
  have hL : (2 : ℝ)^(b+12) = 4096 * (2 : ℝ)^b := by rw [pow_add]; ring
  have hW : (2 : ℝ)^b = 256 * (2 : ℝ)^(b-8) := by
    conv_lhs => rw [show b = (b-8)+8 by omega, pow_add]
    ring
  have hS : scale (b+7) = 128 * (2 : ℝ)^b := by unfold scale; rw [pow_add]; ring
  have hP : (1 : ℝ) ≤ 2 ^ (b-8) := one_le_pow₀ (by norm_num)
  dsimp only [T, nominatedSeedProjectedBox, BoxBounds, boxWidth, boxHeight]
  rw [hL, hS, hW]
  exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
    by linarith, by linarith, by linarith⟩

theorem nominatedSeedProjectedBox_template (axis : Axis) (a : Vertex) (b : ℕ) :
    boxTemplate (nominatedSeedAxis axis)
      (shiftedBox (nominatedSeedAxis axis) a (nominatedSeedProjectedBox b)) =
    nominatedSeedStripTemplate axis a b 1 0 := by
  cases axis <;>
    simp [nominatedSeedAxis, nominatedSeedProjectedBox, nominatedSeedStripTemplate, boxTemplate,
      shiftedBox, axialBoxTemplate, axialBoxLimits, axialDirection, rotateSeed, Direction.step,
      seedLong, seedShort, Vertex.toPoint] <;>
    ring_nf <;> simp

/-- Any ambient enumeration of the shifted projected box gives a
lower bound for the count in the exact lattice seed strip. -/
theorem nominatedSeedProjectedBox_mean_le_strip
    (axis : Axis) (a : Vertex) (b : ℕ) (W : Finset Vertex) (q : ℝ) (hq : 0 < q ∧ q < 1) :
    boxMean q hq W (nominatedSeedAxis axis)
      (shiftedBox (nominatedSeedAxis axis) a (nominatedSeedProjectedBox b)) ≤
      ∫ ω, ((nominatedSeedCrossings axis a b ω).card : ℝ) ∂iidLaw q hq := by
  let S := nominatedSeedStrip axis a b
  let V := W ∪ S
  let dir := nominatedSeedAxis axis
  let box := shiftedBox dir a (nominatedSeedProjectedBox b)
  have hS : S ⊆ V := Finset.subset_union_right
  have he (ω : Config) :
      (crossingStarts (boxCut V dir box) (LeftGate dir box) (RightGate dir box) ω).card =
        (nominatedSeedCrossings axis a b ω).card := by
    rw [projected_crossing_card, nominatedSeedProjectedBox_template]
    have hCut : seedCut V (0,0) 1 0 (nominatedSeedStripTemplate axis a b 1 0) =
        seedCut S (0,0) 1 0 (nominatedSeedStripTemplate axis a b 1 0) := by
      have hA : seedCut V (0,0) 1 0 (nominatedSeedStripTemplate axis a b 1 0) = S := by
        cases axis
        · exact axialBoxTemplate_cut_of_contains V .east _ _ _ _ (by norm_num) hS
        · exact axialBoxTemplate_cut_of_contains V .north _ _ _ _ (by norm_num) hS
      have hB : seedCut S (0,0) 1 0 (nominatedSeedStripTemplate axis a b 1 0) = S := by
        cases axis
        · exact axialBoxTemplate_cut .east _ _ _ _ (by norm_num)
        · exact axialBoxTemplate_cut .north _ _ _ _ (by norm_num)
      exact hA.trans hB.symm
    refine Eq.trans ?_ (nominatedSeedStripTemplate_card axis a b (mesh := 1) (ε := 0) (by norm_num) ω)
    unfold seedCrossings
    rw [hCut, show (0 : Point) = (0,0) from Prod.ext rfl rfl]
  refine (boxMean_window_mono q hq (Finset.subset_union_left : W ⊆ V) dir box).trans_eq ?_
  unfold boxMean
  exact integral_congr_ae (ae_of_all _ fun ω ↦ congrArg (fun n : ℕ ↦ (n : ℝ)) (he ω))

/-- The common exact axial theorem, specialized to both physical seed
strips. This specialization requires an exponent-one regular source
index; the exact fixed-ratio conversion to the tile scale is included. -/
theorem exists_nominated_seedStrip_means_of_regular_source (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ b, 8 ≤ b →
      RegularOne (κ q hq) (b + 7) → K ≤ κ q hq (b + 7) →
      ∀ (a : Vertex) (axis : Axis),
        c * κ q hq b ≤ ∫ ω, ((nominatedSeedCrossings axis a b ω).card : ℝ) ∂iidLaw q hq := by
  obtain ⟨out,K,R,ho,hK,hR,hMean⟩ := exists_translated_axial_box_means q hq
  refine ⟨out / 128, K, by positivity, hK,?_⟩
  intro b hb hReg hLarge a axis
  obtain ⟨hBounds, hWidth₁,hWidth₂,hHeight⟩ := nominatedSeedProjectedBox_dimensions b hb
  have hDir : nominatedSeedAxis axis = axialDirection ∨ nominatedSeedAxis axis = rotateSeed axialDirection := by
    cases axis <;> simp [nominatedSeedAxis]
  have hBack := hReg b (by omega)
  rw [pow_add] at hBack
  have hBack' : κ q hq b ≤ 128 * κ q hq (b + 7) := by
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 ^ b by positivity)).mp
    norm_num [mul_assoc, mul_left_comm, mul_comm] at hBack ⊢
    exact hBack
  have hRate : out / 128 * κ q hq b ≤ out * κ q hq (b + 7) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 128)]
    have h := mul_le_mul_of_nonneg_left hBack' ho.le
    linarith
  exact hRate.trans ((hMean (b+7) hReg hLarge _ hBounds hWidth₁ hWidth₂ hHeight _ hDir a).trans
    (nominatedSeedProjectedBox_mean_le_strip axis a b _ q hq))

end Lorentz.ArmCollisionSums
