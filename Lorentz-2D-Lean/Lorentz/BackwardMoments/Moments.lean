module

public import Lorentz.BackwardMoments.LocalEvents
public import Lorentz.BackwardMoments.OuterPacking
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.BackwardMoments

open MeasureTheory Classical

noncomputable def selectedCount (u cap : ℕ) (ω : Config)
    (picker : RankPicker := infixPicker) : ℝ :=
  (selectedRanks u cap ω picker).card

noncomputable def survivorCount (u v cap : ℕ) (ω : Config)
    (picker : RankPicker := infixPicker) : ℝ :=
  (survivors u v cap ω picker).card

noncomputable def squareCount (u v cap : ℕ) (ω : Config)
    (picker : RankPicker := infixPicker) : ℝ :=
  ∑ a : CutStub (outerCut v), (multiplicity u v cap ω a picker : ℝ)^2

noncomputable def mark (P : Prop) : ℝ := @ite ℝ P (Classical.propDecidable P) 1 0

private theorem mark_mul (P Q : Prop) : mark P * mark Q = mark (P ∧ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [mark, hP, hQ]

private theorem sum_mark_of_unique {α : Type*} [Fintype α] (P : α → Prop)
    (hu : ∀ a b, P a → P b → a = b) : (∑ a, mark (P a)) = mark (∃ a, P a) := by
  by_cases he : ∃ a, P a
  · obtain ⟨a, ha⟩ := he
    rw [Finset.sum_eq_single a]
    · simp [mark, ha, show ∃ b, P b from ⟨a, ha⟩]
    · intro b _ hba
      exact ite_eq_right (fun hb => hba (hu b a hb ha))
    · simp
  · simp [mark, not_exists.mp he]

private theorem card_filter_eq_sum_mark {α : Type*} [Fintype α] (P : α → Prop) :
    ((Finset.univ.filter P).card : ℝ) = ∑ a, mark (P a) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : P a <;> simp [mark, h]

private theorem selectedCount_eq (u cap : ℕ) (ω : Config)
    (picker : RankPicker := infixPicker) :
    selectedCount u cap ω picker = ∑ i : Fin cap, mark (picker.selects u cap ω i) :=
  card_filter_eq_sum_mark _

private theorem survivorCount_eq (u v cap : ℕ) (ω : Config)
    (picker : RankPicker := infixPicker) :
    survivorCount u v cap ω picker = ∑ i : Fin cap, mark (rankSurvives u v cap ω i picker) :=
  card_filter_eq_sum_mark _

private theorem multiplicity_eq (u v cap : ℕ) (ω : Config) (a : CutStub (outerCut v))
    (picker : RankPicker := infixPicker) :
    (multiplicity u v cap ω a picker : ℝ) = ∑ i : Fin cap, mark (belongs u v cap ω i a picker) :=
  card_filter_eq_sum_mark _

theorem survivorCount_eq_sum_multiplicity (u v cap : ℕ) (ω : Config)
    (picker : RankPicker := infixPicker) :
    survivorCount u v cap ω picker = ∑ a : CutStub (outerCut v), (multiplicity u v cap ω a picker : ℝ) := by
  simp only [multiplicity_eq, survivorCount_eq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    (sum_mark_of_unique _ (fun _ _ ha hb => belongs_unique (i := i) ha hb)).symm

theorem squareCount_eq_sum_collision (u v cap : ℕ) (ω : Config)
    (picker : RankPicker := infixPicker) :
    squareCount u v cap ω picker =
      ∑ i : Fin cap, ∑ j : Fin cap, mark (ω ∈ rankCollision u v cap i j picker) := by
  unfold squareCount
  simp only [multiplicity_eq, pow_two, Finset.sum_mul, Finset.mul_sum, mark_mul]
  calc
    _ = ∑ i : Fin cap, ∑ j : Fin cap, ∑ a : CutStub (outerCut v),
        mark (belongs u v cap ω i a picker ∧ belongs u v cap ω j a picker) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => congrArg _ (propext and_comm)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact sum_mark_of_unique _ fun _ _ ha hb => belongs_unique (i := i) ha.1 hb.1

private theorem mark_eq_indicator (E : Set Config) :
    (fun ω => mark (ω ∈ E)) = E.indicator (fun _ => (1 : ℝ)) := by
  funext ω
  by_cases h : ω ∈ E <;> simp [mark, h]

private theorem integrable_mark {μ : Measure Config} [IsFiniteMeasure μ]
    {E : Set Config} (hE : MeasurableSet E) : Integrable (fun ω => mark (ω ∈ E)) μ := by
  rw [mark_eq_indicator E]
  exact (integrable_const _).indicator hE

private theorem integral_mark {μ : Measure Config} {E : Set Config} (hE : MeasurableSet E) :
    (∫ ω, mark (ω ∈ E) ∂μ) = μ.real E := by
  rw [mark_eq_indicator E]
  exact integral_indicator_one hE

private theorem integrable_survivorMark (μ : Measure Config) [IsFiniteMeasure μ]
    (u v cap : ℕ) (i : Fin cap) (picker : RankPicker := infixPicker) : Integrable (fun ω => mark (rankSurvives u v cap ω i picker)) μ :=
  integrable_mark (measurableSet_rankSurvives u v cap i picker)

private theorem integrable_collisionRow (μ : Measure Config) [IsFiniteMeasure μ]
    (u v cap : ℕ) (i : Fin cap) (picker : RankPicker := infixPicker) :
    Integrable (fun ω => ∑ j : Fin cap, mark (ω ∈ rankCollision u v cap i j picker)) μ :=
  integrable_finsetSum _ fun j _ => integrable_mark (measurableSet_rankCollision u v cap i j picker)

theorem integrable_survivorCount (μ : Measure Config) [IsFiniteMeasure μ] (u v cap : ℕ)
    (picker : RankPicker := infixPicker) :
    Integrable (fun ω => survivorCount u v cap ω picker) μ := by
  simp_rw [survivorCount_eq]
  exact integrable_finsetSum _ fun i _ => integrable_survivorMark μ u v cap i picker

theorem integrable_squareCount (μ : Measure Config) [IsFiniteMeasure μ] (u v cap : ℕ)
    (picker : RankPicker := infixPicker) :
    Integrable (fun ω => squareCount u v cap ω picker) μ := by
  simp_rw [squareCount_eq_sum_collision]
  exact integrable_finsetSum _ fun i _ => integrable_collisionRow μ u v cap i picker

theorem mean_survivorCount_ge (μ : Measure Config) [IsFiniteMeasure μ] (u v cap : ℕ) {ε : ℝ} {picker : RankPicker}
    (hloss : ∀ i : Fin cap, μ.real (rankLoss u v cap i picker) ≤ ε) :
    (∫ ω, selectedCount u cap ω picker ∂μ) - (cap : ℝ) * ε ≤
      ∫ ω, survivorCount u v cap ω picker ∂μ := by
  have hseed (i : Fin cap) := measurableSet_selected u cap i picker
  have hsub (i : Fin cap) : {ω | rankSurvives u v cap ω i picker} ⊆ {ω | picker.selects u cap ω i} := by
    rintro ω ⟨a, ha⟩
    exact ha.2.1
  have hseedInt (i : Fin cap) : Integrable (fun ω => mark (picker.selects u cap ω i)) μ :=
    integrable_mark (hseed i)
  have hseedEq : (∫ ω, selectedCount u cap ω picker ∂μ) =
      ∑ i : Fin cap, μ.real {ω | picker.selects u cap ω i} := by
    simp_rw [selectedCount_eq]
    rw [integral_finsetSum _ (fun i _ => hseedInt i)]
    exact Finset.sum_congr rfl fun i _ => integral_mark (hseed i)
  have hsurvEq : (∫ ω, survivorCount u v cap ω picker ∂μ) =
      ∑ i : Fin cap, μ.real {ω | rankSurvives u v cap ω i picker} := by
    simp_rw [survivorCount_eq]
    rw [integral_finsetSum _ (fun i _ => integrable_survivorMark μ u v cap i picker)]
    exact Finset.sum_congr rfl fun i _ => integral_mark (measurableSet_rankSurvives u v cap i picker)
  rw [hseedEq, hsurvEq]
  have hterm (i : Fin cap) : μ.real {ω | picker.selects u cap ω i} ≤
      μ.real {ω | rankSurvives u v cap ω i picker} + ε := by
    have he := measureReal_sdiff (μ := μ) (hsub i) (measurableSet_rankSurvives u v cap i picker)
    change μ.real (rankLoss u v cap i picker) = _ at he
    linarith [hloss i]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin cap))) (fun i _ => hterm i)
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

theorem mean_squareCount_le (μ : Measure Config) [IsProbabilityMeasure μ]
    (u v cap : ℕ) {ε : ℝ} {picker : RankPicker} (hε : 0 ≤ ε)
    (hcollision : ∀ i j : Fin cap, i ≠ j → μ.real (rankCollision u v cap i j picker) ≤ ε) :
    (∫ ω, squareCount u v cap ω picker ∂μ) ≤ cap + (cap : ℝ)^2 * ε := by
  simp_rw [squareCount_eq_sum_collision]
  rw [integral_finsetSum _ (fun i _ => integrable_collisionRow μ u v cap i picker)]
  have hrow (i : Fin cap) :
      (∫ ω, ∑ j : Fin cap, mark (ω ∈ rankCollision u v cap i j picker) ∂μ) ≤ 1 + (cap : ℝ) * ε := by
    rw [integral_finsetSum _ (fun j _ => integrable_mark (measurableSet_rankCollision u v cap i j picker))]
    simp_rw [integral_mark (measurableSet_rankCollision u v cap i _ picker)]
    calc
      _ ≤ ∑ j : Fin cap, (mark (i = j) + ε) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : i = j
        · have hh : μ.real (rankCollision u v cap i j picker) ≤ 1 := measureReal_le_one
          simpa only [mark, ite_eq_left h] using hh.trans (by linarith)
        · simpa only [mark, ite_eq_right h, zero_add] using hcollision i j h
      _ = _ := by
        rw [Finset.sum_add_distrib, sum_mark_of_unique _ (fun j k hj hk => hj.symm.trans hk)]
        simp [mark]
  calc
    _ ≤ ∑ _i : Fin cap, (1 + (cap : ℝ) * ε) := Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Pointwise Cauchy–Schwarz charges the number of occupied outer paths
to the canonical packing number. -/
theorem survivorCount_sq_le_packing_mul (u v cap : ℕ) (huv : u ≤ v) (ω : Config)
    (picker : RankPicker := infixPicker) :
    survivorCount u v cap ω picker ^ 2 ≤ (scalePacking ω v : ℝ) * squareCount u v cap ω picker := by
  let S := occupiedTerminals u v cap ω picker
  let N (a : CutStub (outerCut v)) := (multiplicity u v cap ω a picker : ℝ)
  have h₁ : survivorCount u v cap ω picker = ∑ a ∈ S, N a := by
    rw [survivorCount_eq_sum_multiplicity u v cap ω picker]
    simp only [S, occupiedTerminals, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : 0 < multiplicity u v cap ω a picker
    · simp [h, N]
    · simp [N, Nat.eq_zero_of_not_pos h]
  have h₂ : squareCount u v cap ω picker = ∑ a ∈ S, N a ^ 2 := by
    simp only [squareCount, S, occupiedTerminals, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : 0 < multiplicity u v cap ω a picker
    · simp [h, N]
    · simp [Nat.eq_zero_of_not_pos h]
  calc
    _ ≤ (S.card : ℝ) * squareCount u v cap ω picker := by
      rw [h₁, h₂]
      exact sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (occupiedTerminals_le_packing u v cap huv ω picker)) (by unfold squareCount; positivity)

end Lorentz.BackwardMoments
