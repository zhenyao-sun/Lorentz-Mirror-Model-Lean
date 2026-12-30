import LorentzMirror.Homogenization.PhysicalFluxAffineCoreLimit

open Filter
open scoped Classical BigOperators Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d B : ℕ} [NeZero B]

/-- Exact indexing of all states in a finite union of hierarchy cells,
preserving direction and the fixed site offset in each cell. -/
noncomputable def fluxCellStates (Q : Finset (Site d)) : Finset (State d) :=
  (Q ×ˢ (Finset.univ : Finset (WalkCellPort d B))).image
    (fun (qa : Site d × WalkCellPort d B) => walkCellState qa.1 qa.2)

theorem mem_fluxCellStates (Q : Finset (Site d)) (t : State d) :
    t ∈ fluxCellStates (B := B) Q ↔ walkCellIndex B t.1 ∈ Q := by
  constructor
  · intro ht
    obtain ⟨⟨q,a⟩,hqa,rfl⟩ := Finset.mem_image.mp ht
    simpa only [walkCellState,walkCellIndex_site] using (Finset.mem_product.mp hqa).1
  · intro ht
    exact Finset.mem_image.mpr ⟨⟨walkCellIndex B t.1,walkStateCellPort B t⟩,
      Finset.mem_product.mpr ⟨ht,Finset.mem_univ _⟩,walkCellState_reconstruct t⟩

theorem fluxCellStates_sum {E : Type*} [AddCommMonoid E]
    (Q : Finset (Site d)) (f : State d → E) :
    ∑ t ∈ fluxCellStates (B := B) Q, f t =
      ∑ a : WalkCellPort d B, ∑ q ∈ Q, f (shiftState (cellOffset B q) (walkCellState 0 a)) := by
  unfold fluxCellStates
  rw [Finset.sum_image]
  · rw [Finset.sum_product,Finset.sum_comm]
    simp only [walkCellState_shift,add_zero]
  · intro qa _ re _ he
    apply Prod.ext
    · simpa only [walkCellState,walkCellIndex_site] using
        congrArg (fun t : State d => walkCellIndex B t.1) he
    · simpa only [walkStateCellPort_cellState] using congrArg (walkStateCellPort B) he

/-- This equality lets the actual compact core sum use the spatial
mesh without enlarging the support of a coefficient. -/
theorem fluxCoreSum_eq_cellPortSum {E : Type*} [AddCommMonoid E]
    (W Q : Finset (Site d)) (f : State d → E)
    (hW : ∀ a, a.1 ∉ W → f a = 0)
    (hQ : ∀ a, walkCellIndex B a.1 ∉ Q → f a = 0) :
    ∑ a ∈ W ×ˢ (Finset.univ : Finset (Port d)), f a =
      ∑ a : WalkCellPort d B, ∑ q ∈ Q, f (shiftState (cellOffset B q) (walkCellState 0 a)) := by
  rw [← fluxCellStates_sum]
  let S := W ×ˢ (Finset.univ : Finset (Port d))
  let T := fluxCellStates (B := B) Q
  have hS : ∑ a ∈ S, f a = ∑ a ∈ S ∪ T, f a := by
    apply Finset.sum_subset Finset.subset_union_left
    intro a _ ha
    apply hW a
    exact fun h => ha (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩)
  have hT : ∑ a ∈ T, f a = ∑ a ∈ S ∪ T, f a := by
    apply Finset.sum_subset Finset.subset_union_right
    intro a _ ha
    exact hQ a (fun h => ha ((mem_fluxCellStates (B := B) Q a).mpr h))
  exact hS.trans hT.symm

/-- Exact finite aggregation of the same-field one-port limits. -/
theorem tendsto_fluxCoreSum_of_cellPortLimits
    (ε : ℕ → ℝ) (W Q : ℕ → Finset (Site d)) (f : ℕ → State d → ℂ)
    (hW : ∀ n a, a.1 ∉ W n → f n a = 0)
    (hQ : ∀ n a, walkCellIndex B a.1 ∉ Q n → f n a = 0)
    (F : WalkCellPort d B → ℂ)
    (hF : ∀ a : WalkCellPort d B, Tendsto (fun n =>
      ((ε n)^d : ℝ) • ∑ q ∈ Q n, f n (shiftState (cellOffset B q) (walkCellState 0 a)))
      atTop (𝓝 ((((B : ℝ)^d)⁻¹ : ℝ) • F a))) :
    Tendsto (fun n => ((ε n)^d : ℝ) • ∑ a ∈ W n ×ˢ (Finset.univ : Finset (Port d)), f n a)
      atTop (𝓝 ((((B : ℝ)^d)⁻¹ : ℝ) • ∑ a, F a)) := by
  simp_rw [fluxCoreSum_eq_cellPortSum (B := B) _ _ _ (hW _) (hQ _),Finset.smul_sum]
  exact tendsto_finset_sum _ (fun a _ => by simpa only [Finset.smul_sum] using hF a)

end LorentzMirror.Homogenization
