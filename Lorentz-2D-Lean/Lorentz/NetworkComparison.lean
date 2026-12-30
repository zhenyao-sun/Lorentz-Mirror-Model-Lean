module

public import Lorentz.Network

@[expose] public section

namespace Lorentz.Network

/-- Join networks on the same free labels while keeping their wire names disjoint. -/
def Graph.join (C : Graph V Ec) (D : Graph V Ed) : Graph V (Ec ⊕ Ed) :=
  Sum.elim C D

@[simp] theorem energy_join [Fintype Ec] [Fintype Ed]
    (C : Graph V Ec) (D : Graph V Ed) (u : V → ℝ) :
    energy (C.join D) u = energy C u + energy D u := by
  simp [energy, Graph.join, Fintype.sum_sum_type]

@[simp] theorem variationEnergy_join [Fintype Ec] [Fintype Ed]
    (C : Graph V Ec) (D : Graph V Ed) (f : V → ℝ) :
    variationEnergy (C.join D) f = variationEnergy C f + variationEnergy D f := by
  simp [variationEnergy, Graph.join, Fintype.sum_sum_type]

@[simp] theorem firstVariation_join [Fintype Ec] [Fintype Ed]
    (C : Graph V Ec) (D : Graph V Ed) (u f : V → ℝ) :
    firstVariation (C.join D) u f = firstVariation C u f + firstVariation D u f := by
  simp [firstVariation, Graph.join, Fintype.sum_sum_type]

@[simp] theorem form_join [Fintype Ec] [Fintype Ed]
    (C : Graph V Ec) (D : Graph V Ed) (u f : V → ℝ) :
    form (C.join D) u f = form C u f + form D u f := by
  simp [form, Graph.join, Fintype.sum_sum_type]

/-- Subtract the Euler equations for networks with a common part. -/
theorem comparison_identity [Fintype Ec] [Fintype E0] [Fintype E1]
    (C : Graph V Ec) (D₀ : Graph V E0) (D₁ : Graph V E1) {u₀ u₁ : V → ℝ}
    (h₀ : IsHarmonic (C.join D₀) u₀) (h₁ : IsHarmonic (C.join D₁) u₁) (f : V → ℝ) :
    form (C.join D₁) (fun v => u₁ v - u₀ v) f =
      firstVariation D₀ u₀ f - firstVariation D₁ u₀ f := by
  rw [form_sub, h₁ f, firstVariation_join]
  have he := h₀ f
  rw [firstVariation_join] at he
  linarith

/-- Deterministic stability under replacing wires. The localized comparison
estimates bound the changed-wire energies on the old labels and their
homogeneous energy on the label correction. -/
theorem comparison_energy_le [Fintype Ec] [Fintype E0] [Fintype E1]
    (C : Graph V Ec) (D₀ : Graph V E0) (D₁ : Graph V E1) {u₀ u₁ : V → ℝ}
    (h₀ : IsHarmonic (C.join D₀) u₀) (h₁ : IsHarmonic (C.join D₁) u₁)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hE₀ : energy D₀ u₀ ≤ A) (hE₁ : energy D₁ u₀ ≤ K * A)
    (hD₀ : variationEnergy D₀ (fun v => u₁ v - u₀ v) ≤
      K * variationEnergy (C.join D₁) (fun v => u₁ v - u₀ v)) :
    variationEnergy (C.join D₁) (fun v => u₁ v - u₀ v) ≤ 4 * K * A := by
  let f : V → ℝ := fun v => u₁ v - u₀ v
  let X := variationEnergy (C.join D₁) f
  change X ≤ 4 * K * A
  have hX : 0 ≤ X := variationEnergy_nonneg _ _
  have hD₁ : variationEnergy D₁ f ≤ X := by
    unfold X
    rw [variationEnergy_join]
    linarith [variationEnergy_nonneg C f]
  have hB₀ : firstVariation D₀ u₀ f ^ 2 ≤ K * A * X := by
    calc
      _ ≤ energy D₀ u₀ * variationEnergy D₀ f := firstVariation_sq_le D₀ u₀ f
      _ ≤ A * (K * X) := mul_le_mul hE₀ hD₀ (variationEnergy_nonneg _ _) hA
      _ = _ := by ring
  have hB₁ : firstVariation D₁ u₀ f ^ 2 ≤ K * A * X :=
    (firstVariation_sq_le D₁ u₀ f).trans
      (mul_le_mul hE₁ hD₁ (variationEnergy_nonneg _ _) (mul_nonneg hK hA))
  have he := comparison_identity C D₀ D₁ h₀ h₁ f
  rw [form_self] at he
  change X = _ at he
  have hXsq : X ^ 2 ≤ 4 * K * A * X := by
    calc
      X ^ 2 = (firstVariation D₀ u₀ f - firstVariation D₁ u₀ f) ^ 2 :=
        congrArg (fun t : ℝ => t ^ 2) he
      _ ≤ 2 * (firstVariation D₀ u₀ f ^ 2 + firstVariation D₁ u₀ f ^ 2) := by
        nlinarith [sq_nonneg (firstVariation D₀ u₀ f + firstVariation D₁ u₀ f)]
      _ ≤ 4 * K * A * X := by linarith only [hB₀, hB₁]
  by_cases hp : 0 < X
  · exact le_of_mul_le_mul_right (by nlinarith only [hXsq]) hp
  · have hz : X = 0 := le_antisymm (le_of_not_gt hp) hX
    rw [hz]
    positivity

/-- Eliminating a soft terminal leaf with penalty two leaves
conductance two thirds to its prescribed value. -/
theorem soft_terminal_identity (x u g : ℝ) :
    (x - u) ^ 2 + 2 * (u - g) ^ 2 =
      (2 / 3) * (x - g) ^ 2 + 3 * (u - (x + 2 * g) / 3) ^ 2 := by
  ring

theorem soft_terminal_minimum (x g : ℝ) :
    IsLeast (Set.range (fun u : ℝ => (x - u) ^ 2 + 2 * (u - g) ^ 2))
      ((2 / 3) * (x - g) ^ 2) := by
  constructor
  · refine ⟨(x + 2 * g) / 3, ?_⟩
    dsimp only
    rw [soft_terminal_identity]
    simp
  · rintro _ ⟨u, rfl⟩
    dsimp only
    rw [soft_terminal_identity]
    linarith [sq_nonneg (u - (x + 2 * g) / 3)]

/-- The Euler drift at an active head is half the weak connection
current. With distinct connection IDs, summing its square costs at most
one quarter of the conductance times the total energy. -/
theorem weak_drift_sq_le [Fintype E] [Fintype A] (G : Graph V E) (conn : A ↪ E)
    (u : V → ℝ) (drift : A → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ∀ x, (G (conn x)).weight = ε)
    (hd : ∀ x, drift x = -(ε / 2) * (G (conn x)).step u) :
    (∑ x, drift x ^ 2) ≤ (ε / 4) * energy G u := by
  classical
  calc
    _ = (ε / 4) * ∑ x, (G (conn x)).weight * (G (conn x)).step u ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hd, hw]; ring
    _ = (ε / 4) * ∑ e ∈ Finset.univ.map conn, (G e).weight * (G e).step u ^ 2 := by
      rw [Finset.sum_map]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ =>
        mul_nonneg (G e).weight_nonneg (sq_nonneg _)) (by positivity)

end Lorentz.Network
