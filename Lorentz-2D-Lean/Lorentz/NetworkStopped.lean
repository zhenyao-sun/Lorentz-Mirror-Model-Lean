module

public import Lorentz.NetworkFold
public import Lorentz.NetworkScore

@[expose] public section

namespace Lorentz.Network

/-- A dominating event for a fixed directed start in one dyadic bin.
The small endpoint resistance case uses an outward excursion followed
by a return. The other case uses the voltage to ground. -/
def incidenceBinEvent {V : Type*} (P : Set V) (R : V → V → ℝ) (a : V)
    (z Y r g : ℝ) : Prop :=
  (r ≤ Y / 256 ∧ r ≤ z / 128 ∧ ∃ y ∈ P, z / 64 ≤ R a y) ∨ z / 512 ≤ g

noncomputable def eventWeight (P : Prop) (x : ℝ) : ℝ := by
  classical
  exact if P then x else 0

/-- Charge both fixed starts when the endpoint resistance is small.
Otherwise the split ground-voltage identity supplies a start from
which the smaller squared step can be charged. -/
theorem responseCharge_dominated_by_incidence_bin {V : Type*}
    (P : Set V) (R : V → V → ℝ) (a b : V)
    {z Y r g₁ g₂ I J : ℝ} (hz : 64 ≤ z) (hY : z ≤ Y) (hbin : Y ≤ 2 * z)
    (hsplit : r = g₁ + g₂)
    (hfold₁ : ∃ y ∈ P, Y ≤ 32 * (1 + R a y))
    (hfold₂ : ∃ y ∈ P, Y ≤ 32 * (1 + R b y)) :
    responseCharge Y r I J ≤ 4 * z *
      (eventWeight (incidenceBinEvent P R a z Y r g₁) (I ^ 2) +
       eventWeight (incidenceBinEvent P R b z Y r g₂) (J ^ 2)) := by
  classical
  unfold eventWeight
  have hz₀ : 0 ≤ z := by linarith
  have hY₀ : 0 ≤ Y := hz₀.trans hY
  have hI : 0 ≤ I ^ 2 := sq_nonneg _
  have hJ : 0 ≤ J ^ 2 := sq_nonneg _
  have hmin₀ : 0 ≤ min (I ^ 2) (J ^ 2) := le_min hI hJ
  by_cases hr : r ≤ Y / 256
  · obtain ⟨y, hy, hyR⟩ := hfold₁
    obtain ⟨w, hw, hwR⟩ := hfold₂
    have hr' : r ≤ z / 128 := by linarith
    have ha : incidenceBinEvent P R a z Y r g₁ :=
      Or.inl ⟨hr, hr', y, hy, by linarith⟩
    have hb : incidenceBinEvent P R b z Y r g₂ :=
      Or.inl ⟨hr, hr', w, hw, by linarith⟩
    simp only [responseCharge, ite_eq_left hr, ite_eq_left ha, ite_eq_left hb]
    have hmin := mul_le_mul_of_nonneg_left
      (show min (I ^ 2) (J ^ 2) ≤ I ^ 2 + J ^ 2 from (min_le_left _ _).trans (by linarith)) hY₀
    have hprod := mul_le_mul_of_nonneg_right hbin (add_nonneg hI hJ)
    nlinarith only [hmin, hprod]
  · have hbigr : Y / 256 < r := lt_of_not_ge hr
    have hsome : z / 512 ≤ g₁ ∨ z / 512 ≤ g₂ := by
      by_contra h
      push Not at h
      linarith
    simp only [responseCharge, ite_eq_right hr, add_zero]
    have hbound (T : ℝ) (hT : min (I ^ 2) (J ^ 2) ≤ T) (hn : 0 ≤ T) :
        Y * min (I ^ 2) (J ^ 2) ≤ 4 * z * T := by
      calc
        _ ≤ Y * T := mul_le_mul_of_nonneg_left hT hY₀
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hn
    have hn (P₀ : Prop) (R₀ : ℝ) (hR₀ : 0 ≤ R₀) : 0 ≤ (if P₀ then R₀ else 0) := by
      split <;> positivity
    rcases hsome with ha | hb
    · rw [ite_eq_left (show incidenceBinEvent P R a z Y r g₁ from Or.inr ha)]
      exact (hbound _ (min_le_left _ _) hI).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (hn _ _ hJ)) (by positivity))
    · rw [ite_eq_left (show incidenceBinEvent P R b z Y r g₂ from Or.inr hb)]
      exact (hbound _ (min_le_right _ _) hJ).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (hn _ _ hI)) (by positivity))

/-- The bounded range below the first large bin costs only the
squared incoming steps. -/
theorem small_responseCharge_le {Y r I J : ℝ} (hY : 0 ≤ Y) (hsmall : Y ≤ 2048) :
    responseCharge Y r I J ≤ 4096 * (I ^ 2 + J ^ 2) := by
  have h₀ : 0 ≤ I ^ 2 + J ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h₁ : min (I ^ 2) (J ^ 2) ≤ I ^ 2 + J ^ 2 :=
    (min_le_left _ _).trans (le_add_of_nonneg_right (sq_nonneg _))
  have h₂ := mul_le_mul_of_nonneg_left h₁ hY
  have h₃ := mul_le_mul_of_nonneg_right hsmall h₀
  unfold responseCharge
  split <;> nlinarith only [h₂, h₃, h₀]

theorem weightedMean_sub_local [Fintype Ω] (mass f g : Ω → ℝ) :
    weightedMean mass (fun ω => f ω - g ω) =
      weightedMean mass f - weightedMean mass g := by
  simp [weightedMean, mul_sub, Finset.sum_sub_distrib]

/-- Finite-horizon conductance test. Each padded step preserves the
incoming-label mean. At an unfinished or unsuccessful stop it suffices
to bound the incident voltage drop by the total conductance. Thus the
argument also covers truncation before a terminal or return is reached. -/
theorem stopped_conductance_test [Fintype Ω] (mass : Ω → ℝ)
    (hmass : ∀ ω, 0 ≤ mass ω) (htotal : ∑ ω, mass ω ≤ 1)
    (X : ℕ → Ω → ℝ) (success : Ω → Bool) (tail head : Ω → ℝ) (n : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hstart : weightedMean mass (X 0) ≤ C / 2)
    (hstep : ∀ k < n, weightedMean mass (fun ω => X (k + 1) ω - X k ω) = 0)
    (hend : ∀ ω, X n ω = incomingLabel (tail ω) (head ω))
    (htail : ∀ ω, tail ω ≤ 1) (hhead : ∀ ω, 0 ≤ head ω)
    (hbound : ∀ ω, tail ω - head ω ≤ C)
    (hhit : ∀ ω, success ω = true → head ω = 1) :
    weightedMean mass (fun ω => if success ω then 1 else 0) ≤ C := by
  apply weighted_hit_le_conductance mass hmass htotal success (X n) hC
  · intro ω
    rw [hend]
    by_cases h : success ω = true
    · rw [ite_eq_left h, hhit ω h, incomingLabel]
      linarith only [htail ω]
    · rw [ite_eq_right h, incomingLabel]
      linarith only [hhead ω, hbound ω]
  · have h (j : ℕ) (hj : j ≤ n) : weightedMean mass (X j) ≤ C / 2 := by
      induction j with
      | zero => exact hstart
      | succ j ih =>
        have he := hstep j (by omega)
        rw [weightedMean_sub_local] at he
        linarith only [he, ih (by omega)]
    exact h n le_rfl

/-- Iterating the conditional chance of a successful loss block gives
the geometric tail for the successive stopped losses. -/
theorem loss_block_tail (p : ℕ → ℝ) (hp : p 0 ≤ 1)
    (hstep : ∀ k, p (k + 1) ≤ p k / 3) (k : ℕ) :
    p k ≤ (1 / 3 : ℝ) ^ k := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [pow_succ]
    exact (hstep k).trans (by linarith only [ih])

end Lorentz.Network
