import LorentzMirror.Escape.RootLate.FreshLongFlight

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d : ℕ} {ι : Type*}

/-- Each live word is weighted by a power of ζ, with one factor for
each transverse decision. Killed branches have zero mass. -/
noncomputable def freshTurnMoment (L : ExteriorLinks ι d) (p ζ : ℝ) :
    ℕ → (ι × Port d) → ℝ
  | 0, _ => 1
  | n+1, x => ∑ b, match L.move (x.1,b) with
      | none => 0
      | some y => freshScatter p x.2 b * (if b = x.2.opposite then 1 else ζ) *
          freshTurnMoment L p ζ n y

theorem freshTransverseProb_le {p : ℝ} (hp : 0 ≤ p) (hd : 0 < d) :
    freshTransverseProb d p ≤ p := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold freshTransverseProb
  apply (div_le_iff₀ (by linarith)).mpr
  nlinarith

private theorem scatter_turn_moment_le {p ζ : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hζ : 1 ≤ ζ) (a : Port d) :
    (∑ b, freshScatter p a b * (if b = a.opposite then 1 else ζ)) ≤ 1+p*(ζ-1) := by
  have hstraight : freshScatter p a a.opposite = 1-freshTransverseProb d p := by
    simpa using freshScatter_forward_eq_flight p a.opposite a.opposite
  let S := Finset.univ.erase a.opposite
  have hs : (∑ b ∈ S, freshScatter p a b) = freshTransverseProb d p := by
    have h := Finset.sum_erase_add Finset.univ (freshScatter p a) (Finset.mem_univ a.opposite)
    rw [freshScatter_row_sum,hstraight] at h
    linarith
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a.opposite)]
  change (∑ b ∈ S, freshScatter p a b * (if b = a.opposite then 1 else ζ)) +
    freshScatter p a a.opposite * (if a.opposite = a.opposite then 1 else ζ) ≤ _
  rw [Finset.sum_congr rfl (g := fun b => freshScatter p a b * ζ)
    (fun b hb => by rw [ite_eq_right (Finset.ne_of_mem_erase hb)]),
    ← Finset.sum_mul,hs,ite_eq_left rfl,mul_one,hstraight]
  have hle := freshTransverseProb_le hp.1 (Nat.zero_lt_of_lt a.1.isLt)
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hζ)]

/-- The true killed fresh law has the usual Bernoulli upper bound on
the generating function of its number of turns. -/
theorem freshTurnMoment_bounds (L : ExteriorLinks ι d) {p ζ : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hζ : 1 ≤ ζ) (n : ℕ) (x : ι × Port d) :
    freshTurnMoment L p ζ n x ∈ Set.Icc 0 ((1+p*(ζ-1))^n) := by
  have hζ0 := zero_le_one.trans hζ
  have hC : 0 ≤ 1+p*(ζ-1) := add_nonneg zero_le_one (mul_nonneg hp.1 (sub_nonneg.mpr hζ))
  induction n generalizing x with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ n ih =>
    rw [freshTurnMoment]
    constructor
    · apply Finset.sum_nonneg
      intro b _
      cases hm : L.move (x.1,b) with
      | none => simp [hm]
      | some y =>
        simp only [hm]
        exact mul_nonneg (mul_nonneg (freshScatter_nonneg hp _ _) (by split <;> positivity))
          (ih y).1
    · calc
        _ ≤ ∑ b, freshScatter p x.2 b * (if b = x.2.opposite then 1 else ζ) *
            (1+p*(ζ-1))^n := by
          apply Finset.sum_le_sum
          intro b _
          have hb : 0 ≤ freshScatter p x.2 b * (if b = x.2.opposite then 1 else ζ) :=
            mul_nonneg (freshScatter_nonneg hp _ _) (by split <;> positivity)
          cases hm : L.move (x.1,b) with
          | none => exact mul_nonneg hb (pow_nonneg hC _)
          | some y => exact mul_le_mul_of_nonneg_left (ih y).2 hb
        _ ≤ _ := by
          rw [← Finset.sum_mul,pow_succ']
          exact mul_le_mul_of_nonneg_right (scatter_turn_moment_le hp hζ _) (pow_nonneg hC _)


/-- The fresh probability of reaching a prescribed turn count while
still live in the next n decisions. Once reached, the event has
already occurred even if a later decision would kill the path. -/
noncomputable def freshTurnHit (L : ExteriorLinks ι d) (p : ℝ) :
    ℕ → ℕ → (ι × Port d) → ℝ
  | _, 0, _ => 1
  | 0, _+1, _ => 0
  | n+1, k+1, x => ∑ b, match L.move (x.1,b) with
      | none => 0
      | some y => freshScatter p x.2 b *
          freshTurnHit L p n (if b = x.2.opposite then k+1 else k) y

theorem freshTurnHit_le (L : ExteriorLinks ι d) {p ζ : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hζ : 1 ≤ ζ) (n k : ℕ) (x : ι × Port d) :
    freshTurnHit L p n k x ≤ (1+p*(ζ-1))^n/ζ^k := by
  let C := 1+p*(ζ-1)
  have hC : 1 ≤ C := le_add_of_nonneg_right (mul_nonneg hp.1 (sub_nonneg.mpr hζ))
  have hz0 : 0 ≤ ζ := zero_le_one.trans hζ
  have hz : 0 < ζ := zero_lt_one.trans_le hζ
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  induction n generalizing k x with
  | zero =>
    cases k with
    | zero => simp [freshTurnHit]
    | succ k => exact div_nonneg zero_le_one (pow_nonneg hz0 _)
  | succ n ih =>
    cases k with
    | zero => simpa [freshTurnHit,C] using (one_le_pow₀ hC : 1 ≤ C^(n+1))
    | succ k =>
      let z := C^n/ζ^(k+1)
      have hz' : 0 ≤ z := div_nonneg (pow_nonneg hC0 _) (pow_nonneg hz0 _)
      have hzturn : C^n/ζ^k = ζ*z := by
        dsimp [z]
        rw [pow_succ]
        field_simp [ne_of_gt hz]
      rw [freshTurnHit]
      calc
        _ ≤ ∑ b, freshScatter p x.2 b * (if b = x.2.opposite then 1 else ζ) * z := by
          apply Finset.sum_le_sum
          intro b _
          have hb := freshScatter_nonneg hp x.2 b
          cases hm : L.move (x.1,b) with
          | none =>
            simp only [hm]
            exact mul_nonneg (mul_nonneg hb (by split <;> positivity)) hz'
          | some y =>
            simp only [hm]
            by_cases he : b = x.2.opposite
            · simpa [he,z,C] using mul_le_mul_of_nonneg_left (ih (k+1) y) hb
            · have hi : freshTurnHit L p n k y ≤ ζ*z := by
                rw [← hzturn]
                exact ih k y
              simpa [he,mul_assoc] using mul_le_mul_of_nonneg_left hi hb
        _ ≤ C*z := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (scatter_turn_moment_le hp hζ _) hz'
        _ = _ := by
          change C*(C^n/ζ^(k+1)) = C^(n+1)/ζ^(k+1)
          rw [← mul_div_assoc,← pow_succ']

/-- Sum the turn-cap cost over the actual, unnormalized seed masses. -/
theorem weighted_freshTurnHit_le {J : Type*} (seeds : Finset J)
    (L : ExteriorLinks ι d) {p ζ : ℝ} (hp : p ∈ Set.Icc 0 1) (hζ : 1 ≤ ζ)
    (mass : J → ℝ) (start : J → ι × Port d) (hm : ∀ j ∈ seeds, 0 ≤ mass j)
    (n k : ℕ) :
    (∑ j ∈ seeds, mass j * freshTurnHit L p n k (start j)) ≤
      (∑ j ∈ seeds, mass j) * ((1+p*(ζ-1))^n/ζ^k) := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (freshTurnHit_le L hp hζ n k _) (hm j hj)

end LorentzMirror.Escape.RootLate
