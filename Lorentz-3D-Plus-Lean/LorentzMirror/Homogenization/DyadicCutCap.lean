import LorentzMirror.Homogenization.DyadicCutCounts

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped unitInterval Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

private theorem geometric_low_sum {u b : ℝ} (hu : 0 ≤ u) (hb : 2 ≤ b)
    (N : ℕ) (h : ∀ j < N, u * b ^ j ≤ 1) :
    ∑ j ∈ range N, u * b ^ j ≤ 2 := by
  cases N with
  | zero => simp
  | succ N =>
    have hlast := h N (Nat.lt_succ_self _)
    have hb₁ : 1 < b := by linarith
    have hb₀ : 0 ≤ b := by linarith
    have hbnd : u * b ^ (N + 1) ≤ b := by
      rw [pow_succ, ← mul_assoc]
      simpa using mul_le_mul_of_nonneg_right hlast hb₀
    rw [← mul_sum, geom_sum_eq hb₁.ne', ← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hb₁),
      mul_sub, mul_one]
    linarith

private theorem geometric_high_sum {u b : ℝ} (hb : 2 ≤ b) (N M : ℕ)
    (h : 1 ≤ u * b ^ N) :
    ∑ j ∈ range M, 1 / (u * b ^ (N + j)) ≤ 2 := by
  have hb₀ : 0 < b := by linarith
  have hbound : ∀ j : ℕ, (b⁻¹) ^ j ≥ 1 / (u * b ^ (N + j)) := by
    intro j
    rw [inv_pow, ← one_div, pow_add, ← mul_assoc]
    exact one_div_le_one_div_of_le (by positivity)
      (by simpa using mul_le_mul_of_nonneg_right h (pow_nonneg hb₀.le j))
  have hi : b⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  have hr : b⁻¹ < 1 := by linarith
  have he : (∑ j ∈ range M, b⁻¹ ^ j) * (1 - b⁻¹) = 1 - (b⁻¹) ^ M := by
    rw [show 1 - b⁻¹ = -(b⁻¹ - 1) by ring, mul_neg, geom_sum_mul]
    ring
  calc
    _ ≤ ∑ j ∈ range M, (b⁻¹) ^ j := sum_le_sum fun j _ => hbound j
    _ ≤ 2 := by
      have hnn : 0 ≤ ∑ j ∈ range M, (b⁻¹) ^ j :=
        sum_nonneg fun j _ => pow_nonneg (inv_nonneg.mpr hb₀.le) _
      have hm := mul_le_mul_of_nonneg_left hi hnn
      have hp : 0 ≤ (b⁻¹) ^ M := pow_nonneg (inv_nonneg.mpr hb₀.le) _
      linarith [he]

/-- The Bernoulli part of the rooted exceptional event in (25).
The first-moment bound is summed below the unit-density scale and the
variance bound above it. No independence between the windows is used. -/
theorem rooted_dyadic_cut_cap (root : PhysicalBond d) (rate : I)
    (W : ℕ → Finset (PhysicalBond d)) (N M : ℕ) {u b K C : ℝ}
    (hu : 0 ≤ u) (hb : 2 ≤ b) (hK : 2 ≤ K) (hKC : 2 * C ≤ K) (hC : 0 ≤ C)
    (hlo : ∀ j < N, u * b ^ j ≤ 1) (hhi : M ≠ 0 → 1 ≤ u * b ^ N)
    (hcard : ∀ j < N + M, ((W j).card : ℝ) * (rate : ℝ) ≤ C * (u * b ^ j)) :
    (latticeCutLaw d rate).real {c | ∃ j < N + M,
      K * (1 + u * b ^ j) ≤ rootedCutCount root (W j) c} ≤
      4 * C / K + 8 * C / K ^ 2 := by
  let μ := latticeCutLaw d rate
  let E (j : ℕ) : Set (PhysicalBond d → Bool) :=
    {c | K * (1 + u * b ^ j) ≤ rootedCutCount root (W j) c}
  have hE : {c | ∃ j < N + M, K * (1 + u * b ^ j) ≤ rootedCutCount root (W j) c} =
      ⋃ j ∈ range (N + M), E j := by
    ext c
    simp [E]
  rw [hE]
  refine (measureReal_biUnion_finset_le (μ := μ) (range (N + M)) E).trans ?_
  rw [sum_range_add]
  have hlow : (∑ j ∈ range N, μ.real (E j)) ≤ 4 * C / K := by
    calc
      _ ≤ ∑ j ∈ range N, (2 * C / K) * (u * b ^ j) := by
        apply sum_le_sum
        intro j hj
        have h := rootedCutCount_small_tail root (W j) rate hK
          (show 0 ≤ u * b ^ j by positivity) (hcard j (by have := mem_range.mp hj; omega))
        exact h.trans_eq (by ring)
      _ = (2 * C / K) * (∑ j ∈ range N, u * b ^ j) := by rw [mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (geometric_low_sum hu hb N hlo) (by positivity)).trans_eq
        (by ring)
  have hhigh : (∑ j ∈ range M, μ.real (E (N + j))) ≤ 8 * C / K ^ 2 := by
    by_cases hM : M = 0
    · subst M
      simp
      positivity
    have hq := hhi hM
    calc
      _ ≤ ∑ j ∈ range M, (4 * C / K ^ 2) * (1 / (u * b ^ (N + j))) := by
        apply sum_le_sum
        intro j hj
        have hp : 0 < u * b ^ (N + j) := by
          rw [pow_add, ← mul_assoc]
          exact mul_pos (by linarith) (pow_pos (by linarith) _)
        have h := rootedCutCount_large_tail root (W (N + j)) rate hK hKC hp
          (hcard _ (by have := mem_range.mp hj; omega))
        have he : 4 * C / (K ^ 2 * (u * b ^ (N + j))) =
            (4 * C / K ^ 2) * (1 / (u * b ^ (N + j))) := by
          rw [div_mul_eq_div_div, div_eq_mul_inv (a := 1), one_mul, div_eq_mul_inv]
        exact h.trans_eq he
      _ = (4 * C / K ^ 2) * ∑ j ∈ range M, 1 / (u * b ^ (N + j)) := by rw [mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (geometric_high_sum hb N M hq) (by positivity)).trans_eq
        (by ring)
  exact add_le_add hlow hhigh

theorem rooted_dyadic_cut_cap_all (root : PhysicalBond d) (rate : I)
    (W : ℕ → Finset (PhysicalBond d)) (N : ℕ) {u b K C : ℝ}
    (hu : 0 ≤ u) (hb : 2 ≤ b) (hK : 2 ≤ K) (hKC : 2 * C ≤ K) (hC : 0 ≤ C)
    (hcard : ∀ j < N, ((W j).card : ℝ) * (rate : ℝ) ≤ C * (u * b ^ j)) :
    (latticeCutLaw d rate).real {c | ∃ j < N,
      K * (1 + u * b ^ j) ≤ rootedCutCount root (W j) c} ≤
      4 * C / K + 8 * C / K ^ 2 := by
  by_cases h : ∃ j, j < N ∧ 1 ≤ u * b ^ j
  · let k := Nat.find h
    have hk := Nat.find_spec h
    have he : k + (N - k) = N := Nat.add_sub_of_le hk.1.le
    have hl : ∀ j < k, u * b ^ j ≤ 1 := by
      intro j hj
      exact le_of_lt (lt_of_not_ge fun he' => Nat.find_min h hj ⟨hj.trans hk.1, he'⟩)
    rw [← he]
    exact rooted_dyadic_cut_cap root rate W k (N - k) hu hb hK hKC hC hl
      (fun _ => hk.2) (by simpa only [he] using hcard)
  · exact rooted_dyadic_cut_cap root rate W N 0 hu hb hK hKC hC
      (fun j hj => le_of_lt (lt_of_not_ge fun he => h ⟨j, hj, he⟩))
      (fun he => (he rfl).elim) hcard

/-- Every physical bond incident to an integer cube is listed once. -/
noncomputable def cubeIncidentBonds (d s : ℕ) : Finset (PhysicalBond d) :=
  ((cube d s) ×ˢ (Finset.univ : Finset (Port d))).image (fun a => physicalBond a)

theorem cubeIncidentBonds_card_le (d s : ℕ) :
    (cubeIncidentBonds d s).card ≤ s ^ d * (2 * d) := by
  unfold cubeIncidentBonds
  refine Finset.card_image_le.trans ?_
  simp [card_cube, Finset.card_product, Port, Nat.mul_comm]

/-- The actual physical rooted cut cap for incident bond sets of cubes
of radius 10R·2^j, uniformly over the number of dyadic scales. -/
theorem rooted_dyadic_cube_cut_cap (root : PhysicalBond d) (rate : I)
    (R N : ℕ) (hR : 0 < R) (hd : 0 < d) {K : ℝ}
    (hK : 2 ≤ K) (hKC : 2 * ((2 * d : ℝ) * 21 ^ d) ≤ K) :
    let C := (2 * d : ℝ) * 21 ^ d
    (latticeCutLaw d rate).real {c | ∃ j < N,
      K * (1 + ((rate : ℝ) * (R : ℝ) ^ d) * ((2 : ℝ) ^ d) ^ j) ≤
        rootedCutCount root (cubeIncidentBonds d (20 * (R * 2 ^ j) + 1)) c} ≤
      4 * C / K + 8 * C / K ^ 2 := by
  dsimp only
  have hb : (2 : ℝ) ≤ 2 ^ d := by
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (Nat.one_le_of_lt hd)
  refine rooted_dyadic_cut_cap_all root rate _ N
    (by exact mul_nonneg rate.property.1 (by positivity)) hb hK hKC (by positivity) ?_
  intro j _
  have hcount := cubeIncidentBonds_card_le d (20 * (R * 2 ^ j) + 1)
  have hside : 20 * (R * 2 ^ j) + 1 ≤ 21 * (R * 2 ^ j) := by
    have hpos : 0 < R * 2 ^ j := by positivity
    omega
  have hbnd : (cubeIncidentBonds d (20 * (R * 2 ^ j) + 1)).card ≤
      (21 * (R * 2 ^ j)) ^ d * (2 * d) :=
    hcount.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hside _))
  have hreal : ((cubeIncidentBonds d (20 * (R * 2 ^ j) + 1)).card : ℝ) ≤
      (21 * ((R : ℝ) * 2 ^ j)) ^ d * (2 * d) := by exact_mod_cast hbnd
  refine (mul_le_mul_of_nonneg_right hreal rate.property.1).trans_eq ?_
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j d]
  ring

end LorentzMirror.Homogenization
