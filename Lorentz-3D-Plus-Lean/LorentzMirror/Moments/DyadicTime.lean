import LorentzMirror.Moments.DyadicChaining
import Mathlib.Topology.Instances.NNReal.Lemmas

open Filter
open scoped NNReal Topology

namespace LorentzMirror.Moments

noncomputable section

def dyadicIndex (n : ℕ) (x : ℝ≥0) : ℕ := ⌊(2 : ℝ) ^ n * x⌋₊

def dyadicTime (n i : ℕ) : ℝ≥0 := (i : ℝ≥0) / (2 : ℝ≥0) ^ n

def lowerDyadic (n : ℕ) (x : ℝ≥0) : ℝ≥0 := dyadicTime n (dyadicIndex n x)

private theorem dyadicIndex_bounds (n : ℕ) (x : ℝ≥0) :
    (dyadicIndex n x : ℝ) ≤ (2 : ℝ) ^ n * x ∧
      (2 : ℝ) ^ n * x < (dyadicIndex n x : ℝ) + 1 :=
  ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

theorem lowerDyadic_le (n : ℕ) (x : ℝ≥0) : lowerDyadic n x ≤ x := by
  change ((dyadicIndex n x : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) ≤ x
  apply (div_le_iff₀ (by positivity)).2
  have h : (dyadicIndex n x : ℝ) ≤ (x : ℝ) * (2 : ℝ) ^ n := by
    simpa only [mul_comm] using (dyadicIndex_bounds n x).1
  exact_mod_cast h

theorem lowerDyadic_dist_lt (n : ℕ) (x : ℝ≥0) :
    dist (lowerDyadic n x) x < (1 / 2 : ℝ) ^ n := by
  have hle : (lowerDyadic n x : ℝ) ≤ x := by exact_mod_cast lowerDyadic_le n x
  have h := (dyadicIndex_bounds n x).2
  rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), div_pow, one_pow]
  change (x : ℝ) - (dyadicIndex n x : ℝ) / (2 : ℝ) ^ n < 1 / (2 : ℝ) ^ n
  apply (lt_div_iff₀ (by positivity)).2
  field_simp
  nlinarith

theorem lowerDyadic_tendsto (x : ℝ≥0) : Tendsto (fun n => lowerDyadic n x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    ε hε)
  refine ⟨N, fun n hn => (lowerDyadic_dist_lt n x).trans ?_⟩
  have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  simpa [Real.dist_eq, abs_of_nonneg hp] using hN n hn

theorem dyadicIndex_succ (n : ℕ) (x : ℝ≥0) :
    dyadicIndex (n + 1) x = 2 * dyadicIndex n x ∨
      dyadicIndex (n + 1) x = 2 * dyadicIndex n x + 1 := by
  obtain ⟨h₁, h₂⟩ := dyadicIndex_bounds n x
  obtain ⟨h₃, h₄⟩ := dyadicIndex_bounds (n + 1) x
  rw [pow_succ] at h₃ h₄
  have hlo : (2 * dyadicIndex n x : ℕ) ≤ dyadicIndex (n + 1) x := by
    have h : (2 * dyadicIndex n x : ℝ) < (dyadicIndex (n + 1) x : ℝ) + 1 := by
      linarith only [h₁, h₄]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h)
  have hhi : dyadicIndex (n + 1) x < 2 * dyadicIndex n x + 2 := by
    have h : (dyadicIndex (n + 1) x : ℝ) < 2 * (dyadicIndex n x : ℝ) + 2 := by
      linarith only [h₃, h₂]
    exact_mod_cast h
  omega

/-- Approximation at the next level either repeats the same time or moves
across a single neighboring edge of the finer dyadic grid. -/
theorem lowerDyadic_succ_step (n : ℕ) (x : ℝ≥0) :
    lowerDyadic (n + 1) x = lowerDyadic n x ∨
      ∃ i, lowerDyadic n x = dyadicTime (n + 1) i ∧
        lowerDyadic (n + 1) x = dyadicTime (n + 1) (i + 1) := by
  have heq : dyadicTime n (dyadicIndex n x) =
      dyadicTime (n + 1) (2 * dyadicIndex n x) := by
    unfold dyadicTime
    push_cast
    rw [pow_succ]
    field_simp
  rcases dyadicIndex_succ n x with h | h
  · left
    unfold lowerDyadic
    rw [h, heq]
  · right
    refine ⟨2 * dyadicIndex n x, heq, ?_⟩
    unfold lowerDyadic
    rw [h]

/-- Points separated by at most one grid spacing have lower dyadic
approximants at most one grid edge apart. -/
theorem dyadicIndex_neighbors (n : ℕ) {x y : ℝ≥0} (hxy : x ≤ y)
    (hstep : dist x y ≤ (1 / 2 : ℝ) ^ n) :
    dyadicIndex n y = dyadicIndex n x ∨ dyadicIndex n y = dyadicIndex n x + 1 := by
  obtain ⟨hx₀, hx₁⟩ := dyadicIndex_bounds n x
  obtain ⟨hy₀, hy₁⟩ := dyadicIndex_bounds n y
  have hcast : (x : ℝ) ≤ y := by exact_mod_cast hxy
  have hd : (2 : ℝ) ^ n * y ≤ (2 : ℝ) ^ n * x + 1 := by
    rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hcast),
      div_pow, one_pow] at hstep
    have hh := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).mp hstep
    linarith only [hh]
  have hlo : dyadicIndex n x ≤ dyadicIndex n y := by
    have h : (dyadicIndex n x : ℝ) < (dyadicIndex n y : ℝ) + 1 :=
      hx₀.trans_lt ((mul_le_mul_of_nonneg_left hcast (by positivity)).trans_lt hy₁)
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h)
  have hhi : dyadicIndex n y < dyadicIndex n x + 2 := by
    have h : (dyadicIndex n y : ℝ) < (dyadicIndex n x : ℝ) + 2 := by
      linarith only [hy₀, hd, hx₁]
    exact_mod_cast h
  omega

/-- Neighboring dyadic increments control all pairs at the corresponding
time scale, uniformly on the bounded time interval. -/
theorem dyadic_modulus {E : Type*} [MetricSpace E] {f : ℝ≥0 → E}
    (hf : Continuous f) {H : ℝ≥0} {ρ L : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hL : 0 ≤ L)
    (hedge : ∀ j i, dyadicTime j (i + 1) ≤ H →
      dist (f (dyadicTime j i)) (f (dyadicTime j (i + 1))) ≤ L * ρ ^ j)
    {x y : ℝ≥0} (hx : x ≤ H) (hy : y ≤ H)
    (j : ℕ) (hd : dist x y ≤ (1 / 2 : ℝ) ^ j) :
    dist (f x) (f y) ≤ L * ρ ^ j + 2 * (L * ρ ^ j / (1 - ρ)) := by
  let a (k : ℕ) (z : Set.Iic H) : Set.Iic H :=
    ⟨lowerDyadic k z, (lowerDyadic_le k z).trans z.property⟩
  have ha (z : Set.Iic H) : Tendsto (fun k => a k z) atTop (𝓝 z) :=
    tendsto_subtype_rng.2 (lowerDyadic_tendsto z)
  have hlocal (k : ℕ) (z : Set.Iic H) :
      dist (f (a k z)) (f (a (k + 1) z)) ≤ L * ρ ^ k := by
    rcases lowerDyadic_succ_step k z with h | ⟨i, h₁, h₂⟩
    · change dist (f (lowerDyadic k z)) (f (lowerDyadic (k + 1) z)) ≤ _
      rw [h, dist_self]
      positivity
    · change dist (f (lowerDyadic k z)) (f (lowerDyadic (k + 1) z)) ≤ _
      have hi : dyadicTime (k + 1) (i + 1) ≤ H :=
        h₂ ▸ (lowerDyadic_le (k + 1) z).trans z.property
      rw [h₁, h₂]
      exact (hedge (k + 1) i hi).trans (by
        rw [pow_succ, ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) hρ'.le)
  have hordered (u v : ℝ≥0) (hu : u ≤ H) (hv : v ≤ H) (huv : u ≤ v)
      (hd' : dist u v ≤ (1 / 2 : ℝ) ^ j) : dist (f u) (f v) ≤
        L * ρ ^ j + 2 * (L * ρ ^ j / (1 - ρ)) := by
    apply compare_of_geometric_approximations (X := Set.Iic H)
      (f := f ∘ Subtype.val) (a := a) (hf.comp continuous_subtype_val) ha
      hρ hρ' hL hlocal (x := ⟨u, hu⟩) (y := ⟨v, hv⟩)
    change dist (f (lowerDyadic j u)) (f (lowerDyadic j v)) ≤ _
    rcases dyadicIndex_neighbors j huv hd' with h | h
    · simp only [lowerDyadic, h, dist_self]
      positivity
    · have hi : dyadicTime j (dyadicIndex j u + 1) ≤ H := by
        rw [← h]
        exact (lowerDyadic_le j v).trans hv
      simpa only [lowerDyadic, h] using hedge j (dyadicIndex j u) hi
  rcases le_total x y with h | h
  · exact hordered x y hx hy h hd
  · rw [dist_comm]
    exact hordered y x hy hx h (dist_comm x y ▸ hd)

/-- A geometric bound on neighboring dyadic increments gives a Hölder
bound on the full integer time horizon. -/
theorem holder_of_dyadic {E : Type*} [MetricSpace E]
    (H : ℕ) {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L) :
    ∃ C : ℝ, ∀ {f : ℝ≥0 → E}, Continuous f →
      (∀ j i, dyadicTime j (i + 1) ≤ H →
        dist (f (dyadicTime j i)) (f (dyadicTime j (i + 1))) ≤
          L * ((1 / 2 : ℝ) ^ α) ^ j) →
      ∀ x y : ℝ≥0, x ≤ H → y ≤ H →
        dist (f x) (f y) ≤ C * dist x y ^ α := by
  let ρ : ℝ := (1 / 2 : ℝ) ^ α
  have hp : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have ht : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  let A := L + 2 * (L / (1 - ρ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C := A / ρ + 2 * ((H : ℝ) * L + A)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, ?_⟩
  intro f hf hedge x y hx hy
  have hm (x y : ℝ≥0) (hx : x ≤ H) (hy : y ≤ H) (j : ℕ)
      (hd : dist x y ≤ (1 / 2 : ℝ) ^ j) :
      dist (f x) (f y) ≤ A * ρ ^ j :=
    (dyadic_modulus hf hp.le ht hL hedge hx hy j hd).trans_eq (by dsimp [A]; ring)
  have hi : ∀ i : ℕ, i ≤ H → dist (f 0) (f i) ≤ (i : ℝ) * L := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro h
      have he := hedge 0 i (by simpa [dyadicTime] using (show ((i + 1 : ℕ) : ℝ≥0) ≤ H by exact_mod_cast h))
      simp only [dyadicTime, pow_zero, div_one, mul_one] at he
      exact (dist_triangle (f 0) (f i) (f (i + 1 : ℕ))).trans (by
        push_cast at he ⊢
        linarith [ih (Nat.le_of_succ_le h)])
  have hb (x : ℝ≥0) (hx : x ≤ H) : dist (f 0) (f x) ≤ (H : ℝ) * L + A := by
    let i := dyadicIndex 0 x
    have he : lowerDyadic 0 x = (i : ℝ≥0) := by simp [lowerDyadic, dyadicTime, i]
    have hix := lowerDyadic_le 0 x
    rw [he] at hix
    have hih : i ≤ H := by exact_mod_cast hix.trans hx
    have hz := lowerDyadic_dist_lt 0 x
    rw [he, pow_zero] at hz
    have hbound := hm i x (hix.trans hx) hx 0 hz.le
    have hle : (i : ℝ) ≤ H := by exact_mod_cast hih
    exact (dist_triangle (f 0) (f i) (f x)).trans (by
      simp only [pow_zero, mul_one] at hbound
      linarith [hi i hih, mul_le_mul_of_nonneg_right hle hL])
  by_cases he : x = y
  · subst y
    rw [dist_self, dist_self, Real.zero_rpow hα.ne', mul_zero]
  · have hd : 0 < dist x y := dist_pos.mpr he
    by_cases h : dist x y ≤ 1
    · have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < dist x y :=
        exists_pow_lt_of_lt_one hd (by norm_num)
      let n := Nat.find hex
      have hn : (1 / 2 : ℝ) ^ n < dist x y := Nat.find_spec hex
      have hn₀ : n ≠ 0 := by
        intro hz
        rw [hz, pow_zero] at hn
        exact hn.not_ge h
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
      have hjd : dist x y ≤ (1 / 2 : ℝ) ^ j :=
        le_of_not_gt (Nat.find_min hex (by omega : j < n))
      have hpower (k : ℕ) : ρ ^ k = ((1 / 2 : ℝ) ^ k) ^ α := by
        dsimp [ρ]
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_comm α,
          Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hnext : ρ ^ j * ρ ≤ dist x y ^ α := by
        rw [← pow_succ, hpower]
        exact Real.rpow_le_rpow (by positivity) (by simpa only [hj] using hn.le) hα.le
      have hprev : ρ ^ j ≤ dist x y ^ α / ρ := (le_div_iff₀ hp).2 hnext
      calc
        dist (f x) (f y) ≤ A * ρ ^ j := hm x y hx hy j hjd
        _ ≤ A / ρ * dist x y ^ α := by
          simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
            mul_le_mul_of_nonneg_left hprev hA
        _ ≤ C * dist x y ^ α := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [C]
          linarith [show 0 ≤ (H : ℝ) * L by positivity]
    · have hunit : 1 ≤ dist x y ^ α := by
        simpa only [Real.one_rpow] using
          Real.rpow_le_rpow zero_le_one (le_of_not_ge h) hα.le
      have hxy := dist_triangle (f x) (f 0) (f y)
      rw [dist_comm (f x) (f 0)] at hxy
      calc
        dist (f x) (f y) ≤ 2 * ((H : ℝ) * L + A) := by linarith [hb x hx, hb y hy]
        _ ≤ C := by dsimp [C]; linarith [div_nonneg hA hp.le]
        _ ≤ C * dist x y ^ α := le_mul_of_one_le_right hC hunit

end

end LorentzMirror.Moments
