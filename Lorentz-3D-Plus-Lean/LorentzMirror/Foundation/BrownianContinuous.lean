import LorentzMirror.Foundation.BrownianDyadic
import LorentzMirror.Foundation.PathLaw

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace LorentzMirror

/-- Refining a scalar polygonal interpolation changes the polygon by at most the
maximum of the two fine increments in the relevant coarse interval. -/
theorem linearAt_refinement_bound (a b : ℕ → ℝ) (j : ℕ) (t : ℝ≥0)
    (ht : t ∈ Icc (j : ℝ≥0) (j + 1 : ℝ≥0))
    (hleft : b (2 * j) = a j) (hright : b (2 * j + 2) = a (j + 1))
    {ε : ℝ} (h₁ : |b (2 * j + 1) - b (2 * j)| ≤ ε)
    (h₂ : |b (2 * j + 2) - b (2 * j + 1)| ≤ ε) :
    |linearAt a t - linearAt b (2 * t)| ≤ ε := by
  let r : ℝ := (t : ℝ) - j
  have ht₀ : (j : ℝ) ≤ t := by exact_mod_cast ht.1
  have ht₁ : (t : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast ht.2
  have hr₀ : 0 ≤ r := by dsimp [r]; linarith
  have hr₁ : r ≤ 1 := by dsimp [r]; linarith
  have hb : |2 * b (2 * j + 1) - a j - a (j + 1)| ≤ 2 * ε := by
    calc
      _ = |(b (2 * j + 1) - b (2 * j)) - (b (2 * j + 2) - b (2 * j + 1))| := by
        rw [hleft, hright]
        congr 1
        ring
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have hε : 0 ≤ ε := (abs_nonneg _).trans h₁
  rw [linearAt_on_cell a j t ht]
  by_cases hhalf : r ≤ 1 / 2
  · have hf : 2 * t ∈ Icc ((2 * j : ℕ) : ℝ≥0) (((2 * j : ℕ) : ℝ≥0) + 1) := by
      constructor
      · exact_mod_cast (show (↑(2 * j) : ℝ) ≤ ((2 * t : ℝ≥0) : ℝ) by
          push_cast; linarith)
      · exact_mod_cast (show (((2 * t : ℝ≥0) : ℝ)) ≤ (↑(2 * j) : ℝ) + 1 by
          dsimp [r] at hhalf
          push_cast
          linarith)
    rw [linearAt_on_cell b (2 * j) (2 * t) hf]
    have heq :
        (1 - r) * a j + r * a (j + 1) -
          ((1 - ((↑(2 * t : ℝ≥0) : ℝ) - (↑(2 * j) : ℝ))) * b (2 * j) +
           ((↑(2 * t : ℝ≥0) : ℝ) - (↑(2 * j) : ℝ)) * b (2 * j + 1)) =
            -r * (2 * b (2 * j + 1) - a j - a (j + 1)) := by
      rw [hleft]
      dsimp [r]
      push_cast
      ring
    change |(1 - r) * a j + r * a (j + 1) - _| ≤ ε
    simp only [smul_eq_mul, Nat.add_assoc, Nat.reduceAdd]
    rw [heq, abs_mul, abs_neg, abs_of_nonneg hr₀]
    exact (mul_le_mul_of_nonneg_left hb hr₀).trans (by nlinarith)
  · have hf : 2 * t ∈ Icc ((2 * j + 1 : ℕ) : ℝ≥0)
          (((2 * j + 1 : ℕ) : ℝ≥0) + 1) := by
      constructor
      · exact_mod_cast (show (↑(2 * j + 1) : ℝ) ≤ ((2 * t : ℝ≥0) : ℝ) by
          dsimp [r] at hhalf
          push_cast
          linarith)
      · exact_mod_cast (show (((2 * t : ℝ≥0) : ℝ)) ≤ (↑(2 * j + 1) : ℝ) + 1 by
          push_cast
          linarith)
    rw [linearAt_on_cell b (2 * j + 1) (2 * t) hf]
    have heq :
        (1 - r) * a j + r * a (j + 1) -
          ((1 - ((↑(2 * t : ℝ≥0) : ℝ) - (↑(2 * j + 1) : ℝ))) * b (2 * j + 1) +
           ((↑(2 * t : ℝ≥0) : ℝ) - (↑(2 * j + 1) : ℝ)) * b (2 * j + 2)) =
            -(1 - r) * (2 * b (2 * j + 1) - a j - a (j + 1)) := by
      rw [hright]
      dsimp [r]
      push_cast
      ring
    change |(1 - r) * a j + r * a (j + 1) - _| ≤ ε
    simp only [smul_eq_mul, Nat.add_assoc, Nat.reduceAdd]
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hr₁)]
    exact (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr₁)).trans (by nlinarith)

namespace BrownianDyadic

noncomputable def polygon (x : ℕ → ℝ) (n : ℕ) (t : ℝ≥0) : ℝ :=
  linearAt (sample x n) ((2 : ℝ≥0) ^ n * t)

theorem continuous_polygon (x : ℕ → ℝ) (n : ℕ) : Continuous (polygon x n) :=
  (continuous_linearAt _).comp (continuous_const.mul continuous_id)

@[simp] theorem polygon_time (x : ℕ → ℝ) (n j : ℕ) :
    polygon x n (time n j) = sample x n j := by
  unfold polygon time
  rw [mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one, linearAt_natCast]

theorem measurable_polygon_eval (n : ℕ) (t : ℝ≥0) :
    Measurable (fun x => polygon x n t) := by
  let u := (2 : ℝ≥0) ^ n * t
  let k := Nat.floor (u : ℝ)
  let r := (u : ℝ) - k
  change Measurable (fun x : ℕ → ℝ => (1 - r) * x (Nat.pair n k) +
    r * x (Nat.pair n (k + 1)))
  exact (measurable_const.mul (measurable_pi_apply _)).add
    (measurable_const.mul (measurable_pi_apply _))

private theorem polygon_refinement (x : ℕ → ℝ)
    (hx : ∀ n j, sample x (n + 1) (2 * j) = sample x n j)
    (n M : ℕ) (t : ℝ≥0) (ht : t ≤ (M : ℝ≥0)) {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ∀ j < (M + 1) * 2^(n + 1), ‖increment (n + 1) j x‖ₑ ≤ ENNReal.ofReal ε) :
    dist (polygon x n t) (polygon x (n + 1) t) ≤ ε := by
  let u := (2 : ℝ≥0) ^ n * t
  let j := Nat.floor (u : ℝ)
  have hcell : u ∈ Icc (j : ℝ≥0) (j + 1 : ℝ≥0) := by
    constructor
    · exact_mod_cast Nat.floor_le u.property
    · exact_mod_cast (Nat.lt_floor_add_one (u : ℝ)).le
  have hj : j ≤ M * 2^n := by
    have h₁ := Nat.floor_le u.property
    have h₂ : (u : ℝ) ≤ ((M * 2^n : ℕ) : ℝ) := by
      have h₃ : u ≤ (2 : ℝ≥0)^n * M := mul_le_mul_of_nonneg_left ht (by positivity)
      exact_mod_cast (by simpa [mul_comm] using h₃ : u ≤ ((M * 2^n : ℕ) : ℝ≥0))
    exact_mod_cast h₁.trans h₂
  have small : 2 * j + 1 < (M + 1) * 2^(n + 1) := by
    have hpow : 0 < (2 : ℕ)^n := by positivity
    rw [show (M + 1) * 2^(n+1) = 2*(M*2^n) + 2*2^n by rw [pow_succ]; ring]
    omega
  have hb (k : ℕ) (hk : k < (M + 1) * 2^(n + 1)) :
      |sample x (n + 1) (k + 1) - sample x (n + 1) k| ≤ ε := by
    have h := hbound k hk
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hε] at h
    exact h
  have hu : (2 : ℝ≥0) ^ (n + 1) * t = 2 * u := by
    simp only [u, pow_succ]; ac_rfl
  rw [Real.dist_eq, polygon, polygon, hu]
  exact linearAt_refinement_bound _ _ j u hcell (hx n j)
    (by simpa [Nat.mul_add] using hx n (j + 1))
    (hb (2 * j) (by omega)) (by simpa [Nat.add_assoc] using hb (2 * j + 1) small)

private theorem ae_summable_refinements :
    ∀ᵐ x ∂law, ∀ M : ℕ, ∃ d : ℕ → ℝ, Summable d ∧
      ∀ n t, t ≤ (M : ℝ≥0) → dist (polygon x n t) (polygon x (n + 1) t) ≤ d n := by
  filter_upwards [ae_consistent, ae_all_iff.2 ae_dyadic_increment_bound] with x hx hrows M
  have hrow : ∀ᶠ n in atTop, ∀ j < (M + 1) * 2^(n + 1),
      ‖increment (n + 1) j x‖ₑ ≤ ((7 : ℝ≥0∞) / 8)^(n + 1) :=
    (tendsto_add_atTop_nat 1).eventually (hrows (M + 1))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hrow
  have hb (n : ℕ) : ∃ B : ℝ, ∀ t ≤ (M : ℝ≥0),
      dist (polygon x n t) (polygon x (n + 1) t) ≤ B := by
    have hc := (continuous_polygon x n).dist (continuous_polygon x (n + 1))
    have hK : IsCompact (Iic (M : ℝ≥0)) := by
      rw [← Icc_bot]
      exact isCompact_Icc
    obtain ⟨B, hB⟩ := hK.bddAbove_image hc.continuousOn
    exact ⟨B, fun t ht => hB ⟨t, ht, rfl⟩⟩
  choose B hB using hb
  let d (n : ℕ) := if n < N then B n else ((7 : ℝ) / 8) ^ (n + 1)
  refine ⟨d, ?_, ?_⟩
  · rw [← summable_nat_add_iff N]
    have he (n : ℕ) : d (n + N) = ((7 : ℝ) / 8) ^ (n + N + 1) := by
      simp [d, Nat.not_lt.mpr (Nat.le_add_left N n)]
    simp_rw [he, Nat.add_assoc, pow_add]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  · intro n t ht
    by_cases hn : n < N
    · simpa [d, hn] using hB n t ht
    · rw [show d n = ((7 : ℝ) / 8) ^ (n + 1) by simp [d, hn]]
      refine polygon_refinement x hx n M t ht (by positivity) fun j hj => ?_
      have h := hN n (Nat.le_of_not_gt hn) j hj
      have hcoe : ENNReal.ofReal (((7 : ℝ) / 8) ^ (n + 1)) =
          ((7 : ℝ≥0∞) / 8) ^ (n + 1) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      rwa [hcoe]

/-- The polygonal paths from the actual dyadic probability space have an
almost-sure limit in the locally uniform topology. -/
theorem ae_exists_continuous_limit :
    ∀ᵐ x ∂law, ∃ g : C(ℝ≥0, ℝ),
      ∀ M : ℕ, TendstoUniformlyOn (polygon x) g atTop (Iic (M : ℝ≥0)) := by
  filter_upwards [ae_summable_refinements] with x hx
  exact exists_continuous_limit_of_local_summable (polygon x) (continuous_polygon x) hx

private theorem eventual_polygon_eq_sample (x : ℕ → ℝ)
    (hx : ∀ n j, sample x (n + 1) (2 * j) = sample x n j) (n j : ℕ) :
    ∀ᶠ k in atTop, polygon x k (time n j) = sample x n j := by
  refine eventually_atTop.2 ⟨n, fun k hnk => ?_⟩
  obtain ⟨i, hi, hi'⟩ : ∃ i, time k i = time n j ∧ sample x k i = sample x n j := by
    induction k, hnk using Nat.le_induction with
    | base => exact ⟨j, rfl, rfl⟩
    | succ l _ hl =>
      obtain ⟨i, h₁, h₂⟩ := hl
      exact ⟨2 * i, (time_double l i).trans h₁, (hx l i).trans h₂⟩
  rw [← hi, polygon_time, hi']

/-- A measurable continuous process on the dyadic Gaussian probability space,
agreeing with all its prescribed dyadic samples simultaneously almost surely. -/
theorem exists_measurable_dyadicPath :
    ∃ Y : (ℕ → ℝ) → C(ℝ≥0, ℝ), Measurable Y ∧
      ∀ᵐ x ∂law, ∀ n j, Y x (time n j) = sample x n j := by
  classical
  obtain ⟨bad, hsub, hbad, hzero⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 ae_exists_continuous_limit)
  have hex (x : ℕ → ℝ) (hx : x ∈ badᶜ) :
      ∃ g : C(ℝ≥0, ℝ), ∀ M : ℕ, TendstoUniformlyOn (polygon x) g atTop (Iic ↑M) := by
    by_contra hn
    exact hx (hsub hn)
  let Y (x : ℕ → ℝ) : C(ℝ≥0, ℝ) :=
    if h : x ∈ badᶜ then (hex x h).choose else 0
  have htend (x : ℕ → ℝ) (hx : x ∈ badᶜ) (t : ℝ≥0) :
      Tendsto (fun n => polygon x n t) atTop (𝓝 (Y x t)) := by
    obtain ⟨M, hM⟩ := exists_nat_gt t
    have hT := ((hex x hx).choose_spec M).tendsto_at hM.le
    simpa only [Y, dite_eq_left hx] using hT
  have hm : Measurable Y := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    refine measurable_of_tendsto_metrizable
      (f := fun n => badᶜ.piecewise (fun x => polygon x n t) (fun _ => 0))
      (fun n => (measurable_polygon_eval n t).piecewise hbad.compl measurable_const) ?_
    refine tendsto_pi_nhds.2 fun x => ?_
    by_cases hx : x ∈ badᶜ
    · simpa only [Set.piecewise_eq_of_mem _ _ _ hx] using htend x hx t
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hx, Y, dite_eq_right hx,
        ContinuousMap.zero_apply, tendsto_const_nhds]
  refine ⟨Y, hm, ?_⟩
  have hae : ∀ᵐ x ∂law, x ∈ badᶜ := by simp [ae_iff, hzero]
  filter_upwards [hae, ae_consistent] with x hx hcons n j
  have hconst : (fun k => polygon x k (time n j)) =ᶠ[atTop] (fun _ => sample x n j) :=
    eventual_polygon_eq_sample x hcons n j
  exact tendsto_nhds_unique (htend x hx _) (tendsto_const_nhds.congr' hconst.symm)

/-- The measurable continuous path realized on the dyadic Gaussian space. -/
noncomputable def continuousPath : (ℕ → ℝ) → C(ℝ≥0, ℝ) :=
  exists_measurable_dyadicPath.choose

theorem measurable_continuousPath : Measurable continuousPath :=
  exists_measurable_dyadicPath.choose_spec.1

theorem ae_continuousPath_time :
    ∀ᵐ x ∂law, ∀ n j, continuousPath x (time n j) = sample x n j :=
  exists_measurable_dyadicPath.choose_spec.2

/-- An actual probability law on continuous real paths realizing the dyadic samples. -/
noncomputable def continuousLaw : Measure C(ℝ≥0, ℝ) :=
  law.map continuousPath

instance : IsProbabilityMeasure continuousLaw where
  measure_univ := by
    rw [continuousLaw, Measure.map_apply measurable_continuousPath MeasurableSet.univ,
      preimage_univ, measure_univ]

theorem continuousLaw_map_dyadic_eval (n j : ℕ) :
    continuousLaw.map (fun w => w (time n j)) = gaussianReal 0 (time n j) := by
  rw [continuousLaw, Measure.map_map (ContinuousMap.measurable_eval _) measurable_continuousPath]
  have h : (fun (w : C(ℝ≥0, ℝ)) => w (time n j)) ∘ continuousPath
      =ᵐ[law] (fun x => sample x n j) :=
    ae_continuousPath_time.mono fun x hx => hx n j
  rw [Measure.map_congr h]
  simpa [law, sample] using BrownianSkeleton.law_map_eval clock (Nat.pair n j)

theorem continuousLaw_map_dyadic_increment (m i n j : ℕ) :
    continuousLaw.map (fun w => w (time m i) - w (time n j)) =
      gaussianReal 0 (nndist (time m i) (time n j)) := by
  have hm : Measurable (fun w : C(ℝ≥0, ℝ) => w (time m i) - w (time n j)) :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  rw [continuousLaw, Measure.map_map hm measurable_continuousPath]
  have h : (fun (w : C(ℝ≥0, ℝ)) => w (time m i) - w (time n j)) ∘ continuousPath
      =ᵐ[law] (fun x => sample x m i - sample x n j) :=
    ae_continuousPath_time.mono fun x hx => by simp [Function.comp_def, hx]
  rw [Measure.map_congr h]
  simpa [law, sample] using BrownianSkeleton.law_map_increment clock
    (Nat.pair m i) (Nat.pair n j)

end BrownianDyadic

end LorentzMirror
