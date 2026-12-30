module

public import Lorentz.UniqueRay
public import Mathlib.Analysis.PSeries

@[expose] public section

namespace Lorentz.UniqueRay

open Filter MeasureTheory
open scoped ENNReal Topology

/-- A second-moment lower bound for an event supporting an integrable count. -/
theorem measureReal_ge_firstMoment_sq_div {State : Type*} [MeasurableSpace State]
    {μ : Measure State} [IsFiniteMeasure μ] {U : Set State}
    {X : State → ℝ} (hi : Integrable X μ) (hi₂ : Integrable (fun s ↦ X s ^ 2) μ)
    (hsupport : ∀ s ∉ U, X s = 0) {m C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hmean : m ≤ ∫ s, X s ∂μ) (hsecond : (∫ s, X s ^ 2 ∂μ) ≤ C) :
    m ^ 2 / C ≤ μ.real U := by
  let a := m / C
  have ha : 0 ≤ a := (div_pos hm hC).le
  have hI : (∫ s in U, X s ∂μ) = ∫ s, X s ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hsupport
  have hI₂ : (∫ s in U, X s ^ 2 ∂μ) = ∫ s, X s ^ 2 ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs ↦ by simp [hsupport s hs])
  have hpoly : 0 ≤ ∫ s in U, 1 - (2 * a) * X s + a ^ 2 * X s ^ 2 ∂μ := by
    apply integral_nonneg
    intro s
    convert sq_nonneg (1 - a * X s) using 1; ring
  have hconst : Integrable (fun _ : State ↦ (1 : ℝ)) (μ.restrict U) :=
    integrable_const 1
  have hlin : Integrable (fun s ↦ 2 * a * X s) (μ.restrict U) :=
    hi.integrableOn.const_mul _
  have hquad : Integrable (fun s ↦ a ^ 2 * X s ^ 2) (μ.restrict U) :=
    hi₂.integrableOn.const_mul _
  change 0 ≤ ∫ s in U, ((fun (_ : State) ↦ (1 : ℝ)) - (fun s ↦ 2 * a * X s)) s +
      a ^ 2 * X s ^ 2 ∂μ at hpoly
  rw [integral_add (hconst.sub hlin) hquad, integral_sub' hconst hlin,
    setIntegral_const, smul_eq_mul, mul_one, integral_const_mul, integral_const_mul, hI, hI₂] at hpoly
  have hlinear := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 2 * a by positivity)
  have hquadratic := mul_le_mul_of_nonneg_left hsecond (sq_nonneg a)
  have hval : (2 * a) * m - a ^ 2 * C = m ^ 2 / C := by
    dsimp [a]
    field_simp
    ring
  linarith

/-- If each sufficiently late tail supports a count with the same
second-moment ratio lower bound, infinitely many events occur with that
probability. The window used for the count can depend on the tail. -/
theorem measure_infinitely_often_ge_of_tail_moments
    {State : Type*} [MeasurableSpace State] {μ : Measure State} [IsFiniteMeasure μ]
    (B : ℕ → Set State) (hB : ∀ n, MeasurableSet (B n)) (δ : ℝ)
    (hmoments : ∀ R : ℕ, ∃ (X : State → ℝ) (m C : ℝ),
      Integrable X μ ∧ Integrable (fun s ↦ X s ^ 2) μ ∧
      (∀ s ∉ ⋃ n ≥ R, B n, X s = 0) ∧ 0 < m ∧ 0 < C ∧
      m ≤ (∫ s, X s ∂μ) ∧ (∫ s, X s ^ 2 ∂μ) ≤ C ∧ δ ≤ m ^ 2 / C) :
    ENNReal.ofReal δ ≤ μ (⋂ R : ℕ, ⋃ n ≥ R, B n) := by
  let tail (R : ℕ) := ⋃ n ≥ R, B n
  have hmTail (R : ℕ) : MeasurableSet (tail R) :=
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hB n
  have hanti : Antitone tail := by
    intro i j h s
    simp only [tail, Set.mem_iUnion, exists_prop]
    exact fun ⟨n, hn, hmem⟩ ↦ ⟨n, h.trans hn, hmem⟩
  have htail (R : ℕ) : ENNReal.ofReal δ ≤ μ (tail R) := by
    obtain ⟨X, m, C, hi, hi₂, hsupport, hm, hC, hmean, hsecond, hratio⟩ := hmoments R
    have h := measureReal_ge_firstMoment_sq_div hi hi₂ hsupport hm hC hmean hsecond
    exact (ENNReal.ofReal_le_ofReal (hratio.trans h)).trans ENNReal.ofReal_toReal_le
  have hconv := tendsto_measure_iInter_atTop (μ := μ)
    (fun n ↦ (hmTail n).nullMeasurableSet) hanti (by exact ⟨0, measure_ne_top _ _⟩)
  exact ge_of_tendsto' hconv htail

theorem two_radius_kernel_row_le (s : ℕ) :
    (∑ r ∈ Finset.Ico 1 s, 1 / ((s : ℝ) * (min r (s - r) : ℕ))) ≤
      (2 / (s : ℝ)) * ∑ r ∈ Finset.Ico 1 s, 1 / (r : ℝ) := by
  have hreflect : (∑ r ∈ Finset.Ico 1 s, (1 : ℝ) / ((s - r : ℕ) : ℝ)) =
      ∑ r ∈ Finset.Ico 1 s, (1 : ℝ) / (r : ℝ) := by
    apply Finset.sum_nbij' (fun r ↦ s - r) (fun r ↦ s - r)
    · intro r hr
      simp only [Finset.mem_Ico] at hr ⊢
      omega
    · intro r hr
      simp only [Finset.mem_Ico] at hr ⊢
      omega
    · intro r hr
      simp only [Finset.mem_Ico] at hr
      omega
    · intro r hr
      simp only [Finset.mem_Ico] at hr
      omega
    · intro r _
      rfl
  have hmin (r : ℕ) :
      (1 : ℝ) / (min r (s - r) : ℕ) ≤ 1 / (r : ℝ) + 1 / ((s - r : ℕ) : ℝ) := by
    by_cases h : r ≤ s - r
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right (le_of_not_ge h)]
      exact le_add_of_nonneg_left (by positivity)
  calc
    _ = (1 / (s : ℝ)) * ∑ r ∈ Finset.Ico 1 s, (1 : ℝ) / ((min r (s - r) : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      simp only [one_div, mul_inv]
    _ ≤ (1 / (s : ℝ)) * ∑ r ∈ Finset.Ico 1 s,
        (1 / (r : ℝ) + 1 / ((s - r : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hmin r) (by positivity)
    _ = _ := by rw [Finset.sum_add_distrib, hreflect]; ring

noncomputable def harmonicPrefix (N : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico 1 N, 1 / (r : ℝ)

theorem harmonicPrefix_mono : Monotone harmonicPrefix := by
  intro i j h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right h)
    (fun _ _ _ ↦ by positivity)

theorem sum_two_radius_kernel_le (N : ℕ) :
    (∑ s ∈ Finset.Ico 1 N, ∑ r ∈ Finset.Ico 1 s,
      1 / ((s : ℝ) * (min r (s - r) : ℕ))) ≤ 2 * harmonicPrefix N ^ 2 := by
  calc
    _ ≤ ∑ s ∈ Finset.Ico 1 N, (2 / (s : ℝ)) * harmonicPrefix N := by
      apply Finset.sum_le_sum
      intro s hs
      exact (two_radius_kernel_row_le s).trans (mul_le_mul_of_nonneg_left
        (harmonicPrefix_mono (Finset.mem_Ico.mp hs).2.le) (by positivity))
    _ = 2 * harmonicPrefix N ^ 2 := by
      simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [harmonicPrefix]
      ring

theorem tendsto_harmonicPrefix_succ : Tendsto (fun n : ℕ ↦ harmonicPrefix (n + 1)) atTop atTop := by
  convert Real.tendsto_sum_range_one_div_nat_succ_atTop using 1
  funext n
  rw [harmonicPrefix, Finset.range_eq_Ico]
  simp_rw [← Nat.cast_add_one]
  rw [Finset.sum_Ico_add' (fun (i : ℕ) ↦ (1 : ℝ) / i) 0 n (c := 1)]

theorem exists_harmonic_tail_ge_half (R : ℕ) (hR : 1 ≤ R) :
    ∃ N > R, 1 ≤ harmonicPrefix N ∧
      harmonicPrefix N ≤ 2 * ∑ r ∈ Finset.Ico R N, 1 / (r : ℝ) := by
  have hpos : 0 ≤ harmonicPrefix R := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hlarge : ∀ᶠ n in atTop, 2 * harmonicPrefix R + 1 ≤ harmonicPrefix (n + 1) :=
    tendsto_atTop.mp tendsto_harmonicPrefix_succ _
  obtain ⟨n, hn, hlarge⟩ := ((eventually_ge_atTop R).and hlarge).exists
  have hsplit := Finset.sum_Ico_consecutive (fun r : ℕ ↦ (1 : ℝ) / r) hR
    (show R ≤ n + 1 by omega)
  change harmonicPrefix R + (∑ r ∈ Finset.Ico R (n + 1), 1 / (r : ℝ)) =
    harmonicPrefix (n + 1) at hsplit
  exact ⟨n + 1, by omega, by linarith, by linarith⟩

noncomputable def eventCount {State : Type*} (B : ℕ → Set State)
    (I : Finset ℕ) (s : State) : ℝ :=
  ∑ r ∈ I, (B r).indicator (fun _ ↦ (1 : ℝ)) s

section EventCount

variable {State : Type*} [MeasurableSpace State]
variable {μ : Measure State} [IsFiniteMeasure μ]
variable {B : ℕ → Set State} (hB : ∀ r, MeasurableSet (B r))

include hB in
theorem integrable_eventCount (I : Finset ℕ) : Integrable (eventCount B I) μ :=
  integrable_finsetSum I (fun r _ ↦ (integrable_const (1 : ℝ)).indicator (hB r))

include hB in
theorem integral_eventCount (I : Finset ℕ) :
    (∫ s, eventCount B I s ∂μ) = ∑ r ∈ I, μ.real (B r) := by
  unfold eventCount
  rw [integral_finsetSum I (fun r _ ↦ (integrable_const (1 : ℝ)).indicator (hB r))]
  simp [integral_indicator (hB _)]

omit [MeasurableSpace State] in
theorem eventCount_sq_eq (I : Finset ℕ) (s : State) :
    eventCount B I s ^ 2 =
      ∑ r ∈ I, ∑ t ∈ I, (B r ∩ B t).indicator (fun _ ↦ (1 : ℝ)) s := by
  classical
  rw [eventCount, pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro t _
  by_cases hr : s ∈ B r <;> by_cases ht : s ∈ B t <;> simp [hr, ht]

include hB in
theorem integrable_eventCount_sq (I : Finset ℕ) :
    Integrable (fun s ↦ eventCount B I s ^ 2) μ := by
  simp_rw [eventCount_sq_eq]
  exact integrable_finsetSum I fun r _ ↦ integrable_finsetSum I fun t _ ↦
    (integrable_const (1 : ℝ)).indicator ((hB r).inter (hB t))

include hB in
theorem integral_eventCount_sq (I : Finset ℕ) :
    (∫ s, eventCount B I s ^ 2 ∂μ) = ∑ r ∈ I, ∑ t ∈ I, μ.real (B r ∩ B t) := by
  simp_rw [eventCount_sq_eq]
  rw [integral_finsetSum I (fun r _ ↦ integrable_finsetSum I fun t _ ↦
    (integrable_const (1 : ℝ)).indicator ((hB r).inter (hB t)))]
  simp_rw [integral_finsetSum I (fun t _ ↦ (integrable_const (1 : ℝ)).indicator
    ((hB _).inter (hB t))), integral_indicator ((hB _).inter (hB _)), setIntegral_const,
    smul_eq_mul, mul_one]

include hB in
theorem integral_eventCount_sq_le {R N : ℕ} (hR : 1 ≤ R) {C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ r ≥ R, μ.real (B r) ≤ C / (r : ℝ))
    (hpair : ∀ r t, R ≤ r → r < t →
      μ.real (B r ∩ B t) ≤ C / ((t : ℝ) * (min r (t - r) : ℕ))) :
    (∫ s, eventCount B (Finset.Ico R N) s ^ 2 ∂μ) ≤
      C * harmonicPrefix N + 4 * C * harmonicPrefix N ^ 2 := by
  classical
  let I := Finset.Ico R N
  let diag (r t : ℕ) : ℝ := if r = t then C / (r : ℝ) else 0
  let upper (r t : ℕ) : ℝ := if r < t then C / ((t : ℝ) * (min r (t - r) : ℕ)) else 0
  have hterm (r) (hr : r ∈ I) (t) (ht : t ∈ I) :
      μ.real (B r ∩ B t) ≤ diag r t + (upper r t + upper t r) := by
    have hr' := (Finset.mem_Ico.mp hr).1
    have ht' := (Finset.mem_Ico.mp ht).1
    rcases lt_trichotomy r t with hlt | rfl | hgt
    · simpa [diag, upper, hlt, hlt.ne, not_lt_of_ge hlt.le] using hpair r t hr' hlt
    · simpa [diag, upper] using hdiag r hr'
    · simpa [diag, upper, hgt, hgt.ne', not_lt_of_ge hgt.le, Set.inter_comm] using hpair t r ht' hgt
  have hsubset : I ⊆ Finset.Ico 1 N := Finset.Ico_subset_Ico_left hR
  have hdiagSum : (∑ r ∈ I, ∑ t ∈ I, diag r t) ≤ C * harmonicPrefix N := by
    have he : (∑ r ∈ I, ∑ t ∈ I, diag r t) = ∑ r ∈ I, C / (r : ℝ) := by
      apply Finset.sum_congr rfl
      intro r hr
      simp [diag, Finset.sum_ite_eq, hr]
    rw [he, harmonicPrefix, Finset.mul_sum]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ ↦ by positivity)).trans_eq
      (by simp_rw [div_eq_mul_inv, one_mul])
  have upper_nonneg (r t : ℕ) : 0 ≤ upper r t := by unfold upper; split <;> positivity
  have hupper : (∑ t ∈ I, ∑ r ∈ I, upper r t) ≤ 2 * C * harmonicPrefix N ^ 2 := by
    calc
      _ ≤ ∑ t ∈ Finset.Ico 1 N, ∑ r ∈ Finset.Ico 1 N, upper r t := by
        refine (Finset.sum_le_sum fun t _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun r _ _ ↦ upper_nonneg r t)).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
          (fun t _ _ ↦ Finset.sum_nonneg fun r _ ↦ upper_nonneg r t)
      _ = C * (∑ t ∈ Finset.Ico 1 N, ∑ r ∈ Finset.Ico 1 t,
          1 / ((t : ℝ) * (min r (t - r) : ℕ))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have hfilter : (Finset.Ico 1 N).filter (fun r ↦ r < t) = Finset.Ico 1 t := by
          ext r
          have htN := (Finset.mem_Ico.mp ht).2
          simp only [Finset.mem_filter, Finset.mem_Ico]
          omega
        simp only [upper, ← Finset.sum_filter, hfilter, Finset.mul_sum, div_eq_mul_inv, one_mul]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (sum_two_radius_kernel_le N) hC
        linarith
  rw [integral_eventCount_sq hB]
  change (∑ r ∈ I, ∑ t ∈ I, μ.real (B r ∩ B t)) ≤ _
  calc
    _ ≤ (∑ r ∈ I, ∑ t ∈ I, (diag r t + (upper r t + upper t r))) :=
      Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun t ht ↦ hterm r hr t ht
    _ ≤ _ := by
      simp_rw [Finset.sum_add_distrib]
      have hswap : (∑ r ∈ I, ∑ t ∈ I, upper r t) = ∑ t ∈ I, ∑ r ∈ I, upper r t :=
        Finset.sum_comm
      rw [hswap]
      linarith

include hB in
/-- Single-radius bounds of order 1/r and the stopped-test two-radius
bounds give a uniform positive probability of infinitely many successes. -/
theorem measure_infinitely_often_ge_of_two_radius (R₀ : ℕ) {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hlo : ∀ r ≥ R₀, c / (r : ℝ) ≤ μ.real (B r))
    (hhi : ∀ r ≥ R₀, μ.real (B r) ≤ C / (r : ℝ))
    (hpair : ∀ r t, R₀ ≤ r → r < t →
      μ.real (B r ∩ B t) ≤ C / ((t : ℝ) * (min r (t - r) : ℕ))) :
    ENNReal.ofReal (c ^ 2 / (20 * C)) ≤ μ (⋂ R : ℕ, ⋃ n ≥ R, B n) := by
  apply measure_infinitely_often_ge_of_tail_moments B hB
  intro R
  let S := max 1 (max R₀ R)
  have hS : 1 ≤ S := le_max_left _ _
  have hS₀ : R₀ ≤ S := (le_max_left R₀ R).trans (le_max_right _ _)
  have hRS : R ≤ S := (le_max_right R₀ R).trans (le_max_right _ _)
  obtain ⟨N, _, hH, hhalf⟩ := exists_harmonic_tail_ge_half S hS
  let H := harmonicPrefix N
  let I := Finset.Ico S N
  let m := c * H / 2
  let M := 5 * C * H ^ 2
  have hHpos : 0 < H := by linarith
  have hm : 0 < m := by dsimp [m]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨eventCount B I, m, M, integrable_eventCount hB I, integrable_eventCount_sq hB I,
    ?_, hm, hM, ?_, ?_, ?_⟩
  · intro s hs
    unfold eventCount
    apply Finset.sum_eq_zero
    intro r hr
    have hrR : R ≤ r := hRS.trans (Finset.mem_Ico.mp hr).1
    have hnot : s ∉ B r := fun hb ↦
      hs (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨hrR, hb⟩⟩)
    exact Set.indicator_of_notMem hnot _
  · rw [integral_eventCount hB]
    have hsum : (∑ r ∈ I, c / (r : ℝ)) ≤ ∑ r ∈ I, μ.real (B r) :=
      Finset.sum_le_sum fun r hr ↦ hlo r (hS₀.trans (Finset.mem_Ico.mp hr).1)
    have hfactor : (∑ r ∈ I, c / (r : ℝ)) = c * ∑ r ∈ I, 1 / (r : ℝ) := by
      rw [Finset.mul_sum]
      simp [div_eq_mul_inv]
    rw [hfactor] at hsum
    have hx := mul_le_mul_of_nonneg_left hhalf hc.le
    dsimp [m, H, I] at *
    linarith
  · have hbound := integral_eventCount_sq_le hB (N := N) hS hC.le
      (fun r hr ↦ hhi r (hS₀.trans hr)) (fun r t hr ht ↦ hpair r t (hS₀.trans hr) ht)
    have hquad : H ≤ H ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ H by linarith) (show 0 ≤ H - 1 by linarith)]
    have hx := mul_le_mul_of_nonneg_left hquad hC.le
    dsimp [M, H, I] at *
    linarith
  · have he : m ^ 2 / M = c ^ 2 / (20 * C) := by
      dsimp [m, M]
      field_simp
      norm_num
    rw [he]

end EventCount

end Lorentz.UniqueRay
