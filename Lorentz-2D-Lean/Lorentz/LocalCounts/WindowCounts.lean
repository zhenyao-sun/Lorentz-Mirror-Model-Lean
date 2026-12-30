module

public import Lorentz.LocalCounts.TerminalPaths
public import Lorentz.LocalCounts.Consequences
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.LocalCounts

open MeasureTheory
open scoped BigOperators
open Classical

section Windows

variable {sites : Finset Vertex} {W J : Type*} [Fintype J]
    (window : J → W) (inside : W → Finset Vertex)
    (a : ∀ j, CutStub (inside (window j))) (test : J → List Dart → Prop)

noncomputable abbrev windowCount := Adaptive.terminalCount window inside a test

theorem windowCount_extend (hinside : ∀ w, inside w ⊆ sites) (ω : Config) :
    windowCount window inside a test (Adaptive.extendFilling sites (fun v => ω v)) =
      windowCount window inside a test ω := by
  unfold windowCount Adaptive.terminalCount
  congr 1
  ext j
  simp [Adaptive.trace_eq_extendFilling_restrict (hinside (window j))]

/-- All real functions of the finite count are integrable under any finite configuration law. -/
theorem integrable_windowCount_comp (hinside : ∀ w, inside w ⊆ sites)
    (μ : Measure Config) [IsFiniteMeasure μ] (g : ℕ → ℝ) :
    Integrable (fun ω => g (windowCount window inside a test ω)) μ := by
  let restrictConfig (ω : Config) (v : sites) := ω v
  have hmeas : Measurable restrictConfig := .of_eval fun v => measurable_pi_apply v.val
  let F (x : sites → Pairing) := g (windowCount window inside a test (Adaptive.extendFilling sites x))
  have hF : Integrable F (μ.map restrictConfig) := Integrable.of_finite
  have hh := hF.comp_aemeasurable hmeas.aemeasurable
  simpa only [Function.comp_def, F, restrictConfig, windowCount_extend window inside a test hinside]
    using hh

theorem logMoment_windowCount (hinside : ∀ w, inside w ⊆ sites)
    (hdisj : Pairwise fun u v => Disjoint (inside u) (inside v))
    (ha : ∀ j k, (a j).dart = (a k).dart → j = k)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (t : ℝ) :
    Real.log (∫ ω, Real.exp (t * (windowCount window inside a test ω : ℝ)) ∂iidLaw q hq) ≤
      (Real.exp (96 * t) - 1) * (∫ ω, (windowCount window inside a test ω : ℝ) ∂iidLaw q hq) / 96 := by
  have he (ω : Config) :
      Adaptive.terminalScore window inside a (fun j l => if test j l then 1 else 0) ω =
        (windowCount window inside a test ω : ℝ) := by
    simp only [Adaptive.terminalScore, windowCount, Adaptive.terminalCount, Finset.card_eq_sum_ones,
      Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : test j ((a j).trace ω) <;> simp [h]
  simpa only [he] using Adaptive.disjointTerminal_log_moment window inside hinside a q hq hdisj ha
    (fun j l => if test j l then 1 else 0)
    (fun j l => by split <;> norm_num) (fun j l => by split <;> norm_num) t

/-- Fixed relative deviation bounds for the pooled oriented count on pairwise disjoint
windows, including the case of one window and arbitrary fixed tests. -/
theorem relative_tails_windowCount (hinside : ∀ w, inside w ⊆ sites)
    (hdisj : Pairwise fun u v => Disjoint (inside u) (inside v))
    (ha : ∀ j k, (a j).dart = (a k).dart → j = k)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let N (ω : Config) := (windowCount window inside a test ω : ℝ)
    let M := ∫ ω, N ω ∂iidLaw q hq
    (iidLaw q hq).real {ω | (1 + δ) * M ≤ N ω} ≤ Real.exp (-(δ ^ 2 * M) / 384) ∧
    (iidLaw q hq).real {ω | N ω ≤ (1 - δ) * M} ≤ Real.exp (-(δ ^ 2 * M) / 384) := by
  simpa only [show (4 : ℝ) * 96 = 384 by norm_num] using
    relative_tails_of_exponential_tail _ _ 96 _ δ (by norm_num)
    (integral_nonneg fun _ => Nat.cast_nonneg _) hδ hδ₁
    (Adaptive.disjointTerminal_count_tail window inside hinside a q hq hdisj ha test)

/-- A geometric crossing-mean lower bound gives a lower tail at half that scale.
The tests may select an orientation or a prescribed pair of sides. -/
theorem windowCount_lower_tail_half_scale (hinside : ∀ w, inside w ⊆ sites)
    (hdisj : Pairwise fun u v => Disjoint (inside u) (inside v))
    (ha : ∀ j k, (a j).dart = (a k).dart → j = k)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (K : ℝ)
    (hmean : K ≤ ∫ ω, (windowCount window inside a test ω : ℝ) ∂iidLaw q hq) :
    (iidLaw q hq).real {ω | (windowCount window inside a test ω : ℝ) ≤ K / 2} ≤
      Real.exp (-K / 1536) := by
  simpa only [show (16 : ℝ) * 96 = 1536 by norm_num] using
    lower_tail_half_scale (iidLaw q hq) (fun ω => (windowCount window inside a test ω : ℝ))
      96 _ K (by norm_num) (integral_nonneg fun _ => Nat.cast_nonneg _) hmean
      (Adaptive.disjointTerminal_count_tail window inside hinside a q hq hdisj ha test)

/-- An expected-count bound at scale `K ≥ 1` gives a quadratic bound on the second moment. -/
theorem second_moment_windowCount (hinside : ∀ w, inside w ⊆ sites)
    (hdisj : Pairwise fun u v => Disjoint (inside u) (inside v))
    (ha : ∀ j k, (a j).dart = (a k).dart → j = k)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (K : ℝ) (hK : 1 ≤ K)
    (hmean : (∫ ω, (windowCount window inside a test ω : ℝ) ∂iidLaw q hq) ≤ K) :
    (∫ ω, (windowCount window inside a test ω : ℝ) ^ 2 ∂iidLaw q hq) ≤
      2 * (96 : ℝ) ^ 2 * Real.exp (2 / 96) * K ^ 2 := by
  let μ := iidLaw q hq
  let N (ω : Config) := (windowCount window inside a test ω : ℝ)
  have hK₀ : 0 < K := by linarith
  have hI := integrable_windowCount_comp window inside a test hinside μ
    (fun n => Real.exp ((n : ℝ) / (96 * K)))
  have hpos : 0 < ∫ ω, Real.exp (N ω / (96 * K)) ∂μ := by
    have h : (1 : ℝ) ≤ ∫ ω, Real.exp (N ω / (96 * K)) ∂μ := by
      simpa using integral_mono (integrable_const (1 : ℝ)) hI
        (fun ω => Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) (by positivity)))
    linarith
  apply second_moment_of_log_moment μ N 96 K (by norm_num) hK
    (fun _ => Nat.cast_nonneg _) hmean hI hpos
  have h := logMoment_windowCount window inside a test hinside hdisj ha q hq (1 / (96 * K))
  change Real.log (∫ ω, Real.exp ((1 / (96 * K)) * N ω) ∂μ) ≤
    (Real.exp (96 * (1 / (96 * K))) - 1) * (∫ ω, N ω ∂μ) / 96 at h
  rw [show (96 : ℝ) * (1 / (96 * K)) = 1 / K by field_simp] at h
  simpa only [one_div_mul_eq_div] using h

end Windows

section OneWindow

variable {inside : Finset Vertex}

/-- All points on the terminal trace inside a prescribed closed region. For a rectangular window,
intersecting its closure with the end bonds clips them at their actual boundary crossings. -/
def tracePoints (region : Set Point) (l : List Dart) : Set Point :=
  {p | p ∈ region ∧ ∃ e ∈ l, ∃ t ∈ Set.Icc (0 : ℝ) 1, e.point t = p}

/-- Euclidean diameter test on the clipped terminal path. -/
def spanTest (region : Set Point) (span : ℝ) (l : List Dart) : Prop :=
  ∃ p ∈ tracePoints region l, ∃ q ∈ tracePoints region l, span ≤ euclideanDistance p q

theorem tracePoints_reverse (region : Set Point) (l : List Dart) :
    tracePoints region (l.reverse.map Dart.reverse) = tracePoints region l := by
  ext p
  constructor
  · rintro ⟨hp, d, hd, t, ht, he⟩
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hd
    have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨hp, e, List.mem_reverse.mp he', 1 - t, ht', ?_⟩
    simpa using (Dart.point_reverse e.reverse t).trans he
  · rintro ⟨hp, e, he, t, ht, he'⟩
    have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨hp, e.reverse, List.mem_map.mpr ⟨e, List.mem_reverse.mpr he, rfl⟩, 1 - t, ht',
      (e.point_reverse t).trans he'⟩

theorem spanTest_reverse (region : Set Point) (span : ℝ) (l : List Dart) :
    spanTest region span (l.reverse.map Dart.reverse) ↔ spanTest region span l := by
  simp only [spanTest, tracePoints_reverse]

/-- Number of physical terminal paths in the window passing the clipped diameter test. -/
noncomputable def longCount (inside : Finset Vertex) (region : Set Point)
    (span : ℝ) (ω : Config) : ℕ :=
  unorientedCount (inside := inside) (spanTest region span) ω

noncomputable abbrev orientedWindowCount (inside : Finset Vertex) (test : List Dart → Prop) :=
  windowCount (fun _ : CutStub inside => ()) (fun _ => inside) id (fun _ => test)

theorem orientedLongCount_eq (inside : Finset Vertex) (region : Set Point) (span : ℝ)
    (ω : Config) :
    orientedWindowCount inside (spanTest region span) ω = 2 * longCount inside region span ω :=
  orientedCount_eq_two_mul _ (spanTest_reverse region span) ω

/-- Long count integrability transfers from the finite, oriented count using the exact factor two. -/
theorem integrable_longCount_comp (inside : Finset Vertex) (region : Set Point) (span : ℝ)
    (μ : Measure Config) [IsFiniteMeasure μ] (g : ℕ → ℝ) :
    Integrable (fun ω => g (longCount inside region span ω)) μ := by
  have h := integrable_windowCount_comp (sites := inside) (fun _ : CutStub inside => ())
    (fun _ => inside) id (fun _ => spanTest region span) (fun _ => Finset.Subset.rfl)
    μ (fun n => g (n / 2))
  simpa only [show ∀ ω, windowCount (fun _ : CutStub inside => ()) (fun _ => inside) id
      (fun _ => spanTest region span) ω / 2 = longCount inside region span ω by
    intro ω
    change orientedWindowCount inside (spanTest region span) ω / 2 = _
    rw [orientedLongCount_eq, Nat.mul_comm, Nat.mul_div_cancel _ (by decide)]] using h

theorem logMoment_longCount (inside : Finset Vertex) (region : Set Point) (span : ℝ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (t : ℝ) :
    Real.log (∫ ω, Real.exp (t * (longCount inside region span ω : ℝ)) ∂iidLaw q hq) ≤
      (Real.exp (48 * t) - 1) * (∫ ω, (longCount inside region span ω : ℝ) ∂iidLaw q hq) / 48 := by
  have h := logMoment_windowCount (sites := inside) (fun _ : CutStub inside => ())
    (fun _ => inside) id (fun _ => spanTest region span) (fun _ => Finset.Subset.rfl)
    (fun _ _ h => (h rfl).elim) (fun _ _ h => stub_eq_of_dart_eq h) q hq (t / 2)
  change Real.log (∫ ω, Real.exp (t / 2 *
      (orientedWindowCount inside (spanTest region span) ω : ℝ)) ∂iidLaw q hq) ≤
    (Real.exp (96 * (t / 2)) - 1) *
      (∫ ω, (orientedWindowCount inside (spanTest region span) ω : ℝ) ∂iidLaw q hq) / 96 at h
  simp only [orientedLongCount_eq, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [integral_const_mul] at h
  convert h using 1
  · congr 1
    apply integral_congr_ae
    filter_upwards [] with ω
    congr 1; ring
  · rw [show (96 : ℝ) * (t / 2) = 48 * t by ring]
    ring

/-- The physical unoriented count has the coefficient 48. -/
theorem exponential_tail_longCount (inside : Finset Vertex) (region : Set Point) (span : ℝ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (t level : ℝ) :
    (iidLaw q hq).real {ω | level ≤ t * (longCount inside region span ω : ℝ)} ≤
      Real.exp ((Real.exp (48 * t) - 1) * (∫ ω, (longCount inside region span ω : ℝ) ∂iidLaw q hq) / 48 -
        level) := by
  have h := Adaptive.disjointTerminal_count_tail (sites := inside)
    (fun _ : CutStub inside => ()) (fun _ => inside) (fun _ => Finset.Subset.rfl)
    id q hq (fun _ _ h => (h rfl).elim) (fun _ _ h => stub_eq_of_dart_eq h)
    (fun _ => spanTest region span) (t / 2) level
  change (iidLaw q hq).real {ω | level ≤ t / 2 *
      (orientedWindowCount inside (spanTest region span) ω : ℝ)} ≤
    Real.exp ((Real.exp (96 * (t / 2)) - 1) *
      (∫ ω, (orientedWindowCount inside (spanTest region span) ω : ℝ) ∂iidLaw q hq) / 96 - level) at h
  simp only [orientedLongCount_eq, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [integral_const_mul] at h
  convert h using 1
  · congr 1
    ext ω
    change (level ≤ t * (longCount inside region span ω : ℝ)) ↔
      (level ≤ t / 2 * (2 * (longCount inside region span ω : ℝ)))
    rw [show t / 2 * (2 * (longCount inside region span ω : ℝ)) =
      t * (longCount inside region span ω : ℝ) by ring]
  · rw [show (96 : ℝ) * (t / 2) = 48 * t by ring]
    congr 1; ring

theorem relative_tails_longCount (inside : Finset Vertex) (region : Set Point) (span : ℝ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let N (ω : Config) : ℝ := longCount inside region span ω
    let M := ∫ ω, N ω ∂iidLaw q hq
    (iidLaw q hq).real {ω | (1 + δ) * M ≤ N ω} ≤ Real.exp (-(δ ^ 2 * M) / 192) ∧
    (iidLaw q hq).real {ω | N ω ≤ (1 - δ) * M} ≤ Real.exp (-(δ ^ 2 * M) / 192) := by
  simpa only [show (4 : ℝ) * 48 = 192 by norm_num] using
    relative_tails_of_exponential_tail _ _ 48 _ δ (by norm_num)
    (integral_nonneg fun _ => Nat.cast_nonneg _) hδ hδ₁
    (exponential_tail_longCount inside region span q hq)

/-- A uniform upper bound on the mean gives a small bad-event probability at twice
that scale, irrespective of how small the actual mean is. -/
theorem longCount_upper_tail_twice_scale (inside : Finset Vertex) (region : Set Point) (span : ℝ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (K : ℝ) (hK : 0 ≤ K)
    (hmean : (∫ ω, (longCount inside region span ω : ℝ) ∂iidLaw q hq) ≤ K) :
    (iidLaw q hq).real {ω | 2 * K ≤ (longCount inside region span ω : ℝ)} ≤
      Real.exp (-K / 192) := by
  simpa only [show (4 : ℝ) * 48 = 192 by norm_num] using
    upper_tail_twice_scale (iidLaw q hq) (fun ω => (longCount inside region span ω : ℝ))
      48 _ K (by norm_num) hK hmean (exponential_tail_longCount inside region span q hq)

theorem second_moment_longCount (inside : Finset Vertex) (region : Set Point) (span : ℝ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (K : ℝ) (hK : 1 ≤ K)
    (hmean : (∫ ω, (longCount inside region span ω : ℝ) ∂iidLaw q hq) ≤ K) :
    (∫ ω, (longCount inside region span ω : ℝ) ^ 2 ∂iidLaw q hq) ≤
      2 * (48 : ℝ) ^ 2 * Real.exp (2 / 48) * K ^ 2 := by
  let μ := iidLaw q hq
  let N (ω : Config) := (longCount inside region span ω : ℝ)
  have hK₀ : 0 < K := by linarith
  have hI := integrable_longCount_comp inside region span μ
    (fun n => Real.exp ((n : ℝ) / (48 * K)))
  have hpos : 0 < ∫ ω, Real.exp (N ω / (48 * K)) ∂μ := by
    have h : (1 : ℝ) ≤ ∫ ω, Real.exp (N ω / (48 * K)) ∂μ := by
      simpa using integral_mono (integrable_const (1 : ℝ)) hI
        (fun ω => Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) (by positivity)))
    linarith
  apply second_moment_of_log_moment μ N 48 K (by norm_num) hK
    (fun _ => Nat.cast_nonneg _) hmean hI hpos
  have h := logMoment_longCount inside region span q hq (1 / (48 * K))
  change Real.log (∫ ω, Real.exp ((1 / (48 * K)) * N ω) ∂μ) ≤
    (Real.exp (48 * (1 / (48 * K))) - 1) * (∫ ω, N ω ∂μ) / 48 at h
  rw [show (48 : ℝ) * (1 / (48 * K)) = 1 / K by field_simp] at h
  simpa only [one_div_mul_eq_div] using h

end OneWindow

end Lorentz.LocalCounts
