import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

open Filter
open scoped BigOperators Topology

namespace LorentzMirror.Moments

/-- Probability weights in the size-biased geometric average. The index
`n` corresponds to a physical spacing of `n + 1`. -/
def geometricTraceWeight (rate : ℝ) (n : ℕ) : ℝ :=
  rate ^ 2 * ((n : ℝ) + 1) * (1 - rate) ^ n

theorem geometricTraceWeight_nonneg {rate : ℝ} (hr : rate ≤ 1) (n : ℕ) :
    0 ≤ geometricTraceWeight rate n :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (pow_nonneg (sub_nonneg.mpr hr) _)

theorem geometricTraceWeight_hasSum {rate : ℝ} (hpos : 0 < rate) (hmax : rate ≤ 1) :
    HasSum (geometricTraceWeight rate) 1 := by
  have hrate : ‖1 - rate‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmax)]
    linarith
  have h0 := hasSum_geometric_of_norm_lt_one hrate
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hrate
  have hsum := (h1.add h0).mul_left (rate ^ 2)
  have hterm :
      (fun n : ℕ => rate ^ 2 * ((n : ℝ) * (1 - rate) ^ n + (1 - rate) ^ n)) =
        geometricTraceWeight rate := by
    funext n
    unfold geometricTraceWeight
    ring
  change HasSum (fun n : ℕ => rate ^ 2 * ((n : ℝ) * (1 - rate) ^ n + (1 - rate) ^ n)) _ at hsum
  rw [hterm] at hsum
  convert hsum using 1
  have hne : rate ≠ 0 := ne_of_gt hpos
  simp only [sub_sub_cancel]
  field_simp
  ring

theorem geometricTraceWeight_tendsto_zero (n : ℕ) :
    Tendsto (fun rate => geometricTraceWeight rate n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun rate => geometricTraceWeight rate n) := by
    unfold geometricTraceWeight
    fun_prop
  simpa [ContinuousWithinAt, geometricTraceWeight] using hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)

/-- Probability weights that escape every finite set preserve a convergent
real sequence's limit. The weights may depend on any filtered parameter. -/
theorem weighted_trace_tendsto {J : Type*} {l : Filter J} {w : J → ℕ → ℝ}
    {a : ℕ → ℝ} {limit : ℝ} (ha : Tendsto a atTop (𝓝 limit))
    (hsum : ∀ᶠ j in l, HasSum (w j) 1)
    (hpos : ∀ᶠ j in l, ∀ n, 0 ≤ w j n)
    (hzero : ∀ n, Tendsto (fun j => w j n) l (𝓝 0)) :
    Tendsto (fun j => ∑' n, w j n * a n) l (𝓝 limit) := by
  have habs : ∃ C : ℝ, ∀ n, |a n - limit| ≤ C := by
    obtain ⟨R, _, hR⟩ := cauchySeq_bdd (Tendsto.cauchySeq ha)
    refine ⟨R + |a 0 - limit|, fun n => ?_⟩
    have hd : |a n - a 0| ≤ R := le_of_lt (by simpa [Real.dist_eq] using hR n 0)
    calc
      _ = |(a n - a 0) + (a 0 - limit)| := by congr 1; ring
      _ ≤ |a n - a 0| + |a 0 - limit| := abs_add_le _ _
      _ ≤ _ := add_le_add_left hd _
  obtain ⟨C, hC⟩ := habs
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 ha) (ε / 2) (by positivity))
  have hsmall : ∀ᶠ j in l, |∑ n ∈ Finset.range N, w j n * (a n - limit)| < ε / 2 := by
    have hl : Tendsto (fun j => ∑ n ∈ Finset.range N, w j n * (a n - limit)) l (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range N)
        (fun n _ => (hzero n).mul_const (a n - limit))
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.1 hl) (ε / 2) (by positivity)
  filter_upwards [hsum, hpos, hsmall] with j hj hp hs
  let b : ℕ → ℝ := fun n => w j n * (a n - limit)
  have hbn : Summable (fun n => |b n|) := by
    apply Summable.of_nonneg_of_le (fun n => abs_nonneg (b n)) _ (hj.summable.mul_right C)
    intro n
    rw [show b n = w j n * (a n - limit) from rfl, abs_mul, abs_of_nonneg (hp n)]
    exact mul_le_mul_of_nonneg_left (hC n) (hp n)
  have hb : Summable b := .of_norm (by simpa [Real.norm_eq_abs] using hbn)
  have hc : Summable (fun n => w j n * limit) := hj.summable.mul_right limit
  have hdiff : (∑' n, w j n * a n) - limit = ∑' n, b n := by
    rw [show (fun n => w j n * a n) = fun n => b n + w j n * limit by
          funext n; dsimp [b]; ring,
      Summable.tsum_add hb hc, tsum_mul_right, hj.tsum_eq, one_mul, add_sub_cancel_right]
  have hpref : 0 ≤ ∑ n ∈ Finset.range N, w j n :=
    Finset.sum_nonneg fun n _ => hp n
  have hwtail : (∑' n : ℕ, w j (n + N)) ≤ 1 := by
    have hh := hj.summable.sum_add_tsum_nat_add N
    rw [hj.tsum_eq] at hh
    linarith
  have htail : |∑' n : ℕ, b (n + N)| ≤ ε / 2 := by
    have hbs : Summable (fun n : ℕ => |b (n + N)|) := (summable_nat_add_iff N).2 hbn
    calc
      _ ≤ ∑' n : ℕ, |b (n + N)| := by
        simpa [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun n : ℕ => b (n + N)) (by simpa [Real.norm_eq_abs] using hbs)
      _ ≤ ∑' n : ℕ, w j (n + N) * (ε / 2) := by
        apply hbs.tsum_le_tsum _ (((summable_nat_add_iff N).2 hj.summable).mul_right _)
        intro n
        have he : |a (n + N) - limit| ≤ ε / 2 := le_of_lt (by
          simpa [Real.dist_eq] using hN (n + N) (by omega))
        rw [show b (n + N) = w j (n + N) * (a (n + N) - limit) from rfl,
          abs_mul, abs_of_nonneg (hp _)]
        exact mul_le_mul_of_nonneg_left he (hp _)
      _ ≤ _ := by
        rw [tsum_mul_right]
        nlinarith [mul_le_mul_of_nonneg_right hwtail (show 0 ≤ ε / 2 by positivity)]
  rw [Real.dist_eq, hdiff, ← hb.sum_add_tsum_nat_add N]
  exact (abs_add_le _ _).trans_lt (by linarith)

theorem geometricTrace_tendsto {a : ℕ → ℝ} {v : ℝ} (ha : Tendsto a atTop (𝓝 v)) :
    Tendsto (fun rate => ∑' n, geometricTraceWeight rate n * a n) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
  have hrate : ∀ᶠ rate : ℝ in 𝓝[>] (0 : ℝ), 0 < rate ∧ rate ≤ 1 := by
    have h0 : ∀ᶠ rate : ℝ in 𝓝[>] (0 : ℝ), 0 < rate := self_mem_nhdsWithin
    have h1 : ∀ᶠ rate : ℝ in 𝓝[>] (0 : ℝ), rate ≤ 1 :=
      (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
    exact h0.and h1
  exact weighted_trace_tendsto ha (hrate.mono fun _ h => geometricTraceWeight_hasSum h.1 h.2)
    (hrate.mono fun _ h n => geometricTraceWeight_nonneg h.2 n) geometricTraceWeight_tendsto_zero

end LorentzMirror.Moments
