import LorentzMirror.Escape.Coefficient.MarkBudget
import LorentzMirror.Escape.Coefficient.OpportunityCount
import LorentzMirror.Escape.Coefficient.ShortReturn
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace LorentzMirror.Escape.Coefficient

/-- A simple exponential form of the binomial union bound above six times
the mean. The all-success count only needs this upper bound. -/
theorem binomial_mark_tail (M k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hk : 6*p*M ≤ k) :
    (M.choose k : ℝ) * p^k ≤ Real.exp (-p*M) := by
  by_cases hM : k ≤ M
  · have hterm : (2*p)^k * (M.choose k : ℝ) ≤ (2*p+1)^M := by
      rw [add_pow]
      simp only [one_pow, mul_one]
      exact Finset.single_le_sum (f := fun i => (2*p)^i * (M.choose i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hM))
    have htop : (2*p+1)^M ≤ Real.exp (2*p*M) := by
      rw [mul_comm (2*p), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2*p)]) _
    have hlog : (1/2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
      norm_num at h ⊢
      linarith
    have hbot : Real.exp (3*p*M) ≤ (2 : ℝ)^k := by
      rw [← Real.exp_log (show (0:ℝ)<2 by norm_num), ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hlog)]
    have hx : (M.choose k : ℝ) * p^k * Real.exp (3*p*M) ≤ Real.exp (2*p*M) := by
      calc
        _ ≤ (M.choose k : ℝ) * p^k * (2:ℝ)^k :=
          mul_le_mul_of_nonneg_left hbot (by positivity)
        _ = (2*p)^k * (M.choose k : ℝ) := by rw [mul_pow]; ring
        _ ≤ _ := hterm.trans htop
    apply (le_div_iff₀ (Real.exp_pos (3*p*M))).mpr hx |>.trans_eq
    rw [← Real.exp_sub]
    congr 1
    ring
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hM)]
    simp; exact (Real.exp_pos _).le

noncomputable def shortMarkCap (p : ℝ) : ℕ := ⌈6*p*cutoff p⌉₊ + 1

theorem cutoff_mul_bounds {p : ℝ} (hp : 0 < p) :
    (Real.log (1/p))^2 ≤ p * cutoff p ∧ p * cutoff p ≤ (Real.log (1/p))^2 + p := by
  let x := (Real.log (1/p))^2 / p
  have hx : 0 ≤ x := by unfold x; positivity
  have hlow : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil _
  have hu : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have he : p*x = (Real.log (1/p))^2 := by dsimp [x]; field_simp
  change _ ≤ p * (⌈x⌉₊ : ℝ) ∧ p * (⌈x⌉₊ : ℝ) ≤ _
  constructor
  · rw [← he]; exact mul_le_mul_of_nonneg_left hlow hp.le
  · rw [← he, ← mul_add_one p]
    exact (mul_lt_mul_of_pos_left hu hp).le

theorem shortMarkCap_bounds {p : ℝ} (hp : 0 < p) :
    6*p*cutoff p ≤ (shortMarkCap p - 1 : ℕ) ∧
    (shortMarkCap p : ℝ) ≤ 6*((Real.log (1/p))^2 + p) + 2 := by
  have hl := Nat.le_ceil (6*p*cutoff p)
  have hu := Nat.ceil_lt_add_one (show 0 ≤ 6*p*cutoff p by positivity)
  have hb := (cutoff_mul_bounds hp).2
  unfold shortMarkCap
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  exact ⟨hl, by linarith⟩

theorem shortMarkCap_failure (s : State d) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    markedEnvironmentLaw d p {η | shortMarkCap p < (knownMarks s η (cutoff p)).card} ≤
      ENNReal.ofReal (Real.exp (-(Real.log (1/p))^2)) := by
  have he : {η | shortMarkCap p < (knownMarks s η (cutoff p)).card} =
      {η | shortMarkCap p + 1 ≤ (knownMarks s η (cutoff p)).card} := rfl
  rw [he]
  apply (knownMarks_tail s (cutoff p) (shortMarkCap p) ⟨hp.1.le, hp.2.le⟩).trans
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hp.1.le, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply (binomial_mark_tail _ _ hp.1.le
    ((shortMarkCap_bounds hp.1).1.trans (by exact_mod_cast Nat.sub_le (shortMarkCap p) 1))).trans
  exact Real.exp_le_exp.mpr (by linarith [(cutoff_mul_bounds hp.1).1])

theorem eventually_shortMarkCap_le :
    ∀ᶠ p : ℝ in 𝓝[>] 0, (shortMarkCap p : ℝ) ≤ 14 * |Real.log p|^2 := by
  have hl := Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))
  filter_upwards [hl, Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hl hp
  have hb := (shortMarkCap_bounds hp.1).2
  rw [one_div, Real.log_inv] at hb
  have he : 1 ≤ (Real.log p)^2 := by nlinarith
  rw [sq_abs]
  linarith [hp.2]

theorem cap_failure_rate :
    Tendsto (fun p : ℝ => Real.exp (-(Real.log (1/p))^2) / p) (𝓝[>] 0) (𝓝 0) := by
  have hl := Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-2))
  apply squeeze_zero' (f := fun p => Real.exp (-(Real.log (1/p))^2) / p) (g := id)
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with p hp
    have hp' : 0 < p := hp
    positivity
  · filter_upwards [hl, self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with p hl hp
    have hp' : 0 < p := hp
    rw [id, div_le_iff₀ hp', ← sq, ← Real.exp_log hp', ← Real.exp_nat_mul, one_div, Real.log_inv]
    exact Real.exp_le_exp.mpr (by norm_num; nlinarith)
  · exact tendsto_id.mono_left nhdsWithin_le_nhds

theorem shortCoincidence_rate (d : ℕ) :
    Tendsto (fun p : ℝ =>
      ((((1 + 2*d*shortMarkCap p) * (shortMarkCap p + 1) : ℕ) : ℝ)^2 * p^2) / p)
      (𝓝[>] 0) (𝓝 0) := by
  let C : ℝ := ((1 + 28*(d:ℝ)) * 15)^2
  have ht := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (8:ℝ)
    (by norm_num : (-1:ℝ)<0)).tendsto_div_nhds_zero
  have hg : Tendsto (fun p : ℝ => C * (|Real.log p|^8 * p)) (𝓝[>] 0) (𝓝 0) := by
    have he : Tendsto (fun p : ℝ => |Real.log p|^8 * p) (𝓝[>] 0) (𝓝 0) := by
      simpa only [show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_neg_one,
        div_inv_eq_mul] using ht
    simpa using he.const_mul C
  apply squeeze_zero' _ _ hg
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with p hp
    have hp' : 0 < p := hp
    positivity
  · have hl := Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))
    filter_upwards [eventually_shortMarkCap_le, hl, Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)]
      with p hc hl hp
    let x : ℝ := |Real.log p|^2
    have hx : 1 ≤ x := by dsimp [x]; rw [sq_abs]; nlinarith
    have h₁ : 1 + 2*(d:ℝ)*shortMarkCap p ≤ (1+28*(d:ℝ))*x := by
      calc
        _ ≤ x + 2*(d:ℝ)*(14*x) := by gcongr
        _ = _ := by ring
    have h₂ : (shortMarkCap p : ℝ)+1 ≤ 15*x := by dsimp [x] at *; linarith
    have hp' : 0 < p := hp.1
    push_cast
    rw [pow_succ p 1, pow_one, ← mul_assoc, mul_div_cancel_right₀ _ hp'.ne']
    calc
      _ ≤ (((1+28*(d:ℝ))*x)*(15*x))^2 * p := by gcongr
      _ = _ := by dsimp [C,x]; ring

/-- Exceptional explorations in the logarithmic short window. -/
def badShortExploration (s : State d) (p : ℝ) : Set (MarkedEnvironment d) :=
  {η | shortMarkCap p < (knownMarks s η (cutoff p)).card} ∪
  {η | ∃ j k : ℕ, k < cutoff p ∧ j < k ∧
      η ∈ cappedOpportunity s (shortMarkCap p) j ∧ η ∈ markAtNext s j ∧
      η ∈ cappedOpportunity s (shortMarkCap p) k ∧ η ∈ markAtNext s k}

theorem badShortExploration_le (s : State d) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (markedEnvironmentLaw d p (badShortExploration s p)).toReal ≤
      Real.exp (-(Real.log (1/p))^2) +
      ((((1 + 2*d*shortMarkCap p) * (shortMarkCap p + 1) : ℕ) : ℝ)^2 * p^2) := by
  have hnonneg : 0 ≤ Real.exp (-(Real.log (1/p))^2) +
      ((((1 + 2*d*shortMarkCap p) * (shortMarkCap p + 1) : ℕ) : ℝ)^2 * p^2) :=
    add_nonneg (Real.exp_pos _).le (by positivity)
  rw [← ENNReal.toReal_ofReal hnonneg]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
  rw [ENNReal.ofReal_add (Real.exp_pos _).le (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow hp.1.le, ENNReal.ofReal_natCast]
  refine (measure_union_le _ _).trans (add_le_add (shortMarkCap_failure s hp) ?_)
  exact cappedCoincidences_le s _ _ ⟨hp.1.le,hp.2.le⟩

/-- The combined failure probability of the actual capped exploration is
little-o of the mirror density. -/
theorem badShortExploration_rate (s : State d) :
    Tendsto (fun p : ℝ => (markedEnvironmentLaw d p (badShortExploration s p)).toReal / p)
      (𝓝[>] 0) (𝓝 0) := by
  have he := cap_failure_rate.add (shortCoincidence_rate d)
  rw [add_zero] at he
  apply squeeze_zero' _ _ he
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with p hp
    exact div_nonneg ENNReal.toReal_nonneg (show 0 < p from hp).le
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with p hp
    rw [← add_div]
    exact div_le_div_of_nonneg_right (badShortExploration_le s hp) hp.1.le

end LorentzMirror.Escape.Coefficient
