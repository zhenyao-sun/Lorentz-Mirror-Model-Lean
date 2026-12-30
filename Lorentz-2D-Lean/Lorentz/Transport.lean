module

public import Lorentz.Adaptive.StoppedSet
public import Lorentz.ExposureClockFirst
public import Lorentz.Transport.Seeds
public import Lorentz.ExposureDisintegration
public import Lorentz.ForwardPacking
public import Lorentz.BackwardMoments.ReciprocalBudget
public import Lorentz.NetworkComparison
public import Lorentz.NetworkExterior
public import Lorentz.NetworkFold
public import Lorentz.NetworkPhysicalTrace
public import Lorentz.NetworkPhysicalGrid
public import Lorentz.NetworkScore
public import Lorentz.NetworkSwitch
public import Lorentz.RouteInverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # The scale-time bound for transport

A logarithmic time interval contains every occurrence of one dyadic scale in
the moving band. Integrating over this larger interval avoids any assumptions
about continuity of the active set or of the selected inverse records.
-/

public section

open Filter MeasureTheory Set
open scoped Interval ENNReal

namespace Lorentz.Transport

/-- The time window containing the visits of a fixed diameter to the band.
Here `x` is the logarithm of the diameter divided by the mesh size. -/
def diameterWindow (x L : ℝ) : Set ℝ :=
  Icc (2 * (x - 6 * L)) (2 * (x + (11 / 10) * L))

theorem mem_diameterWindow_of_band {s d D M g : ℝ}
    (hd : 0 < d) (hD : 0 < D) (hM : 0 < M)
    (hg : d * Real.exp (s / 2) / M ≤ g)
    (hlo : g * M ^ (-(1 / 10) : ℝ) ≤ D)
    (hhi : D ≤ M ^ (6 : ℝ) * (d * Real.exp (s / 2))) :
    s ∈ diameterWindow (Real.log (D / d)) (Real.log M) := by
  have hlo' : (d * Real.exp (s / 2) / M) * M ^ (-(1 / 10) : ℝ) ≤ D :=
    (mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hM.le _)).trans hlo
  have hloLog := Real.strictMonoOn_log.monotoneOn
    (show 0 < (d * Real.exp (s / 2) / M) * M ^ (-(1 / 10) : ℝ) by positivity) hD hlo'
  have hhiLog := Real.strictMonoOn_log.monotoneOn hD
    (show 0 < M ^ (6 : ℝ) * (d * Real.exp (s / 2)) by positivity) hhi
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) hM.ne', Real.log_mul hd.ne' (by positivity),
    Real.log_exp, Real.log_rpow hM] at hloLog
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hM,
    Real.log_mul hd.ne' (by positivity), Real.log_exp] at hhiLog
  rw [diameterWindow, mem_Icc, Real.log_div hD.ne' hd.ne']
  constructor <;> linarith

private theorem windowIntegrable (x L w : ℝ) :
    Integrable ((diameterWindow x L).indicator (fun _ ↦ w)) :=
  (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

private theorem windowIntegral_le {S T x L w : ℝ}
    (hST : S ≤ T) (hL : 0 ≤ L) (hw : 0 ≤ w) :
    (∫ s in S..T, (diameterWindow x L).indicator (fun _ ↦ w) s) ≤
      ((71 / 5) * L) * w := by
  rw [intervalIntegral.integral_of_le hST]
  calc
    _ ≤ ∫ s, (diameterWindow x L).indicator (fun _ ↦ w) s := by
      apply setIntegral_le_integral (windowIntegrable x L w)
      exact Eventually.of_forall fun s ↦ indicator_nonneg (fun _ _ ↦ hw) s
    _ = _ := by
      rw [diameterWindow, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal
          (show 0 ≤ 2 * (x + (11 / 10) * L) - 2 * (x - 6 * L) by linarith)]
      ring

/-- Integrate an a.e. log-energy drift after replacing the moving band by its
fixed time window for each scale. Constants multiplying the drift are
absorbed in `a` and `weight`. -/
theorem logEnergy_sub_le_scaleTime {ι : Type*} (V : Finset ι)
    (x weight : ι → ℝ) {S T L a : ℝ} {F : ℝ → ℝ}
    (hST : S ≤ T) (hL : 0 ≤ L) (hw : ∀ v ∈ V, 0 ≤ weight v)
    (hF : AbsolutelyContinuousOnInterval (fun s ↦ Real.log (F s)) S T)
    (hdrift : ∀ᵐ s ∂volume, s ∈ Ioc S T →
      deriv (fun t ↦ Real.log (F t)) s ≤
        a + ∑ v ∈ V, (diameterWindow (x v) L).indicator (fun _ ↦ weight v) s) :
    Real.log (F T) - Real.log (F S) ≤
      (T - S) * a + ((71 / 5) * L) * ∑ v ∈ V, weight v := by
  classical
  let f (v : ι) := (diameterWindow (x v) L).indicator (fun _ ↦ weight v)
  have hi (v : ι) : IntervalIntegrable (f v) volume S T := by
    exact (windowIntegrable _ _ _).intervalIntegrable
  have hs : IntervalIntegrable (fun s ↦ ∑ v ∈ V, f v s) volume S T := by
    have heq : (fun s ↦ ∑ v ∈ V, f v s) = ∑ v ∈ V, f v := by
      funext s
      rw [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum V (fun v _ ↦ hi v)
  rw [← hF.integral_deriv_eq_sub]
  calc
    _ ≤ ∫ s in S..T, a + ∑ v ∈ V, f v s := by
      rw [intervalIntegral.integral_of_le hST, intervalIntegral.integral_of_le hST]
      exact setIntegral_mono_ae_restrict hF.intervalIntegrable_deriv.1
        (intervalIntegrable_const.add hs).1 ((ae_restrict_iff' measurableSet_Ioc).2 hdrift)
    _ = (T - S) * a + ∑ v ∈ V, ∫ s in S..T, f v s := by
      rw [intervalIntegral.integral_add intervalIntegrable_const hs,
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_finsetSum fun v _ ↦ hi v]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact add_le_add_right (Finset.sum_le_sum fun v hv ↦
        windowIntegral_le hST hL (hw v hv)) _

/-- A weighted comparison by output and mark. The inverse bound is imposed
after fixing a completed output and a mark in that output. It can be used
with different mark types for active passages and oriented cut stubs and
with different output laws for the two insertions. -/
theorem sum_markedCharge_le_output {R O J : Type*} [DecidableEq O] [DecidableEq J]
    (records : Finset R) (outputs : Finset O) (marks : O → Finset J)
    (out : R → O) (mark : R → J) (inputWeight : R → ℝ)
    (outputWeight : O → ℝ) (score : O → J → ℝ) (cap : ℝ)
    (hout : ∀ r ∈ records, out r ∈ outputs)
    (hmark : ∀ r ∈ records, mark r ∈ marks (out r))
    (hnonneg : ∀ o ∈ outputs, ∀ j ∈ marks o, 0 ≤ score o j)
    (hfiber : ∀ o ∈ outputs, ∀ j ∈ marks o,
      (∑ r ∈ records with out r = o ∧ mark r = j, inputWeight r) ≤ cap * outputWeight o) :
    (∑ r ∈ records, inputWeight r * score (out r) (mark r)) ≤
      cap * ∑ o ∈ outputs, outputWeight o * ∑ j ∈ marks o, score o j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hout]
  have hlocal (o : O) (ho : o ∈ outputs) :
      (∑ r ∈ records with out r = o, inputWeight r * score (out r) (mark r)) ≤
        cap * (outputWeight o * ∑ j ∈ marks o, score o j) := by
    have hm : ∀ r ∈ records.filter (fun r ↦ out r = o), mark r ∈ marks o := by
      intro r hr
      obtain ⟨hr, hro⟩ := Finset.mem_filter.mp hr
      simpa only [hro] using hmark r hr
    rw [← Finset.sum_fiberwise_of_maps_to hm, ← mul_assoc, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    calc
      _ = (∑ r ∈ records with out r = o ∧ mark r = j, inputWeight r) * score o j := by
        rw [Finset.sum_mul, Finset.filter_filter]
        apply Finset.sum_congr rfl
        intro r hr
        obtain ⟨hro, hrj⟩ := (Finset.mem_filter.mp hr).2
        rw [hro, hrj]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hfiber o ho j hj) (hnonneg o ho j hj)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hlocal

/-- The forward score sees heads from `i` onward and the backward score
sees heads strictly before `j`. If both depth hits occur on the same
ordinary wire, the two lists meet only after adding that wire's step. -/
theorem endpoint_gap_sq_le_two_depth_scores (u : ℕ → ℝ) {n i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n + 1) {front back : ℝ} (hf : 0 ≤ front) (hb : 0 ≤ back)
    (hfront : ∀ x y, i ≤ x → x ≤ n → i ≤ y → y ≤ n → (u x - u y)^2 ≤ front)
    (hback : ∀ x y, x < j → y < j → (u x - u y)^2 ≤ back) :
    (u 0 - u n)^2 ≤ 3 * (front + back +
      if i = j ∧ 0 < i ∧ i ≤ n then (u (i - 1) - u i)^2 else 0) := by
  by_cases h0 : i = 0
  · subst i
    simp only [lt_self_iff_false, false_and, and_false, ite_false, add_zero]
    linarith [hfront 0 n (by omega) (by omega) (by omega) (by omega)]
  by_cases hn : j = n + 1
  · have hnot : ¬(i = j ∧ 0 < i ∧ i ≤ n) := by omega
    simp only [hnot, ite_false, add_zero]
    linarith [hback 0 n (by omega) (by omega)]
  by_cases heq : i = j
  · have hcase : i = j ∧ 0 < i ∧ i ≤ n := by omega
    rw [ite_eq_left hcase]
    have h₁ := hback 0 (i - 1) (by omega) (by omega)
    have h₂ := hfront i n (by omega) (by omega) (by omega) (by omega)
    have hbnd : (u 0 - u n)^2 ≤
        3 * ((u 0 - u (i - 1))^2 + (u (i - 1) - u i)^2 + (u i - u n)^2) := by
      nlinarith [sq_nonneg (u 0 - u (i - 1) - (u (i - 1) - u i)),
        sq_nonneg (u 0 - u (i - 1) - (u i - u n)),
        sq_nonneg (u (i - 1) - u i - (u i - u n))]
    linarith
  · have hnot : ¬(i = j ∧ 0 < i ∧ i ≤ n) := by omega
    simp only [hnot, ite_false, add_zero]
    have h₁ := hback 0 i (by omega) (by omega)
    have h₂ := hfront i n (by omega) (by omega) (by omega) (by omega)
    have hbnd : (u 0 - u n)^2 ≤ 2 * ((u 0 - u i)^2 + (u i - u n)^2) := by
      nlinarith [sq_nonneg (u 0 - u i - (u i - u n))]
    linarith

/-- The initial and final energy inequalities turn the integrated
log-energy bound into a bound on the final-to-initial packing ratio. -/
theorem packingRatio_le_of_logEnergy {K M Fstart Fend C c B : ℝ}
    (hM : 0 < M) (hFstart : 0 < Fstart) (hFend : 0 < Fend) (hc : 0 < c)
    (hstart : Fstart ≤ C * M) (hend : c * K ≤ Fend)
    (hbudget : Real.log Fend - Real.log Fstart ≤ B) :
    K / M ≤ (C / c) * Real.exp B := by
  have hratio : Fend / Fstart ≤ Real.exp B := by
    rw [← Real.log_div hFend.ne' hFstart.ne'] at hbudget
    have h := Real.exp_le_exp_of_le hbudget
    rwa [Real.exp_log (div_pos hFend hFstart)] at h
  have hF := (div_le_iff₀ hFstart).1 hratio
  have hK : c * K ≤ Real.exp B * (C * M) :=
    hend.trans (hF.trans (mul_le_mul_of_nonneg_left hstart (Real.exp_pos B).le))
  apply (div_le_iff₀ hM).2
  calc
    K ≤ (Real.exp B * (C * M)) / c := (le_div_iff₀ hc).2 (by linarith only [hK, mul_comm c K])
    _ = (C / c) * Real.exp B * M := by ring

/-- Before the last moderate scale, reciprocal packings are bounded by a
geometric progression in the backwards distance from that scale. -/
theorem sum_inv_before_moderate_le (k : ℕ → ℝ) (i d : ℕ) {m : ℝ} (hm : 0 < m)
    (hk : ∀ r ∈ Finset.range d, m / 2^r ≤ k (i - r)) :
    (∑ r ∈ Finset.range d, (k (i - r))⁻¹) ≤ 2^d / m := by
  have hterm (r : ℕ) (hr : r ∈ Finset.range d) : (k (i-r))⁻¹ ≤ 2^r / m := by
    have hpos : 0 < m / (2 : ℝ)^r := by positivity
    have hle := inv_anti₀ hpos (hk r hr)
    rwa [inv_div] at hle
  calc
    _ ≤ ∑ r ∈ Finset.range d, (2 : ℝ)^r / m := Finset.sum_le_sum hterm
    _ = ((2 : ℝ)^d - 1) / m := by
      rw [← Finset.sum_div]
      congr 1
      clear hterm hk
      induction d with
      | zero => simp
      | succ d ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hm.le

/-- Integrate the drift using the inside and outside circuit bounds. The
inside error is absorbed by the reciprocal packing term since the budget
bounds packing by a constant times `M^2`. -/
theorem logEnergy_sub_le_of_circuitCost (V : Finset ℕ) (inside : ℝ → Finset ℕ)
    (k : ℕ → ℝ) (F : ℝ → ℝ) (W : ℝ → ℕ → ℝ) (outside g : ℝ → ℝ)
    {S T d M U C : ℝ} (hST : S ≤ T) (hd : 0 < d) (hM : 1 ≤ M)
    (hU : 0 ≤ U) (hC : 0 ≤ C)
    (hk : ∀ v ∈ V, 0 < k v ∧ k v ≤ U * M^2)
    (hF : AbsolutelyContinuousOnInterval (fun s ↦ Real.log (F s)) S T)
    (ht : ∀ᵐ s ∂volume, s ∈ Ioc S T →
      0 < F s ∧ inside s ⊆ V ∧ d * Real.exp (s / 2) / M ≤ g s ∧
      (∀ v ∈ inside s, g s * M ^ (-(1 / 10) : ℝ) ≤ 2^v ∧
        (2 : ℝ)^v ≤ M ^ (6 : ℝ) * (d * Real.exp (s / 2))) ∧
      outside s ≤ C * (M^3)⁻¹ * F s ∧
      (∀ v ∈ inside s, W s v ≤ C * ((k v)⁻¹ + (M^3)⁻¹) * F s) ∧
      deriv (fun t ↦ Real.log (F t)) s ≤ C * ((M^2)⁻¹ +
        (outside s + ∑ v ∈ inside s, W s v) / F s)) :
    Real.log (F T) - Real.log (F S) ≤
      (T - S) * (C * (1 + C) * (M^2)⁻¹) +
        ((71 / 5) * Real.log M) * ∑ v ∈ V, C^2 * (1 + U) * (k v)⁻¹ := by
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hM2 : 0 < M^2 := by positivity
  have hM23 : M^2 ≤ M^3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]
    exact le_mul_of_one_le_right hM2.le hM
  have herr : (M^3)⁻¹ ≤ (M^2)⁻¹ := inv_anti₀ hM2 hM23
  have hweight (v : ℕ) (hv : v ∈ V) : 0 ≤ C^2 * (1 + U) * (k v)⁻¹ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (inv_nonneg.mpr (hk v hv).1.le)
  apply logEnergy_sub_le_scaleTime V (fun v ↦ Real.log (2^v / d)) _
    hST (Real.log_nonneg hM) hweight hF
  filter_upwards [ht] with s hs hsin
  obtain ⟨hFs, hsub, hg, hband, hout, hWi, hder⟩ := hs hsin
  let a (v : ℕ) := (diameterWindow (Real.log (2^v / d)) (Real.log M)).indicator
    (fun _ ↦ C^2 * (1 + U) * (k v)⁻¹) s
  have hai (v : ℕ) (hv : v ∈ inside s) :
      a v = C^2 * (1 + U) * (k v)⁻¹ := by
    have hw := mem_diameterWindow_of_band hd (D := (2 : ℝ)^v) (by positivity)
      hMp hg (hband v hv).1 (hband v hv).2
    exact indicator_of_mem hw _
  have hpart (v : ℕ) (hv : v ∈ inside s) :
      C * (W s v / F s) ≤ a v := by
    have hkv := hk v (hsub hv)
    have hkerr : (M^2)⁻¹ ≤ U * (k v)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div]
      exact (div_le_div_iff₀ hM2 hkv.1).2 (by simpa only [one_mul] using hkv.2)
    have hpre : W s v / F s ≤ C * ((k v)⁻¹ + (M^3)⁻¹) := (div_le_iff₀ hFs).2 (hWi v hv)
    rw [hai v hv]
    calc
      _ ≤ C * (C * ((k v)⁻¹ + (M^3)⁻¹)) := mul_le_mul_of_nonneg_left hpre hC
      _ ≤ C * (C * ((k v)⁻¹ + U * (k v)⁻¹)) := by gcongr; exact herr.trans hkerr
      _ = _ := by ring
  have haout : outside s / F s ≤ C * (M^2)⁻¹ :=
    ((div_le_iff₀ hFs).2 hout).trans (mul_le_mul_of_nonneg_left herr hC)
  have hasum : (∑ v ∈ inside s, C * (W s v / F s)) ≤ ∑ v ∈ V, a v :=
    (Finset.sum_le_sum hpart).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun v hv _ ↦ indicator_nonneg (fun _ _ ↦ hweight v hv) s))
  refine hder.trans ?_
  change _ ≤ C * (1 + C) * (M^2)⁻¹ + ∑ v ∈ V, a v
  rw [add_div, Finset.sum_div, mul_add, mul_add, Finset.mul_sum]
  have hout' := mul_le_mul_of_nonneg_left haout hC
  linarith only [hout', hasum]

/-- Insert the canonical backward-moment reciprocal budget into the
integrated drift on the actual moderate-scale band. The uniform packing
cap on this band follows from the maximal final index and the proved
forward comparison for the two indices above it. -/
theorem transportLogEnergy_le_of_moderate_budget
    (q : ℝ) (hq : 0 < q ∧ q < 1) {i n : ℕ} (hin : i < n)
    (inside : ℝ → Finset ℕ) (F : ℝ → ℝ) (W : ℝ → ℕ → ℝ) (outside g : ℝ → ℝ)
    {S T d M A D C : ℝ} (hST : S ≤ T) (hd : 0 < d) (hM : 1 ≤ M)
    (hA : 0 < A) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hback : ArmCollisionSums.BackwardPackingBound q hq D)
    (hfirst : M / A ≤ κ q hq i) (hafter : ∀ j, i < j → j ≤ n → M ≤ κ q hq j)
    (hmax : ∀ j ≤ n, κ q hq j ≤ κ q hq n) (hfinal : κ q hq n ≤ M ^ 2)
    (hF : AbsolutelyContinuousOnInterval (fun s ↦ Real.log (F s)) S T)
    (ht :
      let b := i - ⌊(3/4 : ℝ) * (Real.log M / Real.log 2)⌋₊
      ∀ᵐ s ∂volume, s ∈ Ioc S T →
        0 < F s ∧ inside s ⊆ Finset.Icc b (n + 2) ∧ d * Real.exp (s / 2) / M ≤ g s ∧
        (∀ v ∈ inside s, g s * M ^ (-(1 / 10) : ℝ) ≤ 2^v ∧
          (2 : ℝ)^v ≤ M ^ (6 : ℝ) * (d * Real.exp (s / 2))) ∧
        outside s ≤ C * (M^3)⁻¹ * F s ∧
        (∀ v ∈ inside s, W s v ≤ C * ((κ q hq v)⁻¹ + (M^3)⁻¹) * F s) ∧
        deriv (fun t ↦ Real.log (F t)) s ≤ C * ((M^2)⁻¹ +
          (outside s + ∑ v ∈ inside s, W s v) / F s)) :
    Real.log (F T) - Real.log (F S) ≤
      (T - S) * (C * (1 + C) * (M^2)⁻¹) +
        (((71 / 5) * Real.log M) * (C^2 * (1 + 2892))) *
          (1446 * A * M ^ (-(1/4 : ℝ)) + ((n - i : ℕ) : ℝ) / M + (10240 * D) / M) := by
  let b := i - ⌊(3/4 : ℝ) * (Real.log M / Real.log 2)⌋₊
  let V := Finset.Icc b (n + 2)
  have hU (j : ℕ) (hj : j ∈ V) : 0 < κ q hq j ∧ κ q hq j ≤ 2892 * M ^ 2 := by
    refine ⟨zero_lt_one.trans_le (one_le_κ q hq _), ?_⟩
    by_cases hjn : j ≤ n
    · exact ((hmax j hjn).trans hfinal).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    · have hjtop := (Finset.mem_Icc.mp hj).2
      have hpow : (2 : ℝ) ^ (j - n) ≤ 4 := by
        exact (pow_le_pow_right₀ (by norm_num) (show j - n ≤ 2 by omega)).trans_eq (by norm_num)
      calc
        _ ≤ 723 * (2 : ℝ) ^ (j - n) * κ q hq n :=
          ForwardPacking.kappa_le_forward q hq (by omega)
        _ ≤ 723 * 4 * M ^ 2 := by
          have hk := zero_lt_one.trans_le (one_le_κ q hq n)
          gcongr
        _ = _ := by ring
  have hbudget := BackwardMoments.reciprocal_budget_at_moderate_offset q hq hin
    hM hA hD hback hfirst hafter
  have hsum : (∑ j ∈ V, (κ q hq j)⁻¹) ≤ _ :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (show V ⊆ Finset.Icc b (n + 10) from fun v hv ↦
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hv).1, by
          have := (Finset.mem_Icc.mp hv).2
          omega⟩)
      (fun v _ _ ↦ inv_nonneg.mpr ((zero_lt_one.trans_le (one_le_κ q hq v)).le))).trans hbudget
  have henergy := logEnergy_sub_le_of_circuitCost V inside (κ q hq) F W outside g
    hST hd hM (U := 2892) (by norm_num) hC hU hF ht
  rw [← Finset.mul_sum] at henergy
  let coeff := ((71 / 5 : ℝ) * Real.log M) * (C^2 * (1 + 2892))
  have hcoeff : 0 ≤ coeff :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hM)) (by positivity)
  calc
    _ ≤ _ := henergy
    _ = (T - S) * (C * (1 + C) * (M^2)⁻¹) + coeff * (∑ v ∈ V, (κ q hq v)⁻¹) := by
      dsimp only [coeff]
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hcoeff)

/-- Choose the last scale before the final index with packing at most
`M`. The one-step growth estimate also bounds its packing from below. -/
theorem exists_last_moderateScale (k : ℕ → ℝ) {n : ℕ} {M A : ℝ}
    (h0 : k 0 ≤ M) (hn : M < k n) (hA : 0 < A)
    (hgrowth : ∀ i < n, k (i + 1) ≤ A * k i) :
    ∃ i < n, M / A < k i ∧ k i ≤ M ∧ ∀ j, i < j → j ≤ n → M < k j := by
  classical
  let S := (Finset.range (n + 1)).filter fun i ↦ k i ≤ M
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩⟩
  let i := S.max' hS
  have hi : i ∈ S := Finset.max'_mem S hS
  obtain ⟨hir, hki⟩ := Finset.mem_filter.mp hi
  have hin : i < n := by
    have hir' := Finset.mem_range.mp hir
    by_contra! hh
    have heq : i = n := by omega
    exact (not_lt_of_ge (heq ▸ hki)) hn
  have hlast (j : ℕ) (hij : i < j) (hjn : j ≤ n) : M < k j := by
    by_contra! hj
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩
    exact (not_lt_of_ge (Finset.le_max' S j hjS)) hij
  refine ⟨i, hin, (div_lt_iff₀ hA).2 ?_, hki, hlast⟩
  exact (hlast (i + 1) (by omega) (by omega)).trans_le
    (by simpa only [mul_comm] using hgrowth i hin)

/-- The forward packing comparison forces a small ratio of spatial scales
when the final packing is much larger than the intermediate packing. -/
theorem radiusRatio_le_of_packingComparison {i n : ℕ} {K M A k : ℝ}
    (hin : i ≤ n) (hK : 0 < K) (hA : 0 ≤ A)
    (hk : k ≤ M) (hforward : K ≤ A * 2^(n - i) * k) :
    (2 : ℝ)^i / 2^n ≤ A * M / K := by
  have h := hforward.trans (mul_le_mul_of_nonneg_left hk (by positivity))
  have htwo : (0 : ℝ) < 2^n := by positivity
  apply (div_le_div_iff₀ htwo hK).2
  have hs : (2 : ℝ)^n = 2^i * 2^(n - i) := by
    rw [← pow_add, Nat.add_sub_of_le hin]
  rw [hs]
  calc
    _ ≤ 2^i * (A * 2^(n - i) * M) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The actual packing at the last moderate scale and its radius give
the spatial separation of the two transport windows. -/
theorem exists_last_moderatePackingScale (q : ℝ) (hq : 0 < q ∧ q < 1)
    {n : ℕ} {M : ℝ} (h0 : κ q hq 0 ≤ M) (hn : M < κ q hq n) :
    ∃ i < n, M / 1446 < κ q hq i ∧ κ q hq i ≤ M ∧
      (∀ j, i < j → j ≤ n → M < κ q hq j) ∧
      (2 : ℝ) ^ i / 2 ^ n ≤ 723 * M / κ q hq n := by
  have hgrowth (i : ℕ) : κ q hq (i + 1) ≤ 1446 * κ q hq i := by
    have h := ForwardPacking.kappa_le_forward q hq (show i ≤ i + 1 by omega)
    norm_num [Nat.add_sub_cancel_left] at h ⊢
    exact h
  obtain ⟨i, hi, hlo, hmid, hlast⟩ :=
    exists_last_moderateScale (κ q hq) h0 hn (A := 1446) (by norm_num) (fun i _ ↦ hgrowth i)
  exact ⟨i, hi, hlo, hmid, hlast, radiusRatio_le_of_packingComparison hi.le
    (zero_lt_one.trans_le (one_le_κ q hq n)) (by norm_num) hmid
    (ForwardPacking.kappa_le_forward q hq hi.le)⟩

/-- An isolated terminal pair retains at least half the squared gap
of its prescribed endpoints with ordinary conductance one and penalties
two. For opposite sides take the coordinate normal to those sides. -/
theorem isolatedTerminalPair_energy_ge (u v g h : ℝ) :
    (g - h)^2 / 2 ≤ (u - v)^2 + 2 * (u - g)^2 + 2 * (v - h)^2 := by
  nlinarith [sq_nonneg ((u - g) + (v - h)),
    sq_nonneg ((u - g) - (v - h) + (g - h) / 2)]

/-- A surviving opposite crossing contributes at least one half.
Summation requires distinct isolated pairs. -/
theorem oppositeCrossings_energy_ge {I : Type*} (S : Finset I) (u v g h : I → ℝ)
    (hgap : ∀ j ∈ S, 1 ≤ (g j - h j)^2) :
    (S.card : ℝ) / 2 ≤
      ∑ j ∈ S, ((u j - v j)^2 + 2 * (u j - g j)^2 + 2 * (v j - h j)^2) := by
  rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j hj
  linarith [hgap j hj, isolatedTerminalPair_energy_ge (u j) (v j) (g j) (h j)]

/-- The dyadic long-wire cost at the initial time is summable for any
fixed polynomial prefactor. -/
theorem summable_dyadicWireCost (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ ↦ ((2 : ℝ)^n)^a * Real.exp (-c * Real.sqrt ((2 : ℝ)^n)) := by
  let x (n : ℕ) := (Real.sqrt 2)^n
  have hx (n : ℕ) : 0 < x n := by unfold x; positivity
  have hx2 (n : ℕ) : (x n)^2 = 2^n := by
    unfold x
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have hsqrt (n : ℕ) : Real.sqrt ((2 : ℝ)^n) = x n := by
    rw [← hx2, Real.sqrt_sq (hx n).le]
  have ht : Tendsto x atTop atTop := tendsto_pow_atTop_atTop_of_one_lt
    ((Real.lt_sqrt (by norm_num)).2 (by norm_num))
  have hsmall := (isLittleO_exp_neg_mul_rpow_atTop hc (-2 * (a + 1))).bound
    (show 0 < (1 : ℝ) by norm_num)
  have hgeometric : Summable (fun n : ℕ ↦ ((2 : ℝ)^n)⁻¹) := by
    simp only [← inv_pow]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply hgeometric.of_norm_bounded_eventually_nat
  filter_upwards [ht.eventually hsmall] with n hn
  have h_exp : Real.exp (-c * x n) ≤ (x n) ^ (-2 * (a + 1)) := by
    simpa only [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (hx n).le _)] using hn
  rw [hsqrt, ← hx2, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (hx n).le]
  calc
    _ ≤ x n ^ ((2 : ℝ) * a) * x n ^ (-2 * (a + 1)) :=
      mul_le_mul_of_nonneg_left h_exp (Real.rpow_nonneg (hx n).le _)
    _ = _ := by
      rw [← Real.rpow_add (hx n), ← Real.rpow_neg (hx n).le]
      congr 1
      ring

/-- A reconstruction from fixed output, fixed mark, and finite auxiliary
choices bounds the total input weight at that mark. The recovery is
allowed to use the entire completed output. -/
theorem markedWeight_le_of_inverse {R O J B : Type*} [DecidableEq O] [DecidableEq J]
    (records : Finset R) (out : R → O) (mark : R → J)
    (choices : O → J → Finset B) (code : R → B) (recover : O → J → B → R)
    (inputWeight : R → ℝ) (outputWeight : O → ℝ) (bound : ℕ) {ratio : ℝ}
    (hratio : 0 ≤ ratio) (hout : ∀ o, 0 ≤ outputWeight o)
    (hcodes : ∀ r ∈ records, code r ∈ choices (out r) (mark r))
    (hdecode : ∀ r ∈ records, recover (out r) (mark r) (code r) = r)
    (hcard : ∀ o j, (choices o j).card ≤ bound)
    (hweight : ∀ r ∈ records, inputWeight r ≤ ratio * outputWeight (out r))
    (o : O) (j : J) :
    (∑ r ∈ records with out r = o ∧ mark r = j, inputWeight r) ≤
      ((bound : ℝ) * ratio) * outputWeight o := by
  let fiber := records.filter (fun r ↦ out r = o ∧ mark r = j)
  have hc : fiber.card ≤ (choices o j).card := by
    apply Finset.card_le_card_of_injOn code
    · intro r hr
      obtain ⟨hm, ho, hj⟩ := Finset.mem_filter.mp hr
      simpa only [ho, hj, Finset.mem_coe] using hcodes r hm
    · intro r hr t ht he
      obtain ⟨hmr, hor, hjr⟩ := Finset.mem_filter.mp hr
      obtain ⟨hmt, hot, hjt⟩ := Finset.mem_filter.mp ht
      have h₁ := hdecode r hmr
      have h₂ := hdecode t hmt
      rw [hor, hjr, he] at h₁
      rw [hot, hjt] at h₂
      exact h₁.symm.trans h₂
  change ∑ r ∈ fiber, inputWeight r ≤ _
  calc
    _ ≤ ∑ _ ∈ fiber, ratio * outputWeight o := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hm, ho, _⟩ := Finset.mem_filter.mp hr
      simpa only [ho] using hweight r hm
    _ = (fiber.card : ℝ) * (ratio * outputWeight o) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc.trans (hcard o j)))
        (mul_nonneg hratio (hout o))

/-- The three pairing choices select exactly the three outgoing ports
different from the incoming port. -/
def pairingToForwardPort (incoming : Direction) :
    Pairing ≃ {d : Direction // d ≠ incoming} where
  toFun p := ⟨p.mate incoming, p.mate_ne incoming⟩
  invFun d := Surgery.pairingFor incoming d
  left_inv p := Surgery.pairing_eq_of_mate_eq (Surgery.pairingFor_mate (p.mate_ne incoming).symm)
  right_inv d := Subtype.ext (Surgery.pairingFor_mate d.property.symm)

/-- Order the three forward incidences by the corresponding pairing.
This preserves their names even if some wires have the same endpoints. -/
noncomputable def forwardLabels (incoming : Direction) (label : Direction → ℝ) : Fin 3 → ℝ :=
  fun i ↦ label (((Fintype.equivFinOfCardEq (by decide : Fintype.card Pairing = 3)).symm i).mate incoming)

noncomputable def incomingIncrement (incoming : Direction) (label : Direction → ℝ)
    (head : ℝ) (p : Pairing) : ℝ :=
  Network.incomingLabel head (label (p.mate incoming)) -
    Network.incomingLabel (label incoming) head

theorem pairingIncrement_mean (incoming : Direction) (label : Direction → ℝ) (head : ℝ) :
    (∑ p : Pairing, incomingIncrement incoming label head p) / 3 =
      Network.forwardDrift (label incoming) head (forwardLabels incoming label) := by
  let e := (Fintype.equivFinOfCardEq (by decide : Fintype.card Pairing = 3)).symm
  rw [← e.sum_comp (incomingIncrement incoming label head)]
  simpa only [e, incomingIncrement, forwardLabels] using
    Network.forwardIncrement_mean (label incoming) head (forwardLabels incoming label)

theorem pairingIncrement_secondMoment (incoming : Direction) (label : Direction → ℝ) (head : ℝ) :
    (∑ p : Pairing, (incomingIncrement incoming label head p)^2) / 3 ≤
      (3 / 2) * Network.forwardStar (label incoming) head (forwardLabels incoming label) := by
  let e := (Fintype.equivFinOfCardEq (by decide : Fintype.card Pairing = 3)).symm
  rw [← e.sum_comp (fun p ↦ (incomingIncrement incoming label head p)^2)]
  simpa only [e, incomingIncrement, forwardLabels] using
    Network.forwardIncrement_second_moment (label incoming) head (forwardLabels incoming label)

/-- Averaging the centered increment against any fixed history weight gives
zero across the three completions of a fresh pairing. -/
theorem sum_centered_pairingIncrement (incoming : Direction) (label : Direction → ℝ)
    (head weight : ℝ) :
    (∑ p : Pairing, weight * (incomingIncrement incoming label head p -
      Network.forwardDrift (label incoming) head (forwardLabels incoming label))) = 0 := by
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  have hc : Fintype.card Pairing = 3 := by decide
  rw [hc, nsmul_eq_mul]
  have h := pairingIncrement_mean incoming label head
  obtain heq := (div_eq_iff (by norm_num : (3 : ℝ) ≠ 0)).mp h
  rw [heq]
  ring

/-- Split the finite completion law at the chosen fresh coordinate. The
choice, including the decision to stop, is made before that coordinate
is inspected. The summed quantity may include a history-measurable test. -/
theorem sum_eq_zero_of_fresh_choice {I : Type*} [Fintype I] [DecidableEq I]
    (chosen : (I → Pairing) → Option I) (term : (I → Pairing) → ℝ)
    (hstop : ∀ ω, chosen ω = none → term ω = 0)
    (hchosen : ∀ ω i, chosen ω = some i → ∀ p, chosen (Function.update ω i p) = some i)
    (hzero : ∀ ω i, chosen ω = some i → ∑ p, term (Function.update ω i p) = 0) :
    ∑ ω, term ω = 0 := by
  classical
  have hs : ∀ ω ∈ (Finset.univ : Finset (I → Pairing)),
      chosen ω ∈ (Finset.univ : Finset (Option I)) := fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hs]
  apply Finset.sum_eq_zero
  intro mark _
  cases mark with
  | none =>
    exact Finset.sum_eq_zero fun ω hω ↦ hstop ω (Finset.mem_filter.mp hω).2
  | some i =>
    rw [Finset.sum_filter]
    let e := Equiv.funSplitAt i Pairing
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    apply Finset.sum_eq_zero
    intro pRest _
    let base := e.symm (Pairing.straight, pRest)
    have he (p : Pairing) : e.symm (p, pRest) = Function.update base i p := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
      · simp [e, base, Equiv.funSplitAt, Equiv.piSplitAt, hj]
    by_cases hb : chosen base = some i
    · simpa only [he, hchosen base i hb, ite_true] using hzero base i hb
    · apply Finset.sum_eq_zero
      intro p _
      have hn : chosen (e.symm (p, pRest)) ≠ some i := by
        intro h
        have hr := hchosen (e.symm (p, pRest)) i h Pairing.straight
        have hback : Function.update (e.symm (p, pRest)) i Pairing.straight = base := by
          rw [he, Function.update_idem, ← he Pairing.straight]
        exact hb (hback ▸ hr)
      rw [ite_eq_right hn]

/-- One fresh excursion step, centered by its local drift. A stopped or
failed test has zero increment. -/
noncomputable def freshCenteredStep {I H : Type*}
    (history : (I → Pairing) → H) (next : H → Option I)
    (incoming : H → Direction) (labels : H → Direction → ℝ) (head : H → ℝ)
    (ω : I → Pairing) : ℝ :=
  let h := history ω
  match next h with
  | none => 0
  | some i => incomingIncrement (incoming h) (labels h) (head h) (ω i) -
      Network.forwardDrift (labels h (incoming h)) (head h) (forwardLabels (incoming h) (labels h))

/-- The history-fiber test for the stopped endpoint score theorem. It
applies under a constant finite-completion weight, including the
conditional probability of each hidden filling in the exposure law. -/
theorem weighted_fresh_pairing_test {I H : Type*} [Fintype I] [DecidableEq I]
    (weight : ℝ) (history : (I → Pairing) → H) (next : H → Option I)
    (incoming : H → Direction) (labels : H → Direction → ℝ) (head : H → ℝ)
    (test : (I → Pairing) → ℝ)
    (htest : Network.HistoryMeasurable history test)
    (hfresh : ∀ ω i, next (history ω) = some i →
      ∀ p, history (Function.update ω i p) = history ω) :
    Network.weightedMean (fun _ ↦ weight)
      (fun ω ↦ freshCenteredStep history next incoming labels head ω * test ω) = 0 := by
  unfold Network.weightedMean
  apply sum_eq_zero_of_fresh_choice (fun ω ↦ next (history ω))
  · intro ω hω
    simp [freshCenteredStep, hω]
  · intro ω i hω p
    rw [hfresh ω i hω p, hω]
  · intro ω i hω
    have hterm (p : Pairing) :
        weight * (freshCenteredStep history next incoming labels head (Function.update ω i p) *
          test (Function.update ω i p)) =
        (weight * test ω) * (incomingIncrement (incoming (history ω)) (labels (history ω))
          (head (history ω)) p - Network.forwardDrift (labels (history ω) (incoming (history ω)))
            (head (history ω)) (forwardLabels (incoming (history ω)) (labels (history ω)))) := by
      rw [htest (hfresh ω i hω p)]
      simp only [freshCenteredStep, hfresh ω i hω p, hω, Function.update_self]
      ring
    simp_rw [hterm]
    exact sum_centered_pairingIncrement _ _ _ _

/-- The unnormalized exposure density on a fixed hidden filling fiber is
constant in real coordinates. The normalized conditional mass at clocks
is also a constant and can be used in the fresh pairing test. -/
theorem exposure_filling_weight_const {ι : Type*} [Fintype ι]
    (D : Exposure.NominationRecord ι) (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (ω : Config) (hext : Disjoint D.hidden D.exterior)
    (hhid : ∀ i x, x ∈ D.hidden → x ∈ (D.tile i).sites → D.nominated i = some x)
    (hchoice : ∀ i x, D.nominated i = some x → x ∈ (D.tile i).choices ω) :
    (fun p : (x : D.hidden) → Pairing ↦ (D.mass q c (Exposure.fill D.hidden ω p)).toReal) =
      fun _ ↦ (D.mass q c ω).toReal := by
  funext p
  exact congrArg ENNReal.toReal (D.mass_congr_of_agree_visible q hq c hext hhid hchoice
    (fun x hx ↦ (Exposure.fill_visible _ _ p hx).symm)).symm

/-- A stopped read set whose next head is outside the read set supplies
the history stability required by the one-step endpoint score test. -/
theorem weighted_fresh_pairing_test_of_stopped {I H : Type*} [Fintype I] [DecidableEq I]
    (weight : ℝ) (S : Adaptive.StoppedSet (fun _ : I ↦ Pairing))
    (history : (I → Pairing) → H) (next : H → Option I)
    (incoming : H → Direction) (labels : H → Direction → ℝ) (head : H → ℝ)
    (test : (I → Pairing) → ℝ)
    (hdet : S.Determines history) (htest : Network.HistoryMeasurable history test)
    (hfresh : ∀ ω i, next (history ω) = some i → i ∉ S.sites ω) :
    Network.weightedMean (fun _ ↦ weight)
      (fun ω ↦ freshCenteredStep history next incoming labels head ω * test ω) = 0 := by
  apply weighted_fresh_pairing_test weight history next incoming labels head test htest
  intro ω i hi p
  symm
  apply hdet
  intro j hj
  have hjne : j ≠ i := fun h ↦ hfresh ω i hi (h ▸ hj)
  rw [Function.update_of_ne hjne]

/-- The end of an ordinary wire depends only on visible pairings. -/
theorem otherWireEnd_eq_of_agree_visible {inside active : Finset Vertex}
    (e : Exposure.WireEnd inside active) {ω ω' : Config}
    (h : ∀ x ∈ Exposure.spliceInterior inside active, ω x = ω' x) :
    e.other ω = e.other ω' := by
  apply Exposure.WireEnd.dart_injective
  change (e.lastDart ω).reverse = (e.lastDart ω').reverse
  congr 1
  unfold Exposure.WireEnd.lastDart
  split
  · rename_i hhead
    let a := CutStub.mk e.dart hhead e.atStop
    have hidx := a.exitIndex_eq_of_agree_on_reads (fun x hx ↦ h x (a.readSites_subset ω hx))
    change (successor ω)^[a.exitIndex ω] e.dart = (successor ω')^[a.exitIndex ω'] e.dart
    rw [← hidx]
    exact a.iterate_eq_of_agree_along (fun n hn ↦ h _ (a.head_before_exitIndex ω hn)) _ le_rfl
  · rfl

/-- The named ordinary incidence at an active site in a specified direction. -/
def activePort {inside active : Finset Vertex} (y : Vertex) (hy : y ∈ inside)
    (ha : y ∈ active) (d : Direction) : Exposure.WireEnd inside active where
  dart := ⟨y, d⟩
  atStop := fun h ↦ (Finset.mem_sdiff.mp h).2 ha
  crossesOrInside := Or.inl hy

theorem activePort_injective {inside active : Finset Vertex} (y : Vertex) (hy : y ∈ inside)
    (ha : y ∈ active) : Function.Injective (activePort y hy ha) :=
  fun _ _ h ↦ congrArg (fun e ↦ e.dart.direction) h

/-- At the fresh active head, look backwards along the incoming wire and
forwards along each of the other named wires to get the neighbor labels. -/
noncomputable def exposedNeighborLabels {inside active : Finset Vertex}
    (ω : Config) (y : Vertex) (hy : y ∈ inside) (ha : y ∈ active)
    (label : Exposure.WireEnd inside active → ℝ) : Direction → ℝ :=
  fun d ↦ label ((activePort y hy ha d).other ω)

theorem exposedNeighborLabels_congr {inside active : Finset Vertex} {ω ω' : Config}
    (y : Vertex) (hy : y ∈ inside) (ha : y ∈ active) (label : Exposure.WireEnd inside active → ℝ)
    (h : ∀ x ∈ Exposure.spliceInterior inside active, ω x = ω' x) :
    exposedNeighborLabels ω y hy ha label = exposedNeighborLabels ω' y hy ha label := by
  funext d
  exact congrArg label (otherWireEnd_eq_of_agree_visible (activePort y hy ha d) h)

/-- Endpoint score bound on a fixed exposure fiber using its actual mass.
The stopped read sets certify the one-step conditional identities. The
label decomposition and the endpoint selection come from the concrete
cut-prefix exploration. -/
theorem weighted_endpointScore_of_exposure {ι H : Type*} [Fintype ι]
    (D : Exposure.NominationRecord ι) (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (ω : Config) (hext : Disjoint D.hidden D.exterior)
    (hhid : ∀ i x, x ∈ D.hidden → x ∈ (D.tile i).sites → D.nominated i = some x)
    (hchoice : ∀ i x, D.nominated i = some x → x ∈ (D.tile i).choices ω)
    (S : ℕ → Adaptive.StoppedSet (fun _ : ↥D.hidden ↦ Pairing))
    (history : ℕ → (↥D.hidden → Pairing) → H) (next : H → Option ↥D.hidden)
    (incoming : H → Direction) (labels : H → Direction → ℝ) (head : H → ℝ)
    (X drift correction label : ℕ → (↥D.hidden → Pairing) → ℝ)
    (base score : (↥D.hidden → Pairing) → ℝ) (n : ℕ)
    (href : ∀ i j, i ≤ j → ∀ ⦃p p'⦄, history j p = history j p' → history i p = history i p')
    (hdet : ∀ j < n, (S j).Determines (history j))
    (hfresh : ∀ j < n, ∀ p i, next (history j p) = some i → i ∉ (S j).sites p)
    (hstep : ∀ j < n, ∀ p, X (j+1) p - X j p =
      freshCenteredStep (history j) next incoming labels head p)
    (hX : ∀ k, Network.HistoryMeasurable (history k) (X k))
    (hinit : ∀ p, X 0 p = 0)
    (hlabel : ∀ p k, k < n → label k p = base p + X k p +
      (∑ l ∈ Finset.range k, drift l p) + correction k p)
    (hscore : ∀ p, score p = 0 ∨
      ∃ i < n, ∃ j < n, score p = (label i p - label j p)^2) :
    let mass (p : ↥D.hidden → Pairing) := (D.mass q c (Exposure.fill D.hidden ω p)).toReal
    Network.weightedMean mass score ≤
      48 * (∑ k ∈ Finset.range n, Network.weightedMean mass (fun p ↦ (X (k + 1) p - X k p)^2)) +
      12 * n * Network.weightedMean mass (fun p ↦ ∑ k ∈ Finset.range n, drift k p ^ 2) +
      12 * Network.weightedMean mass (fun p ↦ ∑ k ∈ Finset.range n, correction k p ^ 2) := by
  dsimp only
  rw [exposure_filling_weight_const D q hq c ω hext hhid hchoice]
  apply Network.weighted_endpoint_score_of_history _ (fun _ ↦ ENNReal.toReal_nonneg)
    history href X drift correction label base score n hX hinit _ hlabel hscore
  intro j hj test ht
  simp only [hstep j hj]
  exact weighted_fresh_pairing_test_of_stopped _ (S j) (history j) next incoming labels head
    test (hdet j hj) ht (hfresh j hj)

/-- The local energy of the resampled network after harmonic minimization.
The localized flow and changed-wire count supply the three energy inputs
and the local old-label bound. -/
theorem localEnergy_le_of_harmonic_resampling {V Ec E₀ E₁ El : Type*}
    [Fintype Ec] [Fintype E₀] [Fintype E₁] [Fintype El]
    (C : Network.Graph V Ec) (D₀ : Network.Graph V E₀) (D₁ : Network.Graph V E₁)
    (L : Network.Graph V El) {u₀ u₁ : V → ℝ} {A K B : ℝ}
    (h₀ : Network.IsHarmonic (C.join D₀) u₀) (h₁ : Network.IsHarmonic (C.join D₁) u₁)
    (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hE₀ : Network.energy D₀ u₀ ≤ A) (hE₁ : Network.energy D₁ u₀ ≤ K * A)
    (hD₀ : Network.variationEnergy D₀ (fun v ↦ u₁ v - u₀ v) ≤
      K * Network.variationEnergy (C.join D₁) (fun v ↦ u₁ v - u₀ v))
    (hL₀ : Network.energy L u₀ ≤ B * A)
    (hLΔ : Network.variationEnergy L (fun v ↦ u₁ v - u₀ v) ≤
      Network.variationEnergy (C.join D₁) (fun v ↦ u₁ v - u₀ v)) :
    Network.energy L u₁ ≤ (2 * B + 8 * K) * A := by
  have hc := Network.comparison_energy_le C D₀ D₁ h₀ h₁ hA hK hE₀ hE₁ hD₀
  have hstep : Network.energy L u₁ ≤
      2 * Network.energy L u₀ + 2 * Network.variationEnergy L (fun v ↦ u₁ v - u₀ v) := by
    unfold Network.energy Network.variationEnergy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [← Network.Wire.step_sub]
    calc
      _ ≤ (L j).weight * (2 * (L j).step u₀ ^ 2 +
          2 * ((L j).step u₁ - (L j).step u₀)^2) := by
        apply mul_le_mul_of_nonneg_left _ (L j).weight_nonneg
        nlinarith [sq_nonneg ((L j).step u₁ - 2 * (L j).step u₀)]
      _ = _ := by ring
  linarith only [hstep, hc, hLΔ, hL₀]

/-- Sum the circuit charge before averaging either output law. Each
insertion has its own marked fibers and completed-output weights. -/
theorem sum_two_output_laws {R O₁ O₂ J₁ J₂ : Type*}
    [DecidableEq O₁] [DecidableEq O₂] [DecidableEq J₁] [DecidableEq J₂]
    (records : Finset R) (inputWeight oldCost : R → ℝ)
    (outputs₁ : Finset O₁) (outputs₂ : Finset O₂)
    (out₁ : R → O₁) (out₂ : R → O₂) (mark₁ : R → J₁) (mark₂ : R → J₂)
    (marks₁ : O₁ → Finset J₁) (marks₂ : O₂ → Finset J₂)
    (weight₁ : O₁ → ℝ) (weight₂ : O₂ → ℝ)
    (score₁ : O₁ → J₁ → ℝ) (score₂ : O₂ → J₂ → ℝ)
    {C cap₁ cap₂ : ℝ} (hC : 0 ≤ C)
    (hin : ∀ r ∈ records, 0 ≤ inputWeight r)
    (hlocal : ∀ r ∈ records, oldCost r ≤ C *
      (score₁ (out₁ r) (mark₁ r) + score₂ (out₂ r) (mark₂ r)))
    (hout₁ : ∀ r ∈ records, out₁ r ∈ outputs₁) (hout₂ : ∀ r ∈ records, out₂ r ∈ outputs₂)
    (hm₁ : ∀ r ∈ records, mark₁ r ∈ marks₁ (out₁ r))
    (hm₂ : ∀ r ∈ records, mark₂ r ∈ marks₂ (out₂ r))
    (hn₁ : ∀ o ∈ outputs₁, ∀ j ∈ marks₁ o, 0 ≤ score₁ o j)
    (hn₂ : ∀ o ∈ outputs₂, ∀ j ∈ marks₂ o, 0 ≤ score₂ o j)
    (hf₁ : ∀ o ∈ outputs₁, ∀ j ∈ marks₁ o,
      (∑ r ∈ records with out₁ r = o ∧ mark₁ r = j, inputWeight r) ≤ cap₁ * weight₁ o)
    (hf₂ : ∀ o ∈ outputs₂, ∀ j ∈ marks₂ o,
      (∑ r ∈ records with out₂ r = o ∧ mark₂ r = j, inputWeight r) ≤ cap₂ * weight₂ o) :
    (∑ r ∈ records, inputWeight r * oldCost r) ≤
      C * (cap₁ * (∑ o ∈ outputs₁, weight₁ o * ∑ j ∈ marks₁ o, score₁ o j) +
           cap₂ * (∑ o ∈ outputs₂, weight₂ o * ∑ j ∈ marks₂ o, score₂ o j)) := by
  calc
    _ ≤ ∑ r ∈ records, inputWeight r * (C *
        (score₁ (out₁ r) (mark₁ r) + score₂ (out₂ r) (mark₂ r))) :=
      Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hlocal r hr) (hin r hr)
    _ = C * ((∑ r ∈ records, inputWeight r * score₁ (out₁ r) (mark₁ r)) +
        (∑ r ∈ records, inputWeight r * score₂ (out₂ r) (mark₂ r))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact add_le_add
        (sum_markedCharge_le_output records outputs₁ marks₁ out₁ mark₁ inputWeight
          weight₁ score₁ cap₁ hout₁ hm₁ hn₁ hf₁)
        (sum_markedCharge_le_output records outputs₂ marks₂ out₂ mark₂ inputWeight
          weight₂ score₂ cap₂ hout₂ hm₂ hn₂ hf₂)

/-- Split at the square root of the final packing to remove the mismatch
between the logarithms of the scale index and the packing. -/
theorem height_logPacking_div_le {K H : ℝ} (hK : 1 ≤ K) (hH : 0 ≤ H) :
    H * Real.log K / K ≤ Real.log K / Real.sqrt K +
      2 * (H * Real.log (2 + H) / K) := by
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hlog : 0 ≤ Real.log K := Real.log_nonneg hK
  have hrs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK'
  have hlogH : 0 ≤ Real.log (2 + H) := Real.log_nonneg (by linarith)
  by_cases h : H ≤ Real.sqrt K
  · calc
      _ ≤ Real.sqrt K * Real.log K / K :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hlog) hK'.le
      _ = Real.log K / Real.sqrt K := by
        field_simp
        nlinarith [Real.sq_sqrt hK'.le]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hlarge : Real.sqrt K ≤ H := (lt_of_not_ge h).le
    have hsq : K ≤ H^2 := by
      calc
        K = (Real.sqrt K)^2 := (Real.sq_sqrt hK'.le).symm
        _ ≤ H^2 := pow_le_pow_left₀ hrs.le hlarge 2
    have hl := Real.log_le_log hK' hsq
    rw [Real.log_pow, Nat.cast_ofNat] at hl
    have hlog₂ := Real.log_le_log (hrs.trans_le hlarge) (show H ≤ 2 + H by linarith)
    calc
      _ ≤ H * (2 * Real.log (2 + H)) / K :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hH) hK'.le
      _ = 2 * (H * Real.log (2 + H) / K) := by ring
      _ ≤ _ := le_add_of_nonneg_left (div_nonneg hlog hrs.le)

noncomputable def moderatePacking (K H : ℝ) : ℝ :=
  Real.sqrt (K * (H * Real.log K))

theorem moderatePacking_eq_sqrt (K H : ℝ) :
    moderatePacking K H = Real.sqrt (K * (H * Real.log K)) := by unfold moderatePacking; rfl

/-- The intermediate-level packing ratio is the square root of the
small quantity controlled by the previous scale estimate. -/
theorem moderatePacking_div (K H : ℝ) (hK : 0 < K) (hH : 0 ≤ H * Real.log K) :
    moderatePacking K H / K = Real.sqrt (H * Real.log K / K) := by
  unfold moderatePacking
  rw [Real.sqrt_mul hK.le, Real.sqrt_div hH]
  field_simp
  rw [Real.sq_sqrt hK.le, mul_comm K]

/-- Take the endpoint charge in both voltage coordinates using the forward
and backward depth-prefix scores. The extra term is one ordinary wire step,
even when both physical depth hits lie on that wire. -/
theorem endpoint_gap_coordinates_le_depth_scores {X D : Type*} [Fintype D]
    (u : D → X → ℝ) (walk : ℕ → X) {a b : X} {n i j : ℕ}
    (hstart : walk 0 = a) (hend : walk n = b) (hij : i ≤ j) (hj : j ≤ n + 1)
    (front back : D → ℝ) (hf : ∀ d, 0 ≤ front d) (hb : ∀ d, 0 ≤ back d)
    (hfront : ∀ d x y, i ≤ x → x ≤ n → i ≤ y → y ≤ n →
      (u d (walk x) - u d (walk y)) ^ 2 ≤ front d)
    (hback : ∀ d x y, x < j → y < j → (u d (walk x) - u d (walk y)) ^ 2 ≤ back d) :
    (∑ d, (u d a - u d b) ^ 2) ≤
      3 * ((∑ d, front d) + (∑ d, back d) +
        if i = j ∧ 0 < i ∧ i ≤ n then ∑ d, (u d (walk (i - 1)) - u d (walk i)) ^ 2 else 0) := by
  classical
  have hlocal (d : D) := endpoint_gap_sq_le_two_depth_scores (u d ∘ walk) hij hj
    (hf d) (hb d) (hfront d) (hback d)
  simp only [Function.comp_apply, hstart, hend] at hlocal
  by_cases hh : i = j ∧ 0 < i ∧ i ≤ n
  · simp only [ite_eq_left hh] at hlocal ⊢
    simpa only [← Finset.mul_sum, Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := Finset.univ) (fun d _ ↦ hlocal d)
  · simp only [ite_eq_right hh, add_zero] at hlocal ⊢
    simpa only [← Finset.mul_sum, Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := Finset.univ) (fun d _ ↦ hlocal d)

open Network in
/-- Apply the actual four-port comparison before summing over either output.
The endpoint scores may come from the two fixed-stub explorations while the
response terms can be charged in the active-passage inverse. -/
theorem insertion_arc_le_of_endpoint_scores {X E D : Type*} [Fintype E] [Fintype D]
    (p : FourPorts X) (C : Graph X E)
    {u₀ u₁ u₂ : D → X → ℝ} {v f₁ f₂ : X → ℝ}
    (h₀ : ∀ d, IsHarmonic (p.graph C 0) (u₀ d))
    (h₁ : ∀ d, IsHarmonic (p.graph C 1) (u₁ d))
    (h₂ : ∀ d, IsHarmonic (p.graph C 2) (u₂ d))
    (hv : IsResponse (p.graph C 0) p.centeredLoad v)
    (hf₁ : IsUnitCurrent (p.graph C 1) p.a p.b f₁)
    (hf₂ : IsUnitCurrent (p.graph C 2) p.a p.b f₂)
    (common : Finset (Incidence E)) (old new₁ new₂ : Finset (Incidence (Fin 2)))
    (hc : ∀ i ∈ common, (C i.1).weight = 1)
    (ha₁ : (0, false) ∈ new₁) (hb₁ : (1, false) ∈ new₁)
    (ha₂ : (0, false) ∈ new₂) (hb₂ : (1, false) ∈ new₂)
    {score₁ score₂ : ℝ}
    (hs₁ : (∑ d, p.gap (u₁ d) ^ 2) ≤ score₁)
    (hs₂ : (∑ d, p.gap (u₂ d) ^ 2) ≤ score₂) :
    let S := FourPorts.arcIncidences common old
    let Y := incidenceVariation (p.graph C 0) S v
    let charge₁ := (∑ d, incidenceEnergy (p.graph C 1)
      (FourPorts.arcIncidences common new₁) (u₁ d)) + score₁ +
      coordinateCharge Y (variationEnergy (p.graph C 1) f₁) (p.I 1 ∘ u₁) (p.J 1 ∘ u₁)
    let charge₂ := (∑ d, incidenceEnergy (p.graph C 2)
      (FourPorts.arcIncidences common new₂) (u₂ d)) + score₂ +
      coordinateCharge Y (variationEnergy (p.graph C 2) f₂) (p.I 2 ∘ u₂) (p.J 2 ∘ u₂)
    (∑ d, incidenceEnergy (p.graph C 0) S (u₀ d)) ≤ 2656152 * (charge₁ + charge₂) := by
  have h := p.two_output_arc_coordinates C h₀ h₁ h₂ hv hf₁ hf₂
    common old new₁ new₂ hc ha₁ hb₁ ha₂ hb₂
  dsimp only at h ⊢
  simp only [Finset.sum_add_distrib] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hs₁, hs₂]) (by norm_num))

/-- If a family of admissible transport windows has bounded total drift,
its energy endpoints preclude an unbounded final-to-moderate ratio. -/
theorem not_tendsto_packingRatio_atTop_of_bounded_logEnergy
    (K M Fstart Fend : ℕ → ℝ) {C c B : ℝ} (hc : 0 < c)
    (hendpoints : ∀ᶠ n in atTop, 0 < M n ∧ 0 < Fstart n ∧ 0 < Fend n ∧
      Fstart n ≤ C * M n ∧ c * K n ≤ Fend n)
    (hbudget : ∀ᶠ n in atTop, Real.log (Fend n) - Real.log (Fstart n) ≤ B) :
    ¬ Tendsto (fun n ↦ K n / M n) atTop atTop := by
  intro hdiv
  have hlarge : ∀ᶠ n in atTop, (C / c) * Real.exp B < K n / M n :=
    hdiv.eventually (eventually_gt_atTop _)
  have hcontra : ∀ᶠ _ : ℕ in atTop, False := by
    filter_upwards [hendpoints, hbudget, hlarge] with n hn h₁ h₂
    obtain ⟨hM, hFs, hFt, hs, ht⟩ := hn
    exact (not_lt_of_ge (packingRatio_le_of_logEnergy hM hFs hFt hc hs ht h₁)) h₂
  obtain ⟨n, hn⟩ := eventually_atTop.mp hcontra
  exact hn n le_rfl

section CommonResamplingNetwork

open Network

private def embedEndpoint {V W : Type*} (incl : V → W) : Endpoint V → Endpoint W
  | .free v => .free (incl v)
  | .fixed g => .fixed g

/-- Lift a wire to a common space of free vertices, retaining its physical
pin values and conductance. -/
def embedResamplingWire {V W : Type*} (incl : V → W) (e : Wire V) : Wire W :=
  ⟨embedEndpoint incl e.tail, embedEndpoint incl e.head, e.weight, e.weight_nonneg⟩

theorem embedResamplingWire_weight {V W : Type*} (incl : V → W) (e : Wire V) :
    (embedResamplingWire incl e).weight = e.weight := by
  simp [embedResamplingWire]

theorem embedResamplingWire_step {V W : Type*} (incl : V → W) (e : Wire V) (u : W → ℝ) :
    (embedResamplingWire incl e).step u = e.step (u ∘ incl) := by
  rcases e with ⟨a, b, w, hw⟩
  cases a <;> cases b <;> rfl

variable {G E I : Type*} [Fintype E] [Fintype I]

/-- The same coarse network and the same weak connection at every possible
active site are used in both resampled fields. At a site absent from one
field, the ordinary graph has no edge using its label. -/
@[expose] def fullResamplingBase {s : Finset Vertex} (coarse : Graph G E)
    (cell : s → G) (ε : ℝ) (hε : 0 ≤ ε) :
    Graph (G ⊕ s) (E ⊕ s)
  | .inl e => embedResamplingWire Sum.inl (coarse e)
  | .inr i => ⟨.free (.inr i), .free (.inl (cell i)), ε, hε⟩

/-- A field-specific active label is included in the common vertex set. -/
def activeResamplingInclusion {s : Finset Vertex} (active : Finset s) :
    (G ⊕ active) → (G ⊕ s)
  | .inl g => .inl g
  | .inr i => .inr i.val

/-- The reduced graph retains the weak connections of active sites only.
Ordinary wires already have any soft terminals eliminated. -/
def activeResamplingBase {s : Finset Vertex} (active : Finset s)
    (coarse : Graph G E) (cell : s → G) (ε : ℝ) (hε : 0 ≤ ε) :
    Graph (G ⊕ active) (E ⊕ active)
  | .inl e => embedResamplingWire Sum.inl (coarse e)
  | .inr i => ⟨.free (.inr i), .free (.inl (cell i.val)), ε, hε⟩

/-- Extend the reduced labels into the common space by assigning each dummy
site the value of its own coarse cell. -/
noncomputable def extendResamplingLabel {s : Finset Vertex} (active : Finset s)
    (cell : s → G) (u : G ⊕ active → ℝ) : G ⊕ s → ℝ
  | .inl g => u (.inl g)
  | .inr i => if h : i ∈ active then u (.inr ⟨i, h⟩) else u (.inl (cell i))

@[simp] theorem extendResamplingLabel_restrict {s : Finset Vertex} (active : Finset s)
    (cell : s → G) (u : G ⊕ active → ℝ) :
    extendResamplingLabel active cell u ∘ activeResamplingInclusion active = u := by
  funext v
  cases v with
  | inl g => rfl
  | inr i => simp [extendResamplingLabel, activeResamplingInclusion, i.property]

/-- The full energy is the reduced physical energy plus the nonnegative
energy of the dummy connections. Its ordinary wires depend on the field,
but the grid and connections are the same graph in each field. -/
theorem resamplingEnergy_eq_reduced_add_dummy {s : Finset Vertex} (active : Finset s)
    (coarse : Graph G E) (cell : s → G) (ε : ℝ) (hε : 0 ≤ ε)
    (D : Graph (G ⊕ active) I) (u : G ⊕ s → ℝ) :
    energy ((fullResamplingBase coarse cell ε hε).join
      (fun e ↦ embedResamplingWire (activeResamplingInclusion active) (D e))) u =
      energy ((activeResamplingBase active coarse cell ε hε).join D)
        (u ∘ activeResamplingInclusion active) +
      ∑ i ∈ Finset.univ.filter (fun i : s ↦ i ∉ active), ε * (u (.inr i) - u (.inl (cell i))) ^ 2 := by
  classical
  rw [energy_join, energy_join]
  have hord : energy (fun e ↦ embedResamplingWire (activeResamplingInclusion active) (D e)) u =
      energy D (u ∘ activeResamplingInclusion active) := by
    unfold energy
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change (D e).weight *
      (embedResamplingWire (activeResamplingInclusion active) (D e)).step u ^ 2 = _
    rw [embedResamplingWire_step]
  rw [hord]
  let f (i : s) := ε * (u (.inr i) - u (.inl (cell i))) ^ 2
  have hsum :
      (∑ i : active, f i.val) + (∑ i ∈ Finset.univ.filter (fun i : s ↦ i ∉ active), f i) =
        ∑ i : s, f i := by
    rw [← Finset.sum_subtype active (fun _ ↦ Iff.rfl) f,
      ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : s ↦ i ∈ active) f,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  unfold energy fullResamplingBase activeResamplingBase
  simp only [Fintype.sum_sum_type]
  change ((∑ e, (coarse e).weight * (embedResamplingWire Sum.inl (coarse e)).step u ^ 2) +
    (∑ i : s, f i)) + _ =
      ((∑ e, (coarse e).weight * (embedResamplingWire Sum.inl (coarse e)).step
        (u ∘ activeResamplingInclusion active) ^ 2) + (∑ i : active, f i.val)) + _ + _
  simp only [embedResamplingWire_step]
  rw [show ((u ∘ activeResamplingInclusion active) ∘ Sum.inl) = (u ∘ Sum.inl) from rfl]
  change _ = _ + (∑ i ∈ Finset.univ.filter (fun i : s ↦ i ∉ active), f i)
  linarith only [hsum]

/-- Extending by the coarse cell values preserves the minimum and hence the
Euler equations. This permits the deterministic resampling inequality on
one common space without changing either reduced minimizer. -/
theorem extendResamplingLabel_harmonic {s : Finset Vertex} (active : Finset s)
    (coarse : Graph G E) (cell : s → G) (ε : ℝ) (hε : 0 ≤ ε)
    (D : Graph (G ⊕ active) I) (u : G ⊕ active → ℝ)
    (hu : IsHarmonic ((activeResamplingBase active coarse cell ε hε).join D) u) :
    IsHarmonic ((fullResamplingBase coarse cell ε hε).join
      (fun e ↦ embedResamplingWire (activeResamplingInclusion active) (D e)))
      (extendResamplingLabel active cell u) := by
  classical
  apply (harmonic_iff_minimizes _ _).mpr
  intro w
  rw [resamplingEnergy_eq_reduced_add_dummy, resamplingEnergy_eq_reduced_add_dummy,
    extendResamplingLabel_restrict]
  have hzero :
      (∑ i ∈ Finset.univ.filter (fun i : s ↦ i ∉ active),
        ε * (extendResamplingLabel active cell u (.inr i) -
          extendResamplingLabel active cell u (.inl (cell i))) ^ 2) = 0 := by
    exact Finset.sum_eq_zero fun i hi ↦ by
      simp [extendResamplingLabel, (Finset.mem_filter.mp hi).2]
  rw [hzero, add_zero]
  exact ((harmonic_iff_minimizes _ _).mp hu _).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hε (sq_nonneg _)))

end CommonResamplingNetwork

section ResampledWire

open Exposure

/-- Resampling may change the active mask as well as the physical field.
An ordinary wire that avoids the modified sites, including both end
vertices, is the same directed wire in the other exposed graph. -/
theorem wireTrace_stable_of_avoids_changes {inside active₀ active₁ changed : Finset Vertex}
    {ω₀ ω₁ : Config} (a : WireEnd inside active₀)
    (hfield : ∀ x ∉ changed, ω₀ x = ω₁ x)
    (hactive : ∀ x ∉ changed, x ∈ active₀ ↔ x ∈ active₁)
    (htail : a.dart.tail ∉ changed)
    (havoid : ∀ d ∈ a.trace ω₀, d.head ∉ changed) :
    ∃ b : WireEnd inside active₁, b.dart = a.dart ∧ b.trace ω₁ = a.trace ω₀ := by
  classical
  have hmask (x : Vertex) (hx : x ∉ changed) :
      x ∈ spliceInterior inside active₀ ↔ x ∈ spliceInterior inside active₁ := by
    simp only [spliceInterior, Finset.mem_sdiff, hactive x hx]
  let b : WireEnd inside active₁ :=
    ⟨a.dart, fun h ↦ a.atStop ((hmask a.dart.tail htail).mpr h), a.crossesOrInside⟩
  refine ⟨b, rfl, ?_⟩
  by_cases hhead : a.dart.head ∈ spliceInterior inside active₀
  · let s : CutStub (spliceInterior inside active₀) := ⟨a.dart, hhead, a.atStop⟩
    have htrace : a.trace ω₀ = s.trace ω₀ := by simp [WireEnd.trace, hhead, s]
    have hread (j : ℕ) (hj : j ≤ s.exitIndex ω₀) :
        ((successor ω₀)^[j] s.dart).head ∉ changed := by
      have hj' : j < (s.trace ω₀).length := by simp; omega
      apply havoid ((successor ω₀)^[j] s.dart)
      rw [htrace]
      exact List.mem_iff_getElem.mpr ⟨j, hj', s.trace_getElem ω₀ j hj'⟩
    have hhead' : b.dart.head ∈ spliceInterior inside active₁ :=
      (hmask a.dart.head (by simpa [s] using hread 0 (Nat.zero_le _))).mp hhead
    let t : CutStub (spliceInterior inside active₁) := ⟨b.dart, hhead', b.atStop⟩
    have hiter (j : ℕ) (hj : j ≤ s.exitIndex ω₀) :
        ((successor ω₀)^[j] s.dart) = ((successor ω₁)^[j] t.dart) :=
      s.iterate_eq_of_agree_along (fun k hk ↦ hfield _ (hread k hk.le)) _ hj
    have hidx : t.exitIndex ω₁ = s.exitIndex ω₀ := by
      apply le_antisymm
      · by_contra! hn
        have hi := t.head_before_exitIndex ω₁ hn
        rw [← hiter _ le_rfl] at hi
        exact s.head_exitIndex ω₀ ((hmask _ (hread _ le_rfl)).mpr hi)
      · by_contra! hn
        have hi := (hmask _ (hread _ hn.le)).mp (s.head_before_exitIndex ω₀ hn)
        rw [hiter _ hn.le] at hi
        exact t.head_exitIndex ω₁ hi
    rw [htrace]
    have htrace' : b.trace ω₁ = t.trace ω₁ := by simp [WireEnd.trace, hhead', t]
    rw [htrace']
    apply List.ext_getElem
    · simp [hidx]
    · intro j hj hk
      rw [t.trace_getElem, s.trace_getElem]
      apply (hiter _ _).symm
      simpa using hk
  · have hd : a.dart ∈ a.trace ω₀ := by simp [WireEnd.trace, hhead]
    have hhead' : b.dart.head ∉ spliceInterior inside active₁ :=
      fun h ↦ hhead ((hmask _ (havoid _ hd)).mpr h)
    simp [WireEnd.trace, hhead, hhead', b]

open Network

/-- Counting the named changed wires by a local active endpoint gives at most
four wires per active site. This excludes isolated terminal pairs from the
resampling comparison, where they contribute only minimized constants. -/
theorem localActiveWire_count_le {inside active : Finset Vertex} (ω : Config)
    (localHeads : Finset {x : Vertex // x ∈ inside ∩ active})
    (wires : Finset (ExposedWire.Wires inside active ω))
    (hlocal : ∀ e ∈ wires, ∃ b : Bool, ∃ v ∈ localHeads,
      (ExposedWire.exterior ω).depart (e, b) = .inl v) :
    wires.card ≤ 4 * localHeads.card := by
  classical
  let G := ExposedWire.exterior (inside := inside) (active := active) ω
  let ends (v : {x : Vertex // x ∈ inside ∩ active}) :=
    (Finset.univ : Finset (Incidence (ExposedWire.Wires inside active ω))).filter
      (fun d ↦ G.depart d = .inl v)
  let names (v : {x : Vertex // x ∈ inside ∩ active}) := (ends v).image Prod.fst
  have hcount (v : {x : Vertex // x ∈ inside ∩ active}) : (names v).card ≤ 4 := by
    have hcard : (ends v).card = 4 := by
      dsimp only [ends, G]
      rw [← Fintype.card_subtype, ← ExposedWire.degree_eq_dart_card, ExposedWire.active_degree]
    exact Finset.card_image_le.trans_eq hcard
  have hcover : wires ⊆ localHeads.biUnion names := by
    intro e he
    obtain ⟨b, v, hv, he⟩ := hlocal e he
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr
      ⟨(e, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩⟩
  exact (Finset.card_le_card hcover).trans
    ((Finset.card_biUnion_le_card_mul _ _ _ fun v _ ↦ hcount v).trans_eq (mul_comm _ _))

/-- A seed resampling confined to a physical box can change activity only
within an explicit enlargement. The two terms beyond the box radius cover
the separation test and the nominee's local return inspection. -/
theorem active_resampling_congr_outside {ι : Type*} (D : ClockTest ι)
    (center : ι → Point) (origin : Point) (i : ι) (radius reach : ℝ)
    (hmetric : D.distance = fun i j ↦ dist (center i) (center j))
    (hmono : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    {lifetime lifetime' mark mark' : ι → ℝ} (hz : 0 ≤ mark i)
    (nomination' : ι → Option Vertex) (field' : Config)
    (hcenters : ∀ j, radius < dist origin (center j) →
      lifetime j = lifetime' j ∧ mark j = mark' j ∧ D.nomination j = nomination' j)
    (hfield : ∀ y : Vertex, radius < dist origin y.toPoint → D.field y = field' y)
    (hnominee : ∀ x, D.nomination i = some x → dist (center i) x.toPoint ≤ reach)
    (hreach : 0 ≤ reach)
    (hfar : radius + D.threshold D.time + reach + D.alpha * D.threshold D.time <
      dist origin (center i)) :
    D.active lifetime mark i ↔
      ({D with nomination := nomination', field := field'}).active lifetime' mark' i := by
  have ha : 0 ≤ D.alpha * D.threshold D.time := mul_nonneg hα hg
  have hi : radius < dist origin (center i) := by linarith
  obtain ⟨hl, hmark, hnom⟩ := hcenters i hi
  refine D.active_congr_local i hmono hg hα hz hmark hl ?_ nomination' field' hnom ?_
  · intro j hj
    rw [hmetric] at hj
    have ht := dist_triangle origin (center j) (center i)
    rw [dist_comm (center j) (center i)] at ht
    exact (hcenters j (by linarith)).1
  · intro x hx y _ hy _
    have ht := dist_triangle origin y.toPoint (center i)
    have ht' := dist_triangle y.toPoint x.toPoint (center i)
    rw [dist_comm y.toPoint x.toPoint, dist_comm x.toPoint (center i)] at ht'
    exact hfield y (by linarith [hnominee x hx])

/-- Coarse grid edge names with both endpoints inside the selected cell box. -/
@[expose] def localCoarseWireKeys (center : Vertex) (m : ℕ) : Finset PhysicalGrid.Key :=
  ((square center m) ×ˢ (Finset.univ : Finset Bool)).filter
    (fun e ↦ PhysicalGrid.head e ∈ square center m)

/-- With changed endpoints anchored in a cell square, their trial wire
energy is controlled by the actual common grid energy in a square of
five times the radius. The translated patches and edge names are supplied
by the anchors, rather than selected independently for every wire. -/
theorem localChangedWire_energy_le {V I : Type*} [Fintype I] (D : Graph V I)
    (u : V → ℝ) (gridLabels : Vertex → ℝ) (cells : Finset Vertex)
    (axis : Bool) (origin spacing : ℝ) (center : Vertex) (m : ℕ)
    (a b : I → PhysicalGrid.AnchoredEndpoint V)
    {ε A pointError : ℝ} (hε : 0 < ε) (hA : 0 ≤ A)
    (ht : ∀ i, (D i).tail = (a i).endpoint) (hh : ∀ i, (D i).head = (b i).endpoint)
    (hw : ∀ i, (D i).weight ≤ 1)
    (hanchors : ∀ i, (a i).cell ∈ square center m ∧ (b i).cell ∈ square center m)
    (hcommon : 2 * (∑ e ∈ localCoarseWireKeys center (5 * m),
      (PhysicalGrid.coarseWire cells axis origin spacing e).weight *
        (PhysicalGrid.coarseWire cells axis origin spacing e).step gridLabels ^ 2) +
      (2 * ((2 * (2 * m) : ℕ) + 1) * (2 * (2 * m) : ℕ) : ℝ) * spacing ^ 2 ≤ A)
    (hlink : ∀ i, ∀ p ∈ [a i, b i], match p.endpoint with
      | .free v => ε * (u v - PhysicalGrid.extend cells gridLabels axis origin spacing p.cell) ^ 2 ≤ A
      | .fixed g => (g - PhysicalGrid.extend cells gridLabels axis origin spacing p.cell) ^ 2 ≤ pointError * A) :
    energy D u ≤ (Fintype.card I : ℝ) *
      (3 * (2 * (ε⁻¹ + max 0 pointError) + (6 * Real.log (((2 * m : ℕ) : ℝ) + 1) + 24)) * A) := by
  classical
  refine PhysicalGrid.changed_energy_of_physical_patches D u gridLabels cells axis origin spacing
    (2 * m) (localCoarseWireKeys center (5 * m)) a b hε hA ht hh hw ?_ ?_ ?_ hcommon hlink
  · intro i
    have ha := (mem_square _ _ _).mp (hanchors i).1
    have hb := (mem_square _ _ _).mp (hanchors i).2
    exact abs_le.mpr ⟨by omega, by omega⟩
  · intro i
    have ha := (mem_square _ _ _).mp (hanchors i).1
    have hb := (mem_square _ _ _).mp (hanchors i).2
    exact abs_le.mpr ⟨by omega, by omega⟩
  · intro i e he
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
    let base : Vertex := (min (a i).cell.1 (b i).cell.1, min (a i).cell.2 (b i).cell.2)
    have ha := (mem_square _ _ _).mp (hanchors i).1
    have hb := (mem_square _ _ _).mp (hanchors i).2
    have hstructure (p : Vertex) (hp : p ∈ [(PhysicalGrid.keyAt base f).1,
        PhysicalGrid.head (PhysicalGrid.keyAt base f)]) : p ∈ square center (5 * m) := by
      have hp' := PhysicalGrid.patch_endpoints_in_box base f p hp
      dsimp only [base] at hp'
      apply (mem_square _ _ _).mpr
      omega
    change PhysicalGrid.keyAt base f ∈ localCoarseWireKeys center (5 * m)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hstructure _ (by simp), Finset.mem_univ _⟩,
        hstructure _ (by simp)⟩

/-- The deterministic changed-wire upper bound has the stated
resampling exponent: the wire count costs (M^{14}), while the weak
connections and the local grid test cost at most (M^2) per wire. -/
theorem changedWire_resampling_power {M A count pointError C P G grid : ℝ}
    (hM : 1 ≤ M) (hA : 0 ≤ A) (hcount : 0 ≤ count)
    (hP : 0 ≤ P) (hG : 0 ≤ G)
    (hc : count ≤ C * M ^ 14) (hp : pointError ≤ P) (hg : grid ≤ G * M) :
    count * (3 * (2 * ((M ^ 2) + max 0 pointError) + grid) * A) ≤
      (C * (3 * (2 * (1 + P) + G))) * M ^ 16 * A := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hM₂ : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hm : M ≤ M ^ 2 := by nlinarith [mul_nonneg hM₀ (sub_nonneg.mpr hM)]
  have hpoint : max 0 pointError ≤ P * M ^ 2 :=
    (max_le hP hp).trans (by simpa using mul_le_mul_of_nonneg_left hM₂ hP)
  have hgrid : grid ≤ G * M ^ 2 := hg.trans (mul_le_mul_of_nonneg_left hm hG)
  have hb : 3 * (2 * (M ^ 2 + max 0 pointError) + grid) ≤
      (3 * (2 * (1 + P) + G)) * M ^ 2 := by
    linarith only [hpoint, hgrid]
  calc
    _ ≤ count * ((3 * (2 * (1 + P) + G)) * M ^ 2 * A) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hA) hcount
    _ ≤ (C * M ^ 14) * ((3 * (2 * (1 + P) + G)) * M ^ 2 * A) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

open Network Exposure

@[instance_reducible] private noncomputable def resamplingDartEncoding : Encodable Dart :=
  Encodable.ofCountable Dart

/-- A physical wire is named by its two outward end darts. Using the same
encoding across masks preserves parallel wires and orders each surviving
wire in the same way before and after resampling. -/
noncomputable def stableWireKey {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) : ℕ × ℕ :=
  let p := @Encodable.encode Dart resamplingDartEncoding a.dart
  let q := @Encodable.encode Dart resamplingDartEncoding (a.other ω).dart
  (min p q, max p q)

theorem stableWireKey_other {inside active : Finset Vertex} (a : WireEnd inside active) (ω : Config) :
    stableWireKey (a.other ω) ω = stableWireKey a ω := by
  simp only [stableWireKey, WireEnd.other_other, min_comm, max_comm]

theorem wireTrace_getLast? {inside active : Finset Vertex} (d : WireEnd inside active) (ω : Config) :
    (d.trace ω).getLast? = some (d.lastDart ω) := by
  unfold WireEnd.trace WireEnd.lastDart
  split
  next h =>
    rw [List.getLast?_eq_getElem?, CutStub.trace_length, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by simp), CutStub.trace_getElem]
  next h => simp

/-- Every surviving directed wire keeps its key, including after the active
mask changes. The second end is recovered from the shared last dart. -/
theorem stableWireKey_eq_of_trace_eq {inside active₀ active₁ : Finset Vertex}
    (a : WireEnd inside active₀) (b : WireEnd inside active₁) {ω₀ ω₁ : Config}
    (hfirst : a.dart = b.dart) (htrace : a.trace ω₀ = b.trace ω₁) :
    stableWireKey a ω₀ = stableWireKey b ω₁ := by
  have hlast : a.lastDart ω₀ = b.lastDart ω₁ := Option.some.inj (by
    rw [← wireTrace_getLast? a ω₀, ← wireTrace_getLast? b ω₁, htrace])
  unfold stableWireKey
  rw [hfirst, show (a.other ω₀).dart = (b.other ω₁).dart from congrArg Dart.reverse hlast]

/-- The canonical key universe for the reduced ordinary network of a
completed configuration. -/
noncomputable def reducedResamplingKeys (inside active : Finset Vertex) (ω : Config) :
    Finset (ℕ × ℕ) := by
  classical
  letI := Fintype.ofFinite (WireEnd inside active)
  exact (Finset.univ : Finset (WireEnd inside active)).image fun a ↦ stableWireKey a ω

/-- The stable representation identifies exactly the two orientations
of one physical wire. It retains separate identifiers for parallel wires. -/
theorem stableWireKey_eq_iff {inside active : Finset Vertex} (ω : Config)
    (a b : WireEnd inside active) :
    stableWireKey a ω = stableWireKey b ω ↔ a = b ∨ a = b.other ω := by
  constructor
  · intro h
    let p := @Encodable.encode Dart resamplingDartEncoding a.dart
    let q := @Encodable.encode Dart resamplingDartEncoding (a.other ω).dart
    let r := @Encodable.encode Dart resamplingDartEncoding b.dart
    let s := @Encodable.encode Dart resamplingDartEncoding (b.other ω).dart
    have hpair : (min p q, max p q) = (min r s, max r s) := h
    have hcode : p = r ∨ p = s := by
      rcases le_total p q with hp | hp <;> rcases le_total r s with hr | hr
      · exact Or.inl (by simpa only [min_eq_left hp, min_eq_left hr] using congrArg Prod.fst hpair)
      · exact Or.inr (by simpa only [min_eq_left hp, min_eq_right hr] using congrArg Prod.fst hpair)
      · exact Or.inr (by simpa only [max_eq_left hp, max_eq_right hr] using congrArg Prod.snd hpair)
      · exact Or.inl (by simpa only [max_eq_left hp, max_eq_left hr] using congrArg Prod.snd hpair)
    let := resamplingDartEncoding
    exact hcode.elim (fun e ↦ Or.inl (WireEnd.dart_injective (Encodable.encode_injective e)))
      (fun e ↦ Or.inr (WireEnd.dart_injective (Encodable.encode_injective e)))
  · rintro (rfl | rfl)
    · rfl
    · exact stableWireKey_other _ _

/-- The ordinary wire names in the exposed graph correspond bijectively to
the canonical keys used by the common-network comparison. -/
noncomputable def stableWireKeyEquiv {inside active : Finset Vertex} (ω : Config) :
    ExposedWire.Wires inside active ω ≃ reducedResamplingKeys inside active ω := by
  classical
  letI := Fintype.ofFinite (WireEnd inside active)
  let label (e : ExposedWire.Wires inside active ω) : reducedResamplingKeys inside active ω :=
    ⟨stableWireKey (ExposedWire.endEquiv ω (e, false)) ω,
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  refine Equiv.ofBijective label ⟨?_, ?_⟩
  · intro e f hef
    have hk := (stableWireKey_eq_iff ω (ExposedWire.endEquiv ω (e, false))
      (ExposedWire.endEquiv ω (f, false))).mp (congrArg Subtype.val hef)
    rcases hk with hk | hk
    · exact congrArg Prod.fst ((ExposedWire.endEquiv ω).injective hk)
    · rw [← ExposedWire.endEquiv_reverse] at hk
      have hb := congrArg Prod.snd ((ExposedWire.endEquiv ω).injective hk)
      change false = true at hb
      contradiction
  · intro k
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp k.property
    obtain ⟨⟨e, b⟩, he⟩ := (ExposedWire.endEquiv ω).surjective a
    refine ⟨e, Subtype.ext ?_⟩
    change stableWireKey (ExposedWire.endEquiv ω (e, false)) ω = k.val
    rw [← ha, ← he]
    cases b
    · rfl
    · have hrev := ExposedWire.endEquiv_reverse ω (inside := inside) (active := active) (e, false)
      change ExposedWire.endEquiv ω (e, true) = _ at hrev
      rw [hrev, stableWireKey_other]

/-- A key belongs to a physical region when one of its active end darts
has its tail there. Terminal ends do not determine an active star. -/
noncomputable def resamplingKeyInRegion (inside region : Finset Vertex) (key : ℕ × ℕ) : Prop :=
  let decode (n : ℕ) := (@Encodable.decode Dart resamplingDartEncoding n).getD ⟨0, .east⟩
  (decode key.1).tail ∈ inside ∩ region ∨ (decode key.2).tail ∈ inside ∩ region

/-- Regional membership can be read from either physical orientation. -/
theorem resamplingKeyInRegion_at_key {inside active : Finset Vertex} (region : Finset Vertex)
    (a : WireEnd inside active) (ω : Config) :
    resamplingKeyInRegion inside region (stableWireKey a ω) ↔
      a.dart.tail ∈ inside ∩ region ∨ (a.other ω).dart.tail ∈ inside ∩ region := by
  classical
  let := resamplingDartEncoding
  let p := Encodable.encode a.dart
  let q := Encodable.encode (a.other ω).dart
  have hp : (Encodable.decode (α := Dart) p).getD ⟨0, .east⟩ = a.dart := by
    simp [p, Encodable.encodek]
  have hq : (Encodable.decode (α := Dart) q).getD ⟨0, .east⟩ = (a.other ω).dart := by
    simp [q, Encodable.encodek]
  rw [show stableWireKey a ω = (min p q, max p q) from rfl]
  rcases le_total p q with h | h
  · simp only [min_eq_left h, max_eq_right h, resamplingKeyInRegion, hp, hq]
  · simp only [min_eq_right h, max_eq_left h, resamplingKeyInRegion, hp, hq, or_comm]

/-- Regional membership is determined by the common wire key, so a
retained ordinary wire belongs to the same region in both samples. -/
theorem resamplingKeyInRegion_mono {inside region₀ region₁ : Finset Vertex}
    (h : region₀ ⊆ region₁) {k : ℕ × ℕ} (hk : resamplingKeyInRegion inside region₀ k) :
    resamplingKeyInRegion inside region₁ k := by
  unfold resamplingKeyInRegion at hk ⊢
  exact hk.imp (fun h₀ => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h₀).1, h (Finset.mem_inter.mp h₀).2⟩)
    (fun h₁ => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h₁).1, h (Finset.mem_inter.mp h₁).2⟩)

/-- The value of the stable key reindexing is the key of the false-bit
orientation. -/
theorem stableWireKeyEquiv_val {inside active : Finset Vertex} (ω : Config)
    (e : ExposedWire.Wires inside active ω) :
    (stableWireKeyEquiv ω e).val = stableWireKey (ExposedWire.endEquiv ω (e, false)) ω := by
  rfl

/-- Every key removed from the ordinary network by resampling comes from a
physical wire visiting a changed site. This applies separately to each of
the two fields, so neither list of changed wires needs a global count. -/
theorem resampledChangedKey_meets_changes {inside active₀ active₁ changed : Finset Vertex}
    {ω₀ ω₁ : Config} {k : ℕ × ℕ}
    (hfield : ∀ x ∉ changed, ω₀ x = ω₁ x)
    (hactive : ∀ x ∉ changed, x ∈ active₀ ↔ x ∈ active₁)
    (hk : k ∈ reducedResamplingKeys inside active₀ ω₀ \ reducedResamplingKeys inside active₁ ω₁) :
    ∃ a : WireEnd inside active₀, stableWireKey a ω₀ = k ∧
      (a.dart.tail ∈ changed ∨ ∃ d ∈ a.trace ω₀, d.head ∈ changed) := by
  classical
  obtain ⟨h₀, h₁⟩ := Finset.mem_sdiff.mp hk
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h₀
  refine ⟨a, rfl, ?_⟩
  by_contra! h
  obtain ⟨b, hfirst, htrace⟩ := wireTrace_stable_of_avoids_changes a hfield hactive h.1 h.2
  have hkey := stableWireKey_eq_of_trace_eq a b hfirst.symm htrace.symm
  let := Fintype.ofFinite (WireEnd inside active₁)
  exact h₁ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hkey.symm⟩)

/-- A changed wire that passes the good-wire test has both endpoints
in the prescribed enlargement of the region where any seed can change
the field or its active mask. -/
theorem resampledChangedKey_local_endpoints {inside active₀ active₁ changed : Finset Vertex}
    {ω₀ ω₁ : Config} {k : ℕ × ℕ} (center : Point) (radius span : ℝ)
    (hfield : ∀ x ∉ changed, ω₀ x = ω₁ x)
    (hactive : ∀ x ∉ changed, x ∈ active₀ ↔ x ∈ active₁)
    (hregion : ∀ x ∈ changed, dist center x.toPoint ≤ radius)
    (hgood : ∀ a : WireEnd inside active₀, ¬a.hasSpan ω₀ 0 1 span)
    (hk : k ∈ reducedResamplingKeys inside active₀ ω₀ \ reducedResamplingKeys inside active₁ ω₁) :
    ∃ a : WireEnd inside active₀, stableWireKey a ω₀ = k ∧
      dist center a.dart.tail.toPoint ≤ radius + span ∧
      dist center (a.other ω₀).dart.tail.toPoint ≤ radius + span := by
  obtain ⟨a, ha, htouch⟩ := resampledChangedKey_meets_changes hfield hactive hk
  let trail := a.trace ω₀
  have hfirst : a.dart ∈ trail := by
    unfold trail WireEnd.trace
    split
    next h =>
      apply List.mem_iff_getElem.mpr
      refine ⟨0, by simp, ?_⟩
      rw [CutStub.trace_getElem, Function.iterate_zero_apply]
    next _ => simp
  have hlast : a.lastDart ω₀ ∈ trail := by
    apply List.mem_iff_getElem?.mpr
    have h := wireTrace_getLast? a ω₀
    rw [List.getLast?_eq_getElem?] at h
    exact ⟨_, h⟩
  have hpt (d : Dart) (hd : d ∈ trail) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
      d.point p ∈ TraceSegment.trimmedPoints trail 0 1 :=
    Geometry.tracePoints_subset_untrimmed Set.univ trail ⟨Set.mem_univ _, d, hd, p, hp, rfl⟩
  have ht : ∃ y ∈ changed, y.toPoint ∈ TraceSegment.trimmedPoints trail 0 1 := by
    rcases htouch with ht | ⟨d, hd, ht⟩
    · exact ⟨a.dart.tail, ht, by simpa [Dart.point] using hpt a.dart hfirst 0 (by simp)⟩
    · exact ⟨d.head, ht, by simpa [Dart.point] using hpt d hd 1 (by simp)⟩
  obtain ⟨y, hy, hyt⟩ := ht
  have hmetric (x z : Point) : dist x z ≤ euclideanDistance x z := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, euclideanDistance]
    refine max_le ?_ ?_
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hnear (z : Point) (hz : z ∈ TraceSegment.trimmedPoints trail 0 1) :
      dist center z ≤ radius + span := by
    have he : euclideanDistance y.toPoint z < span :=
      lt_of_not_ge fun h ↦ hgood a ⟨y.toPoint, hyt, z, hz, h⟩
    exact (dist_triangle center y.toPoint z).trans
      (add_le_add (hregion y hy) ((hmetric _ _).trans he.le))
  refine ⟨a, ha, ?_, ?_⟩
  · exact hnear _ (by simpa [Dart.point] using hpt a.dart hfirst 0 (by simp))
  · exact hnear _ (by simpa [WireEnd.other, Dart.reverse, Dart.point] using hpt _ hlast 1 (by simp))

@[expose] def reducedEndpoint {G : Type*} (inside : Finset Vertex)
    (boundaryLabel : Dart → ℝ) (d : Dart) : Endpoint (G ⊕ inside) :=
  if h : d.tail ∈ inside then .free (.inr ⟨d.tail, h⟩) else .fixed (boundaryLabel d)

@[expose] noncomputable def reducedWireWeight (inside : Finset Vertex) (a b : Dart) : ℝ :=
  if a.tail ∈ inside ∧ b.tail ∈ inside then 1
  else if a.tail ∈ inside ∨ b.tail ∈ inside then 2 / 3 else 0

private theorem reducedWireWeight_swap (inside : Finset Vertex) (a b : Dart) :
    reducedWireWeight inside a b = reducedWireWeight inside b a := by
  simp only [reducedWireWeight, and_comm, or_comm]

/-- Each decoded wire has the same endpoint pins in either configuration.
An external leaf has been eliminated to its prescribed pin with weight
two thirds. A wire with two external ends is a separate constant. -/
noncomputable def reducedResamplingWire {G : Type*} (inside : Finset Vertex)
    (boundaryLabel : Dart → ℝ) (key : ℕ × ℕ) : Wire (G ⊕ inside) := by
  classical
  let decode (n : ℕ) := (@Encodable.decode Dart resamplingDartEncoding n).getD ⟨0, .east⟩
  let a := decode key.1
  let b := decode key.2
  exact ⟨reducedEndpoint inside boundaryLabel a, reducedEndpoint inside boundaryLabel b,
    reducedWireWeight inside a b, by unfold reducedWireWeight; split_ifs <;> norm_num⟩

/-- The weight of a keyed wire is determined solely by which of its two
physical ends are active. In particular, isolated terminal keys cost zero. -/
theorem reducedResamplingWire_weight_at_key {G : Type*} {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) (boundaryLabel : Dart → ℝ) :
    (reducedResamplingWire (G := G) inside boundaryLabel (stableWireKey a ω)).weight =
      reducedWireWeight inside a.dart (a.other ω).dart := by
  classical
  let := resamplingDartEncoding
  let p := Encodable.encode a.dart
  let q := Encodable.encode (a.other ω).dart
  have hp : (Encodable.decode (α := Dart) p).getD ⟨0, .east⟩ = a.dart := by
    simp [p, Encodable.encodek]
  have hq : (Encodable.decode (α := Dart) q).getD ⟨0, .east⟩ = (a.other ω).dart := by
    simp [q, Encodable.encodek]
  rw [show stableWireKey a ω = (min p q, max p q) from rfl]
  rcases le_total p q with h | h
  · simp only [min_eq_left h, max_eq_right h, reducedResamplingWire, hp, hq]
  · simp only [min_eq_right h, max_eq_left h, reducedResamplingWire, hp, hq, reducedWireWeight_swap]

/-- The effective changed-key list retains only wires with positive
conductance. Removing the zero-weight isolated pairs preserves the Euler
and energy comparison while avoiding a count of terminal-only wires. -/
noncomputable def reducedChangedSupport (inside active₀ active₁ : Finset Vertex) (ω₀ ω₁ : Config) :
    Finset (ℕ × ℕ) := by
  classical
  exact (reducedResamplingKeys inside active₀ ω₀ \ reducedResamplingKeys inside active₁ ω₁).filter
    (fun k => 0 < (reducedResamplingWire (G := Unit) inside (fun _ => 0) k).weight)

/-- Positivity of a changed wire depends on the key and the cut, with no
reference to the scalar coordinate of a boundary pin. -/
theorem mem_reducedChangedSupport_iff {G : Type*}
    {inside active₀ active₁ : Finset Vertex} {ω₀ ω₁ : Config} {k : ℕ × ℕ}
    (pin : Dart → ℝ) :
    k ∈ reducedChangedSupport inside active₀ active₁ ω₀ ω₁ ↔
      k ∈ reducedResamplingKeys inside active₀ ω₀ \ reducedResamplingKeys inside active₁ ω₁ ∧
        0 < (reducedResamplingWire (G := G) inside pin k).weight := by
  classical
  simp only [reducedChangedSupport, Finset.mem_filter]
  rfl

/-- In a good sample, every effective changed wire has a local active end.
The count is at most four times the number of local active sites. -/
theorem reducedChangedSupport_card_le {inside active₀ active₁ changed region : Finset Vertex}
    {ω₀ ω₁ : Config} (center : Point) (radius span : ℝ)
    (hfield : ∀ x ∉ changed, ω₀ x = ω₁ x)
    (hactive : ∀ x ∉ changed, x ∈ active₀ ↔ x ∈ active₁)
    (hregion : ∀ x ∈ changed, dist center x.toPoint ≤ radius)
    (hgood : ∀ a : WireEnd inside active₀, ¬a.hasSpan ω₀ 0 1 span)
    (hcover : ∀ x ∈ inside, dist center x.toPoint ≤ radius + span → x ∈ region) :
    (reducedChangedSupport inside active₀ active₁ ω₀ ω₁).card ≤ 4 * (active₀ ∩ region).card := by
  classical
  let := Fintype.ofFinite (WireEnd inside active₀)
  let nearEnds := Finset.univ.filter fun a : WireEnd inside active₀ => a.dart.tail ∈ active₀ ∩ region
  have hsub : reducedChangedSupport inside active₀ active₁ ω₀ ω₁ ⊆
      nearEnds.image (fun a => stableWireKey a ω₀) := by
    intro k hk
    obtain ⟨hchanged, hpositive⟩ := Finset.mem_filter.mp hk
    obtain ⟨a, rfl, hleft, hright⟩ := resampledChangedKey_local_endpoints center radius span
      hfield hactive hregion hgood hchanged
    have hin : a.dart.tail ∈ inside ∨ (a.other ω₀).dart.tail ∈ inside := by
      change 0 < (reducedResamplingWire (G := Unit) inside (fun _ => 0) (stableWireKey a ω₀)).weight at hpositive
      rw [reducedResamplingWire_weight_at_key] at hpositive
      by_contra! h
      simp [reducedWireWeight, h.1, h.2] at hpositive
    have hnear (e : WireEnd inside active₀) (he : e.dart.tail ∈ inside)
        (hd : dist center e.dart.tail.toPoint ≤ radius + span) : e ∈ nearEnds := by
      have ha : e.dart.tail ∈ active₀ := by
        by_contra hn
        exact e.atStop (Finset.mem_sdiff.mpr ⟨he, hn⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mpr ⟨ha, hcover _ he hd⟩⟩
    rcases hin with hl | hr
    · exact Finset.mem_image.mpr ⟨a, hnear a hl hleft, rfl⟩
    · exact Finset.mem_image.mpr ⟨a.other ω₀, hnear (a.other ω₀) hr hright, stableWireKey_other a ω₀⟩
  calc
    _ ≤ (nearEnds.image (fun a => stableWireKey a ω₀)).card := Finset.card_le_card hsub
    _ ≤ nearEnds.card := Finset.card_image_le
    _ ≤ ((active₀ ∩ region) ×ˢ (Finset.univ : Finset Direction)).card := by
      apply Finset.card_le_card_of_injOn (fun a : WireEnd inside active₀ => (a.dart.tail, a.dart.direction))
      · intro a ha
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).2, Finset.mem_univ _⟩
      · intro a _ b _ hab
        apply WireEnd.dart_injective
        exact Dart.ext (congrArg Prod.fst hab) (congrArg Prod.snd hab)
    _ = _ := by rw [Finset.card_product, Finset.card_univ, show Fintype.card Direction = 4 from rfl, mul_comm]

/-- The keyed wire has exactly the reduced physical energy, independently of
which physical orientation was used to name it. -/
theorem reducedResamplingWire_energy_at_key {G : Type*} {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) (boundaryLabel : Dart → ℝ) (u : G ⊕ inside → ℝ) :
    let b := a.other ω
    let w := reducedResamplingWire inside boundaryLabel (stableWireKey a ω)
    w.weight * w.step u ^ 2 =
      reducedWireWeight inside a.dart b.dart *
        ((reducedEndpoint inside boundaryLabel a.dart).label u -
          (reducedEndpoint inside boundaryLabel b.dart).label u) ^ 2 := by
  classical
  let := resamplingDartEncoding
  let p := Encodable.encode a.dart
  let q := Encodable.encode (a.other ω).dart
  have hp : (Encodable.decode (α := Dart) p).getD ⟨0, .east⟩ = a.dart := by
    simp [p, Encodable.encodek]
  have hq : (Encodable.decode (α := Dart) q).getD ⟨0, .east⟩ = (a.other ω).dart := by
    simp [q, Encodable.encodek]
  dsimp only
  rw [show stableWireKey a ω = (min p q, max p q) from rfl]
  rcases le_total p q with h | h
  · simp only [min_eq_left h, max_eq_right h, reducedResamplingWire, hp, hq, Wire.step]
  · simp only [min_eq_right h, max_eq_left h, reducedResamplingWire, hp, hq, Wire.step]
    rw [reducedWireWeight_swap]
    ring

/-- The whole reduced ordinary energy is preserved when the actual exposed
wires are reindexed by their stable physical keys. -/
theorem reducedResamplingEnergy_eq_exposed_sum {G : Type*} {inside active : Finset Vertex}
    (ω : Config) (boundaryLabel : Dart → ℝ) (u : G ⊕ inside → ℝ) :
    energy (fun k : reducedResamplingKeys inside active ω ↦
      reducedResamplingWire inside boundaryLabel k.val) u =
      ∑ e : ExposedWire.Wires inside active ω,
        let a := ExposedWire.endEquiv ω (e, false)
        let b := a.other ω
        reducedWireWeight inside a.dart b.dart *
          ((reducedEndpoint inside boundaryLabel a.dart).label u -
            (reducedEndpoint inside boundaryLabel b.dart).label u) ^ 2 := by
  classical
  unfold energy
  symm
  apply Fintype.sum_equiv (stableWireKeyEquiv ω)
  intro e
  exact (reducedResamplingWire_energy_at_key (ExposedWire.endEquiv ω (e, false)) ω
    boundaryLabel u).symm

/-- Active sites in the common physical vertex set. -/
@[expose] def reducedActiveSites (inside active : Finset Vertex) : Finset inside :=
  inside.attach.filter fun v ↦ v.val ∈ active

private def restrictReducedEndpoint {G : Type*} {inside : Finset Vertex} (active : Finset inside) :
    Endpoint (G ⊕ inside) → Endpoint (G ⊕ active)
  | .fixed g => .fixed g
  | .free (.inl g) => .free (.inl g)
  | .free (.inr v) => if h : v ∈ active then .free (.inr ⟨v, h⟩) else .fixed 0

/-- Restrict a named physical wire to the field's active vertices. The branch
for an inactive free end is unreachable for an actual exposed wire. -/
def restrictReducedWire {G : Type*} {inside : Finset Vertex} (active : Finset inside)
    (w : Wire (G ⊕ inside)) : Wire (G ⊕ active) :=
  ⟨restrictReducedEndpoint active w.tail, restrictReducedEndpoint active w.head, w.weight, w.weight_nonneg⟩

private theorem reembed_reducedEndpoint {G : Type*} {inside active : Finset Vertex}
    (boundaryLabel : Dart → ℝ) (a : WireEnd inside active) :
    embedEndpoint (activeResamplingInclusion (G := G) (reducedActiveSites inside active))
        (restrictReducedEndpoint (reducedActiveSites inside active)
          (reducedEndpoint inside boundaryLabel a.dart)) = reducedEndpoint inside boundaryLabel a.dart := by
  by_cases hin : a.dart.tail ∈ inside
  · have ha : a.dart.tail ∈ active := by
      by_contra hnot
      exact a.atStop (Finset.mem_sdiff.mpr ⟨hin, hnot⟩)
    have hlocal : (⟨a.dart.tail, hin⟩ : inside) ∈ reducedActiveSites inside active := by
      simp [reducedActiveSites, ha]
    simp [reducedEndpoint, hin, restrictReducedEndpoint, hlocal, embedEndpoint, activeResamplingInclusion]
  · simp [reducedEndpoint, hin, restrictReducedEndpoint, embedEndpoint]

/-- Each reduced physical wire, restricted to the field's active sites and
then embedded in the common network, is exactly its original keyed wire. -/
theorem reembed_reducedResamplingWire {G : Type*} {inside active : Finset Vertex}
    (ω : Config) (boundaryLabel : Dart → ℝ) (k : reducedResamplingKeys inside active ω) :
    embedResamplingWire (activeResamplingInclusion (G := G) (reducedActiveSites inside active))
        (restrictReducedWire (reducedActiveSites inside active)
          (reducedResamplingWire inside boundaryLabel k.val)) =
      reducedResamplingWire inside boundaryLabel k.val := by
  classical
  let := Fintype.ofFinite (WireEnd inside active)
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp k.property
  rw [← ha]
  let := resamplingDartEncoding
  let p := Encodable.encode a.dart
  let q := Encodable.encode (a.other ω).dart
  have hp : (Encodable.decode (α := Dart) p).getD ⟨0, .east⟩ = a.dart := by
    simp [p, Encodable.encodek]
  have hq : (Encodable.decode (α := Dart) q).getD ⟨0, .east⟩ = (a.other ω).dart := by
    simp [q, Encodable.encodek]
  rw [show stableWireKey a ω = (min p q, max p q) from rfl]
  rcases le_total p q with h | h
  · simp only [min_eq_left h, max_eq_right h, reducedResamplingWire, hp, hq,
      restrictReducedWire, embedResamplingWire, reembed_reducedEndpoint]
  · simp only [min_eq_right h, max_eq_left h, reducedResamplingWire, hp, hq,
      restrictReducedWire, embedResamplingWire, reembed_reducedEndpoint]

/-- Extend an actual reduced-network minimizer to the common named graph,
including dummy connections at every absent active site. -/
theorem extendPhysicalResampling_harmonic {G Ec : Type*} [Fintype Ec]
    {inside active : Finset Vertex} (ω : Config) (boundaryLabel : Dart → ℝ)
    (coarse : Graph G Ec) (cell : inside → G) (ε : ℝ) (hε : 0 ≤ ε)
    (u : G ⊕ reducedActiveSites inside active → ℝ)
    (hu : IsHarmonic ((activeResamplingBase (reducedActiveSites inside active) coarse cell ε hε).join
      (fun k : reducedResamplingKeys inside active ω ↦
        restrictReducedWire _ (reducedResamplingWire inside boundaryLabel k.val))) u) :
    IsHarmonic ((fullResamplingBase coarse cell ε hε).join
      (fun k : reducedResamplingKeys inside active ω ↦
        reducedResamplingWire inside boundaryLabel k.val))
      (extendResamplingLabel (reducedActiveSites inside active) cell u) := by
  have hlift := extendResamplingLabel_harmonic (reducedActiveSites inside active) coarse cell ε hε _ u hu
  simpa only [reembed_reducedResamplingWire] using hlift

section RetainedWireSplit

variable {V K Ec : Type*} [Fintype Ec] [DecidableEq K]

omit [DecidableEq K] in
theorem energy_supportedKeys (wire : K → Wire V) (keys : Finset K) (u : V → ℝ) :
    energy (fun k : keys ↦ wire k.val) u = ∑ k ∈ keys, (wire k).weight * (wire k).step u ^ 2 := by
  unfold energy
  exact (Finset.sum_subtype keys (fun _ ↦ Iff.rfl) (fun k ↦ (wire k).weight * (wire k).step u ^ 2)).symm

omit [DecidableEq K] in
/-- A homogeneous wire variation agrees with the sum over its finite key set. -/
theorem variationEnergy_supportedKeys (wire : K → Wire V) (keys : Finset K) (u : V → ℝ) :
    variationEnergy (fun k : keys ↦ wire k.val) u = ∑ k ∈ keys, (wire k).weight * (wire k).drop u ^ 2 := by
  unfold variationEnergy
  exact (Finset.sum_subtype keys (fun _ ↦ Iff.rfl) (fun k ↦ (wire k).weight * (wire k).drop u ^ 2)).symm

/-- Splitting the physical key list preserves every homogeneous variation. -/
theorem resamplingVariation_split_keys (base : Graph V Ec) (wire : K → Wire V)
    (keys other : Finset K) (u : V → ℝ) :
    variationEnergy (base.join (fun k : keys ↦ wire k.val)) u =
      variationEnergy ((base.join (fun k : ↥(keys ∩ other) ↦ wire k.val)).join
        (fun k : ↥(keys \ other) ↦ wire k.val)) u := by
  simp only [variationEnergy_join, variationEnergy_supportedKeys]
  have hd : Disjoint (keys ∩ other) (keys \ other) :=
    Finset.disjoint_left.mpr fun k hk hl ↦ (Finset.mem_sdiff.mp hl).2 (Finset.mem_inter.mp hk).2
  have hu : keys ∩ other ∪ (keys \ other) = keys := by
    ext k
    by_cases h : k ∈ other <;> simp [h]
  rw [add_assoc, ← Finset.sum_union hd, hu]

/-- Stable wire identifiers give the exact energy decomposition needed for
resampling. The common graph contains the full base and every surviving
ordinary wire. The two varying graphs contain only truly changed keys. -/
theorem resamplingEnergy_split_keys (base : Graph V Ec) (wire : K → Wire V)
    (keys other : Finset K) (u : V → ℝ) :
    energy (base.join (fun k : keys ↦ wire k.val)) u =
      energy ((base.join (fun k : ↥(keys ∩ other) ↦ wire k.val)).join
        (fun k : ↥(keys \ other) ↦ wire k.val)) u := by
  simp only [energy_join, energy_supportedKeys]
  have hd : Disjoint (keys ∩ other) (keys \ other) := by
    exact Finset.disjoint_left.mpr fun k hk hl ↦
      (Finset.mem_sdiff.mp hl).2 (Finset.mem_inter.mp hk).2
  have hu : keys ∩ other ∪ (keys \ other) = keys := by
    ext k
    by_cases h : k ∈ other <;> simp [h]
  rw [add_assoc, ← Finset.sum_union hd, hu]

/-- The split is compatible with the actual common-network Euler equation. -/
theorem resamplingHarmonic_split_keys (base : Graph V Ec) (wire : K → Wire V)
    (keys other : Finset K) (u : V → ℝ)
    (hu : IsHarmonic (base.join (fun k : keys ↦ wire k.val)) u) :
    IsHarmonic ((base.join (fun k : ↥(keys ∩ other) ↦ wire k.val)).join
      (fun k : ↥(keys \ other) ↦ wire k.val)) u := by
  apply (harmonic_iff_minimizes _ _).mpr
  intro v
  rw [← resamplingEnergy_split_keys, ← resamplingEnergy_split_keys]
  exact (harmonic_iff_minimizes _ _).mp hu v

end RetainedWireSplit

/-- Apply the Euler comparison to the two actual reduced exposures. The
ordinary wire sets are compared by their stable keys, and the inactive
site labels are extended through the common dummy connections. -/
theorem physicalResampling_minimizer_difference_le {G Ec : Type*} [Fintype Ec]
    {inside active₀ active₁ : Finset Vertex} (ω₀ ω₁ : Config) (boundaryLabel : Dart → ℝ)
    (coarse : Graph G Ec) (cell : inside → G) (ε : ℝ) (hε : 0 ≤ ε)
    (u₀ : G ⊕ reducedActiveSites inside active₀ → ℝ)
    (u₁ : G ⊕ reducedActiveSites inside active₁ → ℝ)
    (hu₀ : IsHarmonic ((activeResamplingBase (reducedActiveSites inside active₀) coarse cell ε hε).join
      (fun k : reducedResamplingKeys inside active₀ ω₀ ↦
        restrictReducedWire _ (reducedResamplingWire inside boundaryLabel k.val))) u₀)
    (hu₁ : IsHarmonic ((activeResamplingBase (reducedActiveSites inside active₁) coarse cell ε hε).join
      (fun k : reducedResamplingKeys inside active₁ ω₁ ↦
        restrictReducedWire _ (reducedResamplingWire inside boundaryLabel k.val))) u₁)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) :
    let keys₀ := reducedResamplingKeys inside active₀ ω₀
    let keys₁ := reducedResamplingKeys inside active₁ ω₁
    let wire : ℕ × ℕ → Wire (G ⊕ inside) := reducedResamplingWire inside boundaryLabel
    let C := (fullResamplingBase coarse cell ε hε).join (fun k : ↥(keys₀ ∩ keys₁) ↦ wire k.val)
    let D₀ := fun k : ↥(keys₀ \ keys₁) ↦ wire k.val
    let D₁ := fun k : ↥(keys₁ \ keys₀) ↦ wire k.val
    let w₀ := extendResamplingLabel (reducedActiveSites inside active₀) cell u₀
    let w₁ := extendResamplingLabel (reducedActiveSites inside active₁) cell u₁
    let f := fun v ↦ w₁ v - w₀ v
    energy D₀ w₀ ≤ A → energy D₁ w₀ ≤ K * A →
    variationEnergy D₀ f ≤ K * variationEnergy (C.join D₁) f →
    variationEnergy (C.join D₁) f ≤ 4 * K * A := by
  dsimp only
  intro h₀ h₁ hhom
  let keys₀ := reducedResamplingKeys inside active₀ ω₀
  let keys₁ := reducedResamplingKeys inside active₁ ω₁
  let wire : ℕ × ℕ → Wire (G ⊕ inside) := reducedResamplingWire inside boundaryLabel
  let base := fullResamplingBase coarse cell ε hε
  have he₀ := extendPhysicalResampling_harmonic ω₀ boundaryLabel coarse cell ε hε u₀ hu₀
  have he₁ := extendPhysicalResampling_harmonic ω₁ boundaryLabel coarse cell ε hε u₁ hu₁
  have hsplit₀ := resamplingHarmonic_split_keys base wire keys₀ keys₁ _ he₀
  have hsplit₁ := resamplingHarmonic_split_keys base wire keys₁ keys₀ _ he₁
  rw [Finset.inter_comm keys₁ keys₀] at hsplit₁
  exact comparison_energy_le _ _ _ hsplit₀ hsplit₁ hA hK h₀ h₁ hhom

end ResampledWire

section ExteriorCompetitor

open Network

private theorem uniformMean_sum_comm {J : Type*} [Fintype J] (f : Fin 3 → J → ℝ) :
    uniformMean (fun p ↦ ∑ j, f p j) = ∑ j, uniformMean (fun p ↦ f p j) := by
  unfold uniformMean
  rw [Finset.sum_comm, Finset.sum_div]

/-- With the grid labels held fixed, the actual weak connection edges see
only the zero-mean forest perturbation. Their mean increment is bounded
by the proved global square-variation budget, including when a vertex has
no weak connection. -/
theorem centered_forest_connection_increment_le {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] {G : Exterior V E}
    (F : G.RootForest) (r : ℕ) (f : Fin 4 → ℝ) (hf : ∑ i, f i = 0)
    (u grid weight : V → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hw : ∀ v, weight v ≤ ε) :
    let η := fun p ↦ F.perturb r (switchShift f p)
    uniformMean (fun p ↦ ∑ v, weight v * ((u v + η p v - grid v) ^ 2 - (u v - grid v) ^ 2)) ≤
      ε * ((3 / 16) * centeredStar f) := by
  dsimp only
  let η := fun p ↦ F.perturb r (switchShift f p)
  have hchange (v : V) :
      uniformMean (fun p ↦ weight v * ((u v + η p v - grid v) ^ 2 - (u v - grid v) ^ 2)) =
        weight v * uniformMean (fun p ↦ η p v ^ 2) := by
    have hform (p : Fin 3) : u v + η p v - grid v = (u v - grid v) + η p v := by ring
    simp_rw [hform]
    have hmul (z : Fin 3 → ℝ) : uniformMean (fun p ↦ weight v * z p) =
        weight v * uniformMean z := by
      unfold uniformMean
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [hmul, mean_square_shift (u v - grid v) (fun p ↦ η p v)
      (F.switch_perturb_mean_zero r f hf v)]
  rw [uniformMean_sum_comm]
  calc
    _ = ∑ v, weight v * uniformMean (fun p ↦ η p v ^ 2) :=
      Finset.sum_congr rfl fun v _ ↦ hchange v
    _ ≤ ∑ v, ε * uniformMean (fun p ↦ η p v ^ 2) :=
      Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hw v)
        (div_nonneg (Finset.sum_nonneg fun p _ ↦ sq_nonneg _) (by norm_num))
    _ = ε * uniformMean (fun p ↦ ∑ v, η p v ^ 2) := by
      rw [← Finset.mul_sum, uniformMean_sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (F.centered_switch_forest_bracket r f hf) hε

/-- With the prescribed cutoff, the exterior comparison includes all ordinary
wires, the terminal penalties, and the weak grid connections. Only the
short cross circuits are charged and the grid labels remain fixed. -/
theorem centered_forest_trial_increment_le {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {G : Exterior V E}
    (F : G.RootForest) (r : ℕ) (u grid weight : V → ℝ) (x : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hw : ∀ v, weight v ≤ ε) :
    let ports := fun i ↦ u (F.root i)
    let f := centered ports
    let η := fun p ↦ F.perturb r (switchShift f p)
    let trial := fun p w ↦ u w + η p w
    let c := ∑ s ∈ F.crossCircuitFamily r, (1 / 3 : ℝ) ^ s.card
    uniformMean (fun p ↦ pairedEnergy (fun i ↦ trial p (F.root i)) p +
      (∑ e, (G.wireSq (trial p) e - G.wireSq u e)) +
      2 * (∑ w ∈ F.terminal, η p w ^ 2) - (∑ i, (ports i - x) ^ 2) +
      ∑ v, weight v * ((trial p v - grid v) ^ 2 - (u v - grid v) ^ 2)) ≤
      (4 * c + (1 / 8 : ℝ) * (1 / 3 : ℝ) ^ r + (3 / 16) * ε) *
      centeredStar f - 4 * (meanFour ports - x) ^ 2 := by
  have hordinary := F.centered_switch_forest_drift r u x
  have hweak := centered_forest_connection_increment_le F r
    (centered (fun i ↦ u (F.root i))) (centered_sum _) u grid weight hε hw
  dsimp only at hordinary hweak ⊢
  simp only [uniformMean, Finset.sum_add_distrib, add_div] at hordinary hweak ⊢
  linear_combination hordinary + hweak

/-- The transport cutoff is chosen before the exterior exploration. -/
noncomputable def transportForestDepth (M : ℝ) : ℕ :=
  ⌈(2 * Real.log M) / Real.log 3⌉₊

theorem transportForestDepth_cutoff_cost {M : ℝ} (hM : 0 < M) :
    (1 / 3 : ℝ) ^ transportForestDepth M ≤ (M ^ 2)⁻¹ := by
  have hl : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have ht : 2 * Real.log M ≤ (transportForestDepth M : ℝ) * Real.log 3 :=
    (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have he : (1 / 3 : ℝ) ^ transportForestDepth M =
      Real.exp (-((transportForestDepth M : ℝ) * Real.log 3)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), one_div, inv_pow]
  rw [he, ← Real.exp_log (show 0 < M ^ 2 by positivity), ← Real.exp_neg, Real.log_pow]
  exact Real.exp_le_exp.mpr (by simpa using neg_le_neg ht)

theorem transportForest_crossCircuit_length {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Exterior V E}
    (F : G.RootForest) (r : ℕ) {s : Finset (E ⊕ Fin 4)}
    (hs : s ∈ F.crossCircuitFamily r) : s.card ≤ 2 * r + 3 := by
  classical
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
  rw [F.crossCircuitSupport_card]
  have he := (Finset.mem_filter.mp e.property).2
  have ht := (Finset.mem_filter.mp he.1).2
  have hh := (Finset.mem_filter.mp he.2.1).2
  omega

end ExteriorCompetitor

section FixedClockStep

open Exposure

/-- A peer lifetime rings in the observation interval. The candidate's own
lifetime is excluded. -/
noncomputable def peerLifetimeRing {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (h : ℝ) (i : O.active) : Set (O.Coordinate → ℝ) := by
  classical
  exact ⋃ j ∈ (Finset.univ.filter (fun j : O.alive ↦ (j : ι) ≠ i)),
    O.nearRing h (.inl j)

/-- The total probability of a candidate removal together with any peer's
lifetime ring is quadratic in the elapsed time. -/
theorem removed_inter_peerLifetimeRing_le {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (i : O.active)
    {h : ℝ} (hh : 0 ≤ h) (hTime : 0 ≤ D.time) (hStart : D.start ≤ D.time)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t) (hα : 0 ≤ D.alpha)
    (hgrowth : ∀ t ∈ Set.Icc D.time (D.time + h), D.threshold t ≤
      D.threshold D.time * Real.exp ((t - D.time) / 2)) :
    O.posterior.real (O.removed h i ∩ peerLifetimeRing O h i) ≤
      (Fintype.card O.alive : ℝ) * ((2001 * h) * h) := by
  classical
  let peers := Finset.univ.filter (fun j : O.alive ↦ (j : ι) ≠ i)
  change O.posterior.real (O.removed h i ∩ ⋃ j ∈ peers, O.nearRing h (.inl j)) ≤ _
  rw [Set.inter_iUnion₂]
  calc
    _ ≤ ∑ j ∈ peers, O.posterior.real (O.removed h i ∩ O.nearRing h (.inl j)) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ peers, ((2001 * h) * h) := Finset.sum_le_sum fun j hj ↦
      O.removal_inter_peerRing_le i j (Finset.mem_filter.mp hj).2 hh hTime hStart hg hα hgrowth
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)

/-- Outside peer lifetime rings, every hidden nominee from another center is
still potential, so filling the hidden pairings does not change the candidate
removal test. -/
theorem removed_iff_filled_outside_peerLifetimeRing_ae {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (i : O.active)
    (center : ι → Point) (hdist : D.distance = fun a b ↦ dist (center a) (center b))
    (hidden : Finset Vertex) {h d : ℝ}
    (hStart : D.start ≤ D.time + h) (hd : 1 ≤ d)
    (hα : 0 ≤ D.alpha) (hα' : D.alpha ≤ 1 / 4)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t)
    (hgNow : 0 ≤ D.threshold D.time) (hgLater : 0 ≤ D.threshold (D.time + h))
    (hspacing : ∀ a b, a ≠ b → 20 * d ≤ dist (center a) (center b))
    (hnear : ∀ a x, D.nomination a = some x → dist (center a) x.toPoint ≤ d)
    (hhidden : ∀ y ∈ hidden, ∃ j : O.alive, D.nomination j = some y) :
    ∀ᵐ v ∂O.posterior, v ∉ peerLifetimeRing O h i →
      ∀ p : (x : hidden) → Pairing,
        (¬(({ D.atTime (D.time + h) with field := fill hidden D.field p } : ClockTest ι).active
          (O.fillLifetime v) (O.fillMark v) i)) ↔ v ∈ O.removed h i := by
  classical
  filter_upwards [O.posterior_ae_above hg hgNow hα] with v hv
  intro hno p
  apply O.removed_field_fill_of_no_peer_ring v i center hdist hidden p hStart hd hα'
    hgLater hspacing hnear
  intro y hy
  obtain ⟨j, hnom⟩ := hhidden y hy
  refine ⟨j, hnom, fun hne ↦ ?_⟩
  have hnot : v ∉ O.nearRing h (.inl j) := by
    intro hr
    apply hno
    unfold peerLifetimeRing
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, hr⟩
  have htime : D.time < v (.inl j) := hv (.inl j)
  have hsurvive : D.time + h < v (.inl j) := by
    by_contra! hle
    exact hnot ⟨htime, hle⟩
  simpa only [Potential, ClockObservation.fillLifetime, dite_eq_left j.property] using hsurvive

/-- An exceptional observation has two distinct removals, or a removal
together with a lifetime ring at another center. -/
noncomputable def conflictingRemoval {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (h : ℝ) : Set (O.Coordinate → ℝ) :=
  (⋃ i : O.active, O.removed h i ∩ peerLifetimeRing O h i) ∪
    (⋃ i : O.active, ⋃ j : {j : O.active // j ≠ i}, O.removed h i ∩ O.removed h j)

theorem conflictingRemoval_mass_le {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D)
    {h : ℝ} (hh : 0 ≤ h) (hTime : 0 ≤ D.time) (hStart : D.start ≤ D.time)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t) (hα : 0 ≤ D.alpha)
    (hgrowth : ∀ t ∈ Set.Icc D.time (D.time + h), D.threshold t ≤
      D.threshold D.time * Real.exp ((t - D.time) / 2)) :
    O.posterior.real (conflictingRemoval O h) ≤
      (Fintype.card O.active : ℝ) *
        ((Fintype.card O.alive : ℝ) * ((2001 * h) * h) +
          (Fintype.card O.active : ℝ) * (2001 * h) ^ 2) := by
  classical
  let μ := O.posterior
  let P := (Fintype.card O.alive : ℝ) * ((2001 * h) * h)
  let Q := (2001 * h) ^ 2
  have hpeer : μ.real (⋃ i : O.active, O.removed h i ∩ peerLifetimeRing O h i) ≤
      (Fintype.card O.active : ℝ) * P := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc
      _ ≤ ∑ _i : O.active, P := Finset.sum_le_sum fun i _ ↦
        removed_inter_peerLifetimeRing_le O i hh hTime hStart hg hα hgrowth
      _ = _ := by simp [nsmul_eq_mul]
  have hpairs (i : O.active) :
      μ.real (⋃ j : {j : O.active // j ≠ i}, O.removed h i ∩ O.removed h j) ≤
        (Fintype.card O.active : ℝ) * Q := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc
      _ ≤ ∑ _j : {j : O.active // j ≠ i}, Q := Finset.sum_le_sum fun j _ ↦
        O.double_removal_probability_le (Ne.symm j.property) hh hTime hStart hg hα hgrowth
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by dsimp [Q]; positivity)
        exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hmultiple :
      μ.real (⋃ i : O.active, ⋃ j : {j : O.active // j ≠ i},
        O.removed h i ∩ O.removed h j) ≤ (Fintype.card O.active : ℝ) *
          ((Fintype.card O.active : ℝ) * Q) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc
      _ ≤ ∑ _i : O.active, (Fintype.card O.active : ℝ) * Q :=
        Finset.sum_le_sum fun i _ ↦ hpairs i
      _ = _ := by simp [nsmul_eq_mul]
  unfold conflictingRemoval
  refine (measureReal_union_le _ _).trans ((add_le_add hpeer hmultiple).trans ?_)
  dsimp [P, Q]
  rw [mul_add]

theorem measurableSet_peerLifetimeRing {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (h : ℝ) (i : O.active) :
    MeasurableSet (peerLifetimeRing O h i) := by
  classical
  unfold peerLifetimeRing
  apply MeasurableSet.biUnion (Finset.countable_toSet _)
  intro j _
  exact (measurable_pi_apply (Sum.inl j : O.Coordinate)) measurableSet_Ioc

/-- Integrate a one-step energy estimate under the exact fixed observation
law. Outside the joint clock exceptions it suffices to charge the unique
removal. The estimate also permits negative energy increments. -/
theorem fixedClock_energy_increment_le {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (jump : O.active → ℝ) (Δ : (O.Coordinate → ℝ) → ℝ)
    {h B : ℝ} (hh : 0 ≤ h) (hTime : 0 ≤ D.time) (hStart : D.start ≤ D.time)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t) (hα : 0 ≤ D.alpha)
    (hgrowth : ∀ t ∈ Set.Icc D.time (D.time + h), D.threshold t ≤
      D.threshold D.time * Real.exp ((t - D.time) / 2))
    (hm : ∀ i, MeasurableSet (O.removed h i))
    (hΔ : Integrable Δ O.posterior) (hj : ∀ i, 0 ≤ jump i) (hB : 0 ≤ B)
    (hzero : ∀ᵐ v ∂O.posterior, (∀ i, v ∉ O.removed h i) → Δ v ≤ 0)
    (hsingle : ∀ᵐ v ∂O.posterior, v ∉ conflictingRemoval O h →
      ∀ i, v ∈ O.removed h i → Δ v ≤ jump i)
    (hmultiple : ∀ᵐ v ∂O.posterior, v ∈ conflictingRemoval O h → Δ v ≤ B) :
    (∫ v, Δ v ∂O.posterior) ≤ (2001 * h) * (∑ i, jump i) +
      B * (Fintype.card O.active : ℝ) *
        ((Fintype.card O.alive : ℝ) * ((2001 * h) * h) +
          (Fintype.card O.active : ℝ) * (2001 * h) ^ 2) := by
  classical
  let μ := O.posterior
  let A := conflictingRemoval O h
  let J (i : O.active) := (O.removed h i).indicator (fun _ ↦ jump i)
  let E := A.indicator (fun _ ↦ B)
  have hmA : MeasurableSet A := by
    unfold A conflictingRemoval
    exact (MeasurableSet.iUnion fun i ↦ (hm i).inter (measurableSet_peerLifetimeRing O h i)).union
      (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ (hm i).inter (hm j))
  have hi (i : O.active) : Integrable (J i) μ := (integrable_const _).indicator (hm i)
  have he : Integrable E μ := (integrable_const _).indicator hmA
  have hupper : Δ ≤ᵐ[μ] fun v ↦ (∑ i, J i v) + E v := by
    filter_upwards [hzero, hsingle, hmultiple] with v hv0 hv1 hv2
    have hnonneg (i : O.active) : 0 ≤ J i v := indicator_nonneg (fun _ _ ↦ hj i) v
    by_cases hvA : v ∈ A
    · rw [show E v = B from Set.indicator_of_mem hvA _]
      exact (hv2 hvA).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ hnonneg i))
    · rw [show E v = 0 from Set.indicator_of_notMem hvA _, add_zero]
      by_cases ex : ∃ i, v ∈ O.removed h i
      · obtain ⟨i, hv⟩ := ex
        refine (hv1 hvA i hv).trans ?_
        rw [← show J i v = jump i from Set.indicator_of_mem hv _]
        exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
      · exact (hv0 fun i hv ↦ ex ⟨i, hv⟩).trans (Finset.sum_nonneg fun i _ ↦ hnonneg i)
  have hjs : Integrable (fun v ↦ ∑ i, J i v) μ :=
    integrable_finsetSum _ fun i _ ↦ hi i
  calc
    _ ≤ ∫ v, (∑ i, J i v) + E v ∂μ := integral_mono_ae hΔ (hjs.add he) hupper
    _ = (∑ i, μ.real (O.removed h i) * jump i) + μ.real A * B := by
      rw [integral_add hjs he, integral_finsetSum _ (fun i _ ↦ hi i)]
      simp only [J, E, integral_indicator_const, hm, hmA, smul_eq_mul]
    _ ≤ (∑ i, (2001 * h) * jump i) +
        ((Fintype.card O.active : ℝ) *
          ((Fintype.card O.alive : ℝ) * ((2001 * h) * h) +
            (Fintype.card O.active : ℝ) * (2001 * h) ^ 2)) * B := add_le_add
      (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (O.removal_probability_le i hh hTime hStart hg hα hgrowth) (hj i))
      (mul_le_mul_of_nonneg_right (conflictingRemoval_mass_le O hh hTime hStart hg hα hgrowth) hB)
    _ = _ := by rw [← Finset.mul_sum]; ring

open Network in
/-- The centered four-port estimate supplies the one-removal charge in the
fixed-record drift once an exterior competitor is available. Averaging is
over the three fresh pairings against the same residual clock record. -/
theorem fixedClock_centered_switch_increment_le {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) (u : O.active → Fin 4 → ℝ) (x err : O.active → ℝ)
    (exterior : O.active → Fin 3 → ℝ) (Δ : Fin 3 → (O.Coordinate → ℝ) → ℝ)
    {h B : ℝ} (hh : 0 ≤ h) (hTime : 0 ≤ D.time) (hStart : D.start ≤ D.time)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t) (hα : 0 ≤ D.alpha)
    (hgrowth : ∀ t ∈ Set.Icc D.time (D.time + h), D.threshold t ≤
      D.threshold D.time * Real.exp ((t - D.time) / 2))
    (hm : ∀ i, MeasurableSet (O.removed h i))
    (hΔ : ∀ p, Integrable (Δ p) O.posterior) (herr : ∀ i, 0 ≤ err i) (hB : 0 ≤ B)
    (hbudget : ∀ i, uniformMean (exterior i) ≤
      2 * uniformMean (fun p ↦ centeredStar (switchShift (centered (u i)) p)) +
        err i * centeredStar (centered (u i)))
    (hzero : ∀ᵐ v ∂O.posterior, (∀ i, v ∉ O.removed h i) → ∀ p, Δ p v ≤ 0)
    (hsingle : ∀ᵐ v ∂O.posterior, v ∉ conflictingRemoval O h →
      ∀ i, v ∈ O.removed h i → ∀ p,
        Δ p v ≤ pairedEnergy (fun j ↦ centered (u i) j + switchShift (centered (u i)) p j) p +
          exterior i p - (∑ j, (u i j - x i) ^ 2))
    (hmultiple : ∀ᵐ v ∂O.posterior, v ∈ conflictingRemoval O h → ∀ p, Δ p v ≤ B) :
    (∫ v, uniformMean (fun p ↦ Δ p v) ∂O.posterior) ≤
      (2001 * h) * (∑ i, err i * centeredStar (centered (u i))) +
      B * (Fintype.card O.active : ℝ) *
        ((Fintype.card O.alive : ℝ) * ((2001 * h) * h) +
          (Fintype.card O.active : ℝ) * (2001 * h) ^ 2) := by
  have mean_le {f g : Fin 3 → ℝ} (hle : ∀ p, f p ≤ g p) : uniformMean f ≤ uniformMean g :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ ↦ hle p) (by norm_num)
  have mean_const (c : ℝ) : uniformMean (fun _ ↦ c) = c := by
    simp [uniformMean, nsmul_eq_mul]
  refine fixedClock_energy_increment_le O (fun i ↦ err i * centeredStar (centered (u i)))
    (fun v ↦ uniformMean (fun p ↦ Δ p v)) hh hTime hStart hg hα hgrowth hm ?_ ?_ hB ?_ ?_ ?_
  · exact (integrable_finsetSum Finset.univ (fun p _ ↦ hΔ p)).div_const _
  · exact fun i ↦ mul_nonneg (herr i) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  · filter_upwards [hzero] with v hv hnone
    simpa only [mean_const] using mean_le (hv hnone)
  · filter_upwards [hsingle] with v hv hnot i hi
    have hmean := mean_le (hv hnot i hi)
    have hcenter := centered_switch_drift_of_budget (u i) (x i) (exterior i) (err i) (hbudget i)
    exact (hmean.trans hcenter).trans (sub_le_self _ (by positivity))
  · filter_upwards [hmultiple] with v hv hm
    simpa only [mean_const] using mean_le (hv hm)

/-- The actual removal event, tested on the original joint lifetime and mark
vector at the later time, is measurable. -/
theorem measurableSet_clock_removal {ι : Type*} [Finite ι] (D : ClockTest ι)
    (i : ι) (h : ℝ) (hstart : D.start ≤ D.time + h) (hmono : Monotone D.threshold)
    (hgLater : 0 ≤ D.threshold (D.time + h)) (hα : 0 ≤ D.alpha) :
    MeasurableSet {v : ι ⊕ ι → ℝ | ¬(D.atTime (D.time + h)).active
      (fun j ↦ v (.inl j)) (fun j ↦ v (.inr j)) i} := by
  have hpair : Measurable (fun v : ι ⊕ ι → ℝ ↦
      ((fun j : ι ↦ v (.inl j)), (fun j : ι ↦ v (.inr j)))) :=
    (Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inl j : ι ⊕ ι)).prodMk
      (Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inr j : ι ⊕ ι))
  exact hpair ((D.atTime (D.time + h)).measurableSet_active hstart hmono hgLater hα i).compl

/-- Apply the exact residual-clock removal rate to a genuine measure on the
original clocks restricted to the observed mask. No single revealed vector
has to carry positive probability under its marginal. -/
theorem clock_removal_mask_mass_le {ι : Type*} [Fintype ι] {D : ClockTest ι}
    (O : ClockObservation D) (i : O.active) {h : ℝ}
    (hh : 0 ≤ h) (hTime : 0 ≤ D.time) (hStart : D.start ≤ D.time)
    (hmono : Monotone D.threshold)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t) (hα : 0 ≤ D.alpha)
    (hgrowth : ∀ t ∈ Set.Icc D.time (D.time + h), D.threshold t ≤
      D.threshold D.time * Real.exp ((t - D.time) / 2)) :
    ((clockLaw ι).restrict (D.maskEvent O.alive O.active))
        {v | ¬(D.atTime (D.time + h)).active (fun j ↦ v (.inl j)) (fun j ↦ v (.inr j)) i} ≤
      ENNReal.ofReal (2001 * h) * clockLaw ι (D.maskEvent O.alive O.active) := by
  classical
  let μ := (clockLaw ι).restrict (D.maskEvent O.alive O.active)
  let B : Set (ι ⊕ ι → ℝ) := {v | ¬(D.atTime (D.time + h)).active
    (fun j ↦ v (.inl j)) (fun j ↦ v (.inr j)) i}
  let ν := (μ.map O.split).map Prod.fst
  have hs : D.time ≤ D.time + h := by linarith
  have hgNow := hg D.time ⟨hStart, le_rfl⟩
  have hB : MeasurableSet B :=
    measurableSet_clock_removal D i h (hStart.trans hs) hmono (hgNow.trans (hmono hs)) hα
  have hν : ν Set.univ = clockLaw ι (D.maskEvent O.alive O.active) := by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      Measure.map_apply O.split.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hpoint (y : O.Revealed) :
      O.sectionKernel y (revealSection (O.split.symm ⁻¹' B) y) ≤ ENNReal.ofReal (2001 * h) := by
    by_cases hy : (revealSection O.chartEvent y).Nonempty
    · obtain ⟨z, hz⟩ := hy
      let v := O.split.symm (y, z)
      have hv : v ∈ D.maskEvent O.alive O.active := hz
      let P : ClockObservation D := ⟨fun j ↦ v (.inl j), fun j ↦ v (.inr j), O.alive, O.active,
        fun j ↦ (hv.1 j).symm, fun j ↦ (hv.2 j).symm⟩
      have hsp : O.split v = (y, z) := O.split.apply_symm_apply _
      have hsplit : P.split = O.split := by
        apply MeasurableEquiv.ext
        funext w
        apply Prod.ext
        · funext k
          rfl
        · funext k
          cases k <;> rfl
      have hreveal : P.revealedVector = y := by
        funext k
        have hv := congrFun (congrArg Prod.fst hsp) k
        rcases k with ⟨k, hk⟩
        cases k <;> exact hv
      have hpost : O.sectionKernel y = P.posterior := by
        have hchart : P.chartEvent = O.chartEvent := by
          unfold ClockObservation.chartEvent
          rw [hsplit]
          dsimp only [P]
          rfl
        have hp : O.sectionKernel y = P.sectionKernel y := by
          unfold ClockObservation.sectionKernel
          rw [hchart]
          congr 1
          unfold ClockObservation.prior
          congr 1
          funext k
          cases k <;> rfl
        rw [hp, ← hreveal, P.sectionKernel_revealedVector]
      have hsection : revealSection (O.split.symm ⁻¹' B) y = P.removed h i := by
        ext z'
        have hz' := congrArg P.split.symm (P.split_completed z')
        rw [MeasurableEquiv.symm_apply_apply, hreveal, hsplit] at hz'
        change O.split.symm (y, z') ∈ B ↔ z' ∈ P.removed h i
        exact (Iff.of_eq (congrArg (fun w : ι ⊕ ι → ℝ ↦ w ∈ B) hz'.symm)).trans Iff.rfl
      rw [hpost, hsection]
      have hrate := P.removal_probability_le i hh hTime hStart hg hα hgrowth
      exact (ENNReal.ofReal_toReal (measure_ne_top P.posterior _)).symm.le.trans
        (ENNReal.ofReal_le_ofReal hrate)
    · have hempty : revealSection O.chartEvent y = ∅ := Set.not_nonempty_iff_eq_empty.mp hy
      simp [ClockObservation.sectionKernel, hempty, ProbabilityTheory.cond]
  change μ B ≤ _
  rw [O.sectionKernel_disintegration hStart hmono hgNow hα B hB]
  change (∫⁻ y, O.sectionKernel y (revealSection (O.split.symm ⁻¹' B) y) ∂ν) ≤ _
  exact (lintegral_mono hpoint).trans_eq (by rw [lintegral_const, hν])

/-- An actual sampled center active at the initial deterministic time has
failed its test at the later time. -/
@[expose] def anyClockRemoval {ι : Type*} (D : ClockTest ι) (h : ℝ) : Set (ι ⊕ ι → ℝ) :=
  {v | ∃ i, D.active (fun j ↦ v (.inl j)) (fun j ↦ v (.inr j)) i ∧
    ¬(D.atTime (D.time + h)).active (fun j ↦ v (.inl j)) (fun j ↦ v (.inr j)) i}

theorem measurableSet_anyClockRemoval {ι : Type*} [Finite ι] (D : ClockTest ι)
    {h : ℝ} (hh : 0 ≤ h) (hstart : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    MeasurableSet (anyClockRemoval D h) := by
  have hs : D.time ≤ D.time + h := by linarith
  unfold anyClockRemoval
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  have hfirst := (measurableSet_clock_removal D i 0 (by simpa using hstart)
    hmono (by simpa using hg) hα).compl
  have hlater := measurableSet_clock_removal D i h (hstart.trans hs) hmono (hg.trans (hmono hs)) hα
  have hfirst' : MeasurableSet {v : ι ⊕ ι → ℝ | D.active
      (fun j ↦ v (.inl j)) (fun j ↦ v (.inr j)) i} := by
    simpa [ClockTest.atTime, Set.compl_ofPred, not_not] using hfirst
  exact hfirst'.inter hlater

/-- Summing the chartwise removal intensity over the actual random mask gives
a linear bound under the original finite exponential product law. -/
theorem anyClockRemoval_mass_le {ι : Type*} [Fintype ι] (D : ClockTest ι) {h : ℝ}
    (hh : 0 ≤ h) (hTime : 0 ≤ D.time) (hStart : D.start ≤ D.time)
    (hmono : Monotone D.threshold)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t) (hα : 0 ≤ D.alpha)
    (hgrowth : ∀ t ∈ Set.Icc D.time (D.time + h), D.threshold t ≤
      D.threshold D.time * Real.exp ((t - D.time) / 2)) :
    clockLaw ι (anyClockRemoval D h) ≤ (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (2001 * h) := by
  classical
  let μ := clockLaw ι
  let B := anyClockRemoval D h
  let C (m : Finset ι × Finset ι) := D.maskEvent m.1 m.2
  let scale := ENNReal.ofReal (2001 * h)
  have hgNow := hg D.time ⟨hStart, le_rfl⟩
  have hs : D.time ≤ D.time + h := by linarith
  have hB : MeasurableSet B := measurableSet_anyClockRemoval D hh hStart hmono hgNow hα
  have hbranch (m : Finset ι × Finset ι) :
      (μ.restrict (C m)) B ≤ ((Fintype.card ι : ℝ≥0∞) * scale) * μ (C m) := by
    by_cases hm : (C m).Nonempty
    · obtain ⟨w, hw⟩ := hm
      let O : ClockObservation D := ⟨fun j ↦ w (.inl j), fun j ↦ w (.inr j), m.1, m.2,
        fun j ↦ (hw.1 j).symm, fun j ↦ (hw.2 j).symm⟩
      let L (i : O.active) : Set (ι ⊕ ι → ℝ) :=
        {v | ¬(D.atTime (D.time + h)).active (fun j ↦ v (.inl j)) (fun j ↦ v (.inr j)) i}
      have hL (i : O.active) : MeasurableSet (L i) :=
        measurableSet_clock_removal D i h (hStart.trans hs) hmono (hgNow.trans (hmono hs)) hα
      have hsub : B ∩ C m ⊆ (⋃ i, L i) ∩ C m := by
        rintro v ⟨⟨i, hi, hl⟩, hv⟩
        exact ⟨Set.mem_iUnion.mpr ⟨⟨i, (hv.2 i).mp hi⟩, hl⟩, hv⟩
      calc
        _ ≤ (μ.restrict (C m)) (⋃ i, L i) := by
          rw [Measure.restrict_apply hB, Measure.restrict_apply (MeasurableSet.iUnion hL)]
          exact measure_mono hsub
        _ ≤ ∑ i, (μ.restrict (C m)) (L i) := by
          simpa only [tsum_fintype] using
            (measure_iUnion_le (μ := μ.restrict (C m)) L)
        _ ≤ ∑ _i : O.active, scale * μ (C m) := Finset.sum_le_sum fun i _ ↦
          clock_removal_mask_mass_le O i hh hTime hStart hmono hg hα hgrowth
        _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
          have hc : (Fintype.card O.active : ℝ≥0∞) ≤ (Fintype.card ι : ℝ≥0∞) := by
            exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective
          gcongr
    · simp [Set.not_nonempty_iff_eq_empty.mp hm]
  calc
    _ = ∑ m, (μ.restrict (C m)) B := D.sum_mask_laws hStart hmono hgNow hα B hB
    _ ≤ ∑ m, ((Fintype.card ι : ℝ≥0∞) * scale) * μ (C m) :=
      Finset.sum_le_sum fun m _ ↦ hbranch m
    _ = _ := by
      have hsum := D.sum_mask_laws hStart hmono hgNow hα Set.univ MeasurableSet.univ
      simp only [measure_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hsum
      rw [← Finset.mul_sum, ← hsum, mul_one]

/-- For a monotone threshold, the sampled active mask can only shrink.
Thus any change of that mask is exactly a removal in the sense used by
the unconditional time-step bound. -/
theorem anyClockRemoval_eq_mask_change {ι : Type*} [Fintype ι] (D : ClockTest ι)
    {h : ℝ} (hh : 0 ≤ h) (hmono : Monotone D.threshold) (hα : 0 ≤ D.alpha) :
    anyClockRemoval D h =
      {v | ((D.atTime (D.time + h)).observe v).active ≠ (D.observe v).active} := by
  classical
  ext v
  let later := D.atTime (D.time + h)
  change (∃ i, D.active (fun j ↦ v (.inl j)) (fun j ↦ v (.inr j)) i ∧
      ¬later.active (fun j ↦ v (.inl j)) (fun j ↦ v (.inr j)) i) ↔
    (later.observe v).active ≠ (D.observe v).active
  have hs : D.time ≤ D.time + h := by linarith
  have hsub : (later.observe v).active ⊆ (D.observe v).active := by
    intro i hi
    have h := ((later.observe v).active_iff i).mp hi
    obtain ⟨hel, x, hx, hn, hr⟩ := h
    apply ((D.observe v).active_iff i).mpr
    refine ⟨eligible_of_eligible_later _ _ _ _ _ hs hel, x, hx, hn, fun hold ↦ hr ?_⟩
    apply hold.mono Set.Subset.rfl
    intro trace ht e he f hf a ha b hb
    exact (ht e he f hf a ha b hb).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hmono hs) (Real.exp_pos _).le) hα)
  constructor
  · rintro ⟨i, hi, hno⟩ he
    exact hno (((later.observe v).active_iff i).mp (he ▸ ((D.observe v).active_iff i).mpr hi))
  · intro hne
    by_contra! h
    apply hne (Finset.Subset.antisymm hsub ?_)
    exact fun i hi ↦ ((later.observe v).active_iff i).mpr
      (h i (((D.observe v).active_iff i).mp hi))

/-- The finite exposure law, including the iid physical filling and the
conditional nominations, has the same uniform (O(h)) removal bound.
The exact conditional clock product is used on each physical and
nomination fiber. -/
theorem finiteExposureLaw_anyClockRemoval_le {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (D : ClockTest ι) {h : ℝ} (hh : 0 ≤ h) (hTime : 0 ≤ D.time) (hStart : D.start ≤ D.time)
    (hmono : Monotone D.threshold)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t) (hα : 0 ≤ D.alpha)
    (hgrowth : ∀ t ∈ Set.Icc D.time (D.time + h), D.threshold t ≤
      D.threshold D.time * Real.exp ((t - D.time) / 2)) :
    finiteExposureLaw sites exterior tile q hq c hcap
        {a | a.2.2 ∈ anyClockRemoval {D with field := fill sites exterior a.1, nomination := a.2.1} h} ≤
      (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (2001 * h) := by
  classical
  let W := (sites → Pairing) × (ι → Option Vertex)
  let test (a : W) : ClockTest ι :=
    {D with field := fill sites exterior a.1, nomination := a.2}
  let E : Set (W × (ι ⊕ ι → ℝ)) := {a | a.2 ∈ anyClockRemoval (test a.1) h}
  have hE : MeasurableSet E := by
    have he : E = ⋃ a : W, ({a} ×ˢ anyClockRemoval (test a) h) := by
      ext p
      constructor
      · intro hp
        exact Set.mem_iUnion.mpr ⟨p.1, rfl, hp⟩
      · intro hp
        obtain ⟨a, ha, ht⟩ := Set.mem_iUnion.mp hp
        change p.2 ∈ anyClockRemoval (test p.1) h
        rw [Set.mem_singleton_iff.mp ha]
        exact ht
    rw [he]
    exact MeasurableSet.iUnion fun a ↦ (measurableSet_singleton a).prod
      (measurableSet_anyClockRemoval (test a) hh hStart hmono (hg _ ⟨hStart, le_rfl⟩) hα)
  change finiteExposureLaw sites exterior tile q hq c hcap
    (MeasurableEquiv.prodAssoc.symm ⁻¹' E) ≤ _
  rw [← Measure.map_apply MeasurableEquiv.prodAssoc.symm.measurable hE,
    finiteExposureLaw_clock_first, Measure.prod_apply hE]
  have hsection (a : W) : Prod.mk a ⁻¹' E = anyClockRemoval (test a) h := rfl
  simp_rw [hsection]
  exact (lintegral_mono fun a ↦ anyClockRemoval_mass_le (test a) hh hTime hStart hmono hg hα hgrowth).trans_eq
    (by rw [lintegral_const, measure_univ, mul_one])

end FixedClockStep

section InsertionDensity

open Exposure ProbabilityTheory

/-- The clock translation used in a small circuit insertion has an exact
Radon–Nikodym factor on the allowed translated clocks. -/
theorem map_add_expMeasure_eq_restrict {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    Measure.map (fun z ↦ z + c) (expMeasure r) =
      ENNReal.ofReal (Real.exp (r * c)) • (expMeasure r).restrict (Set.Ioi c) := by
  let μ := expMeasure r
  let ν := μ.map (fun z ↦ z + c)
  let w := ENNReal.ofReal (Real.exp (r * c))
  let η := w • μ.restrict (Set.Ioi c)
  have hmap : Measurable (fun z : ℝ ↦ z + c) := measurable_id.add_const c
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hr
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.map (fun z ↦ z + c)))
  let _ : IsFiniteMeasure η := (μ.restrict (Set.Ioi c)).smul_finite ENNReal.ofReal_ne_top
  change ν = η
  have htail (t : ℝ) : μ.real (Set.Ioi t) = Real.exp (-(r * max 0 t)) := by
    by_cases ht : 0 ≤ t
    · simpa only [max_eq_right ht] using expMeasure_tail hr ht
    · have hz : μ.real (Set.Ioi 0) = 1 := by simpa using expMeasure_tail hr le_rfl
      rw [max_eq_left (le_of_not_ge ht), mul_zero, neg_zero, Real.exp_zero]
      apply le_antisymm
      · exact measureReal_le_one
      · rw [← hz]
        exact measureReal_mono (Set.Ioi_subset_Ioi (le_of_not_ge ht))
  have hν (t : ℝ) : ν.real (Set.Ioi t) = Real.exp (-(r * max 0 (t - c))) := by
    have he : (fun z : ℝ ↦ z + c) ⁻¹' Set.Ioi t = Set.Ioi (t - c) := by
      ext z
      exact sub_lt_iff_lt_add.symm
    rw [Measure.real, Measure.map_apply hmap measurableSet_Ioi, he]
    exact htail _
  have hη (t : ℝ) : η.real (Set.Ioi t) = Real.exp (-(r * max 0 (t - c))) := by
    have he : Set.Ioi t ∩ Set.Ioi c = Set.Ioi (max t c) := by
      ext z
      exact max_lt_iff.symm
    rw [Measure.real, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioi, he,
      smul_eq_mul, ENNReal.toReal_mul]
    rw [show w.toReal = Real.exp (r * c) from ENNReal.toReal_ofReal (Real.exp_pos _).le]
    change Real.exp (r * c) * μ.real (Set.Ioi (max t c)) = _
    rw [htail, max_eq_right (hc.trans (le_max_right t c)), ← Real.exp_add]
    congr 1
    by_cases ht : t ≤ c
    · rw [max_eq_right ht, max_eq_left (sub_nonpos.mpr ht)]
      ring
    · have ht' := (le_of_not_ge ht)
      rw [max_eq_left ht', max_eq_right (sub_nonneg.mpr ht')]
      ring
  have huniv : η.real Set.univ = 1 := by
    rw [Measure.real, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, smul_eq_mul, ENNReal.toReal_mul,
      show w.toReal = Real.exp (r * c) from ENNReal.toReal_ofReal (Real.exp_pos _).le]
    change Real.exp (r * c) * μ.real (Set.Ioi c) = _
    rw [htail, max_eq_right hc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  apply Measure.ext_of_Iic
  intro t
  have he : ν.real (Set.Iic t) = η.real (Set.Iic t) := by
    rw [← Set.compl_Ioi, measureReal_compl measurableSet_Ioi,
      measureReal_compl measurableSet_Ioi, probReal_univ, huniv, hν, hη]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

private theorem insertionClockFactor :
    ENNReal.ofReal (Real.exp (4000 * Real.log 32)) = (32 : ℝ≥0∞) ^ (4000 : ℕ) := by
  rw [show (4000 : ℝ) * Real.log 32 = Real.log (32 ^ (4000 : ℕ)) by
    rw [Real.log_pow, Nat.cast_ofNat], Real.exp_log (by positivity), ENNReal.ofReal_pow (by norm_num)]
  norm_num

open Classical in
/-- Only the nominated center's auxiliary coordinate changes. The density
identity is on the entire finite joint clock law, so measurable restrictions
can involve other coordinates as well. -/
theorem insertion_clockLaw_shift_eq {ι : Type*} [Fintype ι] (i : ι) :
    Measure.map (fun v : ι ⊕ ι → ℝ ↦ fun j ↦
      if j = Sum.inr i then v j + Real.log 32 else v j) (clockLaw ι) =
      (32 : ℝ≥0∞) ^ (4000 : ℕ) • (clockLaw ι).restrict
        {v | Real.log 32 < v (.inr i)} := by
  classical
  let μ (j : ι ⊕ ι) := expMeasure (exposureClockRate j)
  let c := Real.log 32
  let k : ι ⊕ ι := .inr i
  let f (j : ι ⊕ ι) (z : ℝ) := if j = k then z + c else z
  let w : ℝ≥0∞ := 32 ^ (4000 : ℕ)
  let I : Set (ι ⊕ ι → ℝ) := {v | c < v k}
  have hf (j : ι ⊕ ι) : Measurable (f j) := by
    by_cases h : j = k
    · simpa [f, h] using (measurable_id.add_const c : Measurable (fun z : ℝ ↦ z + c))
    · simpa [f, h] using (show Measurable (fun z : ℝ ↦ z) from measurable_id)
  let _ (j : ι ⊕ ι) : IsProbabilityMeasure (μ j) :=
    isProbabilityMeasure_expMeasure (by cases j <;> norm_num [exposureClockRate])
  have hk : (μ k).map (f k) = w • (μ k).restrict (Set.Ioi c) := by
    simpa [f, μ, k, exposureClockRate, c, w, insertionClockFactor] using
      map_add_expMeasure_eq_restrict (r := 4000) (c := Real.log 32) (by norm_num)
        (Real.log_nonneg (by norm_num))
  have hj (j : ι ⊕ ι) (hne : j ≠ k) : (μ j).map (f j) = μ j := by
    simp [f, hne]
  change (Measure.pi μ).map (fun v j ↦ f j (v j)) = w • (Measure.pi μ).restrict I
  rw [Measure.pi_map_pi (fun j ↦ (hf j).aemeasurable)]
  refine Measure.pi_eq fun s hs ↦ ?_
  let t (j : ι ⊕ ι) := if j = k then s j ∩ Set.Ioi c else s j
  have hI : Set.univ.pi s ∩ I = Set.univ.pi t := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_univ_pi]
    constructor
    · intro ⟨hvs, hv⟩ j
      by_cases h : j = k
      · subst j
        simpa only [t, ite_eq_left rfl] using (show v k ∈ s k ∩ Set.Ioi c from ⟨hvs k, hv⟩)
      · simpa [t, h] using hvs j
    · intro hv
      refine ⟨fun j ↦ ?_, ?_⟩
      · by_cases h : j = k
        · subst j
          exact (show v k ∈ s k ∩ Set.Ioi c by simpa [t] using hv k).1
        · simpa [t, h] using hv j
      · exact (show v k ∈ s k ∩ Set.Ioi c by simpa [t] using hv k).2
  rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs),
    hI, Measure.pi_pi, smul_eq_mul,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase (f := fun j ↦ ((μ j).map (f j)) (s j)) _ (Finset.mem_univ k),
    hk, Measure.smul_apply, Measure.restrict_apply (hs k), smul_eq_mul]
  rw [mul_assoc, show t k = s k ∩ Set.Ioi c from ite_eq_left rfl]
  congr 2
  apply Finset.prod_congr rfl
  intro j hjk
  have hne := Finset.ne_of_mem_erase hjk
  rw [hj j hne, show t j = s j from ite_eq_right hne]

open Classical in
theorem insertion_clockLaw_shift_le {ι : Type*} [Fintype ι] (i : ι) :
    Measure.map (fun v : ι ⊕ ι → ℝ ↦ fun j ↦
      if j = Sum.inr i then v j + Real.log 32 else v j) (clockLaw ι) ≤
      (32 : ℝ≥0∞) ^ (4000 : ℕ) • clockLaw ι := by
  classical
  rw [insertion_clockLaw_shift_eq i]
  intro s
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul' le_rfl (Measure.restrict_le_self s)

/-- For an insertion outside the nomination tiles, a restored nomination at
one cleared center costs at most two after summation. Each restored value
uses the same physical switch and the same clock record. -/
theorem insertion_restored_nomination_mass_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : NominationRecord ι) (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (i : ι) (old new : Config) (w : Vertex) (hw : w ∈ D.exterior)
    (hagree : ∀ x, x ≠ w → old x = new x) (restored : Finset (Option Vertex))
    (hsub : restored ⊆ insert none ((D.tile i).sites.image some))
    (hold : (∑ x ∈ (D.tile i).sites, (D.tile i).siteMass q c old x) ≤ 1)
    (hnew : (∑ x ∈ (D.tile i).sites, (D.tile i).siteMass q c new x) ≤ 1 / 2) :
    (∑ a ∈ restored, ({D with nominated := Function.update D.nominated i a} :
        NominationRecord ι).mass q c old) ≤
      (2 * finiteEnergy q) *
        ({D with nominated := Function.update D.nominated i none} : NominationRecord ι).mass
          q c new := by
  classical
  let phys (ω : Config) := ∏ x ∈ D.exterior, pairingWeight q (ω x)
  let unchanged := ∏ j ∈ Finset.univ.erase i, (D.tile j).jointMass q c new (D.nominated j)
  let cleared := ∏ x ∈ (D.tile i).sites, pairingWeight q (new x)
  have htiles (j : ι) (x : Vertex) (hx : x ∈ (D.tile j).sites) : old x = new x :=
    hagree x (fun he ↦ Finset.disjoint_left.mp (D.exterior_disjoint j) (he.symm ▸ hw) hx)
  have hphys : phys old ≤ finiteEnergy q * phys new := by
    change (∏ x ∈ D.exterior, pairingWeight q (old x)) ≤
      finiteEnergy q * ∏ x ∈ D.exterior, pairingWeight q (new x)
    have h := patternCylinder_le_finiteEnergy q hq D.exterior {w} old new
      (fun x hx ↦ hagree x (by simpa using hx)) (Finset.singleton_subset_iff.mpr hw)
    simpa only [iidLaw_patternCylinder, Finset.card_singleton, pow_one] using h
  have hsplit (ω : Config) (a : Option Vertex)
      (ht : ∀ j x, x ∈ (D.tile j).sites → ω x = new x) :
      ({D with nominated := Function.update D.nominated i a} : NominationRecord ι).mass
        q c ω = ((phys ω * unchanged) * cleared) * (D.tile i).mass q c ω a := by
    unfold NominationRecord.mass
    change phys ω * (∏ j, (D.tile j).jointMass q c ω (Function.update D.nominated i a j)) = _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self,
      NominationTile.jointMass]
    have hother :
        (∏ j ∈ Finset.univ.erase i,
          (D.tile j).jointMass q c ω (Function.update D.nominated i a j)) = unchanged := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      exact (D.tile j).jointMass_congr q c (D.nominated j) (ht j)
    rw [hother, show (∏ x ∈ (D.tile i).sites, pairingWeight q (ω x)) = cleared from
      Finset.prod_congr rfl fun x hx ↦ congrArg (pairingWeight q) (ht i x hx)]
    ac_rfl
  simp_rw [hsplit old _ htiles]
  rw [← Finset.mul_sum, hsplit new none (fun _ _ _ ↦ rfl)]
  calc
    _ ≤ ((finiteEnergy q * phys new * unchanged) * cleared) *
        (2 * (D.tile i).mass q c new none) := mul_le_mul'
      (mul_le_mul' (mul_le_mul' hphys le_rfl) le_rfl)
      ((D.tile i).restoredMass_le q c old new restored hsub hold hnew)
    _ = _ := by ac_rfl

open Classical in
/-- The small-circuit insertion changes the physical pairing and translates
one auxiliary clock, while leaving every nomination in place. This compares
the finite record measures on all clock events. -/
theorem insertion_shifted_record_measure_le {ι : Type*} [Fintype ι]
    (D : NominationRecord ι) (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (i : ι) (old new : Config) (w : Vertex) (hw : w ∈ D.exterior)
    (hagree : ∀ x, x ≠ w → old x = new x) :
    Measure.map (fun v : ι ⊕ ι → ℝ ↦ fun j ↦
      if j = Sum.inr i then v j + Real.log 32 else v j) (D.mass q c old • clockLaw ι) ≤
      (finiteEnergy q * (32 : ℝ≥0∞) ^ (4000 : ℕ)) • (D.mass q c new • clockLaw ι) := by
  have htiles (j : ι) (x : Vertex) (hx : x ∈ (D.tile j).sites) : old x = new x :=
    hagree x (fun he ↦ Finset.disjoint_left.mp (D.exterior_disjoint j) (he.symm ▸ hw) hx)
  have hphys : (∏ x ∈ D.exterior, pairingWeight q (old x)) ≤
      finiteEnergy q * (∏ x ∈ D.exterior, pairingWeight q (new x)) := by
    have h := patternCylinder_le_finiteEnergy q hq D.exterior {w} old new
      (fun x hx ↦ hagree x (by simpa using hx)) (Finset.singleton_subset_iff.mpr hw)
    simpa only [iidLaw_patternCylinder, Finset.card_singleton, pow_one] using h
  have hnom :
      (∏ j, (D.tile j).jointMass q c old (D.nominated j)) =
        ∏ j, (D.tile j).jointMass q c new (D.nominated j) :=
    Finset.prod_congr rfl fun j _ ↦ (D.tile j).jointMass_congr q c (D.nominated j) (htiles j)
  have hmass : D.mass q c old ≤ finiteEnergy q * D.mass q c new := by
    rw [NominationRecord.mass, NominationRecord.mass, hnom, ← mul_assoc]
    exact mul_le_mul' hphys le_rfl
  have hmeas : Measurable (fun v : ι ⊕ ι → ℝ ↦ fun j ↦
      if j = Sum.inr i then v j + Real.log 32 else v j) := by
    apply Measurable.of_eval
    intro j
    split_ifs
    · exact (measurable_pi_apply j).add_const _
    · exact measurable_pi_apply j
  rw [Measure.map_smul] <;> try exact hmeas.aemeasurable
  intro s
  simp only [Measure.smul_apply, smul_eq_mul]
  have hclock := insertion_clockLaw_shift_le i s
  simp only [Measure.smul_apply, smul_eq_mul] at hclock
  calc
    _ ≤ (finiteEnergy q * D.mass q c new) * ((32 : ℝ≥0∞) ^ (4000 : ℕ) * clockLaw ι s) :=
      mul_le_mul' hmass hclock
    _ = _ := by ac_rfl

/-- Translate only the auxiliary clock of the selected center. -/
@[expose] noncomputable def insertionClockShift {ι : Type*} (i : ι) (v : ι ⊕ ι → ℝ) (j : ι ⊕ ι) : ℝ := by
  classical
  exact if j = Sum.inr i then v j + Real.log 32 else v j

theorem measurable_insertionClockShift {ι : Type*} (i : ι) :
    Measurable (insertionClockShift i) := by
  classical
  apply Measurable.of_eval
  intro j
  unfold insertionClockShift
  split_ifs
  · exact (measurable_pi_apply j).add_const _
  · exact measurable_pi_apply j

/-- The translated branches compare to a single completed record measure.
Their restrictions lie in disjoint measurable output fibers determined by
the recovered center. The bound has no factor for the number of centers. -/
theorem insertion_shifted_records_sum_le {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι]
    (D : NominationRecord ι) (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (old : ι → Config) (new : Config) (w : ι → Vertex)
    (hw : ∀ i, w i ∈ D.exterior)
    (hagree : ∀ i x, x ≠ w i → old i x = new x)
    (source : ι → Set (ι ⊕ ι → ℝ)) (recover : (ι ⊕ ι → ℝ) → ι)
    (hm : Measurable recover)
    (hrecovers : ∀ i, source i ⊆ insertionClockShift i ⁻¹' (recover ⁻¹' {i})) :
    Measure.sum (fun i ↦ ((D.mass q c (old i) • clockLaw ι).restrict (source i)).map
      (insertionClockShift i)) ≤
        (finiteEnergy q * (32 : ℝ≥0∞) ^ (4000 : ℕ)) • (D.mass q c new • clockLaw ι) := by
  let μ : Measure (ι ⊕ ι → ℝ) :=
    (finiteEnergy q * (32 : ℝ≥0∞) ^ (4000 : ℕ)) • (D.mass q c new • clockLaw ι)
  let U (i : ι) := recover ⁻¹' {i}
  have hU (i : ι) : MeasurableSet (U i) := hm (measurableSet_singleton i)
  have hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)) := by
    intro i j hne
    refine Set.disjoint_left.mpr fun v hi hj ↦ hne ?_
    exact (Set.mem_singleton_iff.mp hi).symm.trans (Set.mem_singleton_iff.mp hj)
  have hcover : (⋃ i, U i) = Set.univ := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨recover v, rfl⟩
  have hpart : Measure.sum (fun i ↦ μ.restrict (U i)) = μ := by
    rw [← Measure.restrict_iUnion hdisj hU, hcover, Measure.restrict_univ]
  have hbranch (i : ι) :
      ((D.mass q c (old i) • clockLaw ι).restrict (source i)).map (insertionClockShift i) ≤
        μ.restrict (U i) := by
    calc
      _ ≤ ((D.mass q c (old i) • clockLaw ι).restrict (insertionClockShift i ⁻¹' U i)).map
          (insertionClockShift i) :=
        Measure.map_mono (Measure.restrict_mono_set _ (hrecovers i)) (measurable_insertionClockShift i)
      _ = ((D.mass q c (old i) • clockLaw ι).map (insertionClockShift i)).restrict (U i) :=
        (Measure.restrict_map (measurable_insertionClockShift i) (hU i)).symm
      _ ≤ _ := Measure.restrict_mono_measure
        (insertion_shifted_record_measure_le D q hq c i (old i) new (w i) (hw i) (hagree i)) _
  change _ ≤ μ
  rw [← hpart]
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  simp only [Measure.sum_apply _ hs]
  exact ENNReal.tsum_le_tsum fun i ↦ hbranch i s

/-- Recover the translated center by locating the active nomination on the
decoded old circuit. The fallback is used only when the candidate set is empty. -/
noncomputable def shiftCenterFromCircuit {ι : Type*} (nomination : ι → Option Vertex)
    (circuit : Finset Vertex) (fallback : ι) (active : Finset ι) : ι := by
  classical
  let found := active.filter fun i ↦ ∃ x ∈ circuit, nomination i = some x
  exact if h : found.Nonempty then h.choose else fallback

theorem shiftCenterFromCircuit_of_unique {ι : Type*} (nomination : ι → Option Vertex)
    (circuit : Finset Vertex) (fallback : ι) (active : Finset ι) (i : ι)
    (hi : i ∈ active) (hsite : ∃ x ∈ circuit, nomination i = some x)
    (hunique : ∀ j ∈ active, (∃ x ∈ circuit, nomination j = some x) → j = i) :
    shiftCenterFromCircuit nomination circuit fallback active = i := by
  classical
  unfold shiftCenterFromCircuit
  have h : (active.filter fun j ↦ ∃ x ∈ circuit, nomination j = some x).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨hi, hsite⟩⟩
  rw [dite_eq_left h]
  exact hunique _ (Finset.mem_filter.mp h.choose_spec).1 (Finset.mem_filter.mp h.choose_spec).2

/-- For a completed trace with a recovered circuit, the small-circuit
translation is partitioned by its unique active nomination. Measurability
comes from the finite active mask on the completed record. -/
theorem insertion_shifted_records_sum_le_of_circuit {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    (D : NominationRecord ι) (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (old : ι → Config) (new : Config) (w : ι → Vertex)
    (hw : ∀ i, w i ∈ D.exterior)
    (hagree : ∀ i x, x ≠ w i → old i x = new x)
    (source : ι → Set (ι ⊕ ι → ℝ)) (active : (ι ⊕ ι → ℝ) → Finset ι)
    (hm : Measurable active) (circuit : Finset Vertex) (fallback : ι)
    (hunique : ∀ i v, v ∈ source i →
      let mask := active (insertionClockShift i v)
      i ∈ mask ∧ (∃ x ∈ circuit, D.nominated i = some x) ∧
        ∀ j ∈ mask, (∃ x ∈ circuit, D.nominated j = some x) → j = i) :
    Measure.sum (fun i ↦ ((D.mass q c (old i) • clockLaw ι).restrict (source i)).map
      (insertionClockShift i)) ≤
        (finiteEnergy q * (32 : ℝ≥0∞) ^ (4000 : ℕ)) • (D.mass q c new • clockLaw ι) := by
  let recover := shiftCenterFromCircuit D.nominated circuit fallback ∘ active
  refine insertion_shifted_records_sum_le D q hq c old new w hw hagree source recover
    ((measurable_of_countable _).comp hm) ?_
  intro i v hv
  obtain ⟨hi, hsite, huniq⟩ := hunique i v hv
  change recover (insertionClockShift i v) = i
  exact shiftCenterFromCircuit_of_unique _ _ _ _ i hi hsite huniq

/-- A physical switch outside the tested return ball preserves the exact
activity decision for a fixed nomination and fixed clocks. -/
theorem active_switch_iff_outside_return_ball {ι : Type*} (D : ClockTest ι)
    (lifetime mark : ι → ℝ) (i : ι) (x w : Vertex) (p : Pairing)
    (hnom : D.nomination i = some x)
    (hfar : D.alpha * (D.threshold D.time * Real.exp (-mark i)) < dist x.toPoint w.toPoint) :
    ({D with field := Surgery.switch D.field w p} : ClockTest ι).active lifetime mark i ↔
      D.active lifetime mark i := by
  let R := D.alpha * (D.threshold D.time * Real.exp (-mark i))
  have hret : ReturnWithin (Surgery.switch D.field w p) x D.inside (diameterAtMost R) ↔
      ReturnWithin D.field x D.inside (diameterAtMost R) := by
    rw [shortReturn_iff_in_ball (Surgery.switch D.field w p) x D.inside R,
      shortReturn_iff_in_ball D.field x D.inside R]
    apply ReturnWithin.congr
    intro y hy _
    exact Surgery.switch_eq_of_ne _ _ _ _ (fun e ↦ hfar.not_ge (e ▸ hy.2))
  change (_ ∧ (∃ y ∈ D.inside, D.nomination i = some y ∧
    ¬ ReturnWithin (Surgery.switch D.field w p) y D.inside (diameterAtMost R))) ↔
    (_ ∧ (∃ y ∈ D.inside, D.nomination i = some y ∧
      ¬ ReturnWithin D.field y D.inside (diameterAtMost R)))
  simp only [hnom, Option.some.injEq]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨y, hy, rfl, hr⟩
    exact ⟨x, hy, rfl, fun h ↦ hr (hret.mpr h)⟩
  · rintro ⟨y, hy, rfl, hr⟩
    exact ⟨x, hy, rfl, fun h ↦ hr (hret.mp h)⟩

/-- In the small-circuit branch the prescribed auxiliary translation
preserves the active nominee whose old return threshold was below twice
the circuit scale. The shift shrinks its return test by exactly 32. -/
theorem smallInsertion_active_after_shift {ι : Type*} [DecidableEq ι] (D : ClockTest ι)
    (lifetime mark : ι → ℝ) (i : ι) (x w : Vertex) (p : Pairing) (diam : ℝ)
    (hnom : D.nomination i = some x)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t)
    (hgNow : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (hold : D.active lifetime mark i)
    (hthreshold : D.alpha * (D.threshold D.time * Real.exp (-mark i)) < 2 * diam)
    (hdiam : 0 < diam) (hfar : diam / 4 ≤ dist x.toPoint w.toPoint) :
    ({D with field := Surgery.switch D.field w p} : ClockTest ι).active lifetime
      (Function.update mark i (mark i + Real.log 32)) i := by
  let raised := Function.update mark i (mark i + Real.log 32)
  have hraised : raised i = mark i + Real.log 32 := Function.update_self _ _ _
  have hnewRadius :
      D.alpha * (D.threshold D.time * Real.exp (-raised i)) =
        (D.alpha * (D.threshold D.time * Real.exp (-mark i))) / 32 := by
    rw [hraised, neg_add, Real.exp_add, Real.exp_neg (Real.log 32),
      Real.exp_log (by norm_num : (0 : ℝ) < 32)]
    ring
  apply (active_switch_iff_outside_return_ball D lifetime raised i x w p hnom ?_).mpr
  · have hconst : D.active lifetime (fun _ ↦ mark i) i :=
      (D.active_congr_history (fun _ _ _ ↦ Iff.rfl) rfl).mp hold
    have hmono := D.active_mono_mark lifetime i
      (show mark i ≤ mark i + Real.log 32 by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 32 by norm_num)])
      hg hgNow hα hconst
    exact (D.active_congr_history (fun _ _ _ ↦ Iff.rfl) hraised.symm).mp hmono
  · rw [hnewRadius]
    exact (show (D.alpha * (D.threshold D.time * Real.exp (-mark i))) / 32 < diam / 4 by
      linarith).trans_le hfar

end InsertionDensity

section InsertionInverse

open Surgery

/-- With the trace already oriented from its left window, the mark can be
either a given incoming dart or the first hit of the chosen depth. Read
the last surviving positive-time arrival before that mark. -/
def insertionBase (test : Arrival → Bool) (arrivals : List Arrival) : Option Arrival :=
  (arrivals.find? test).bind fun mark ↦ recoverBase (eraseFrom Arrival.site [] arrivals) mark.time

/-- Any mark selected inside the inserted excursion identifies the original
switch location. The mark test must miss the prefix and succeed somewhere
inside the excursion. -/
theorem insertionBase_eq_of_excursion {test : Arrival → Bool}
    {before interior later older : List Arrival} {base close : Arrival}
    (hprefix : eraseFrom Arrival.site [] before = base :: older)
    (hmiss : ∀ a ∈ before, ¬test a) (hmark : ∃ a ∈ interior, test a)
    (hclose : close.site = base.site)
    (hinterior : ∀ a ∈ interior, a.site ∉ (base :: older).map Arrival.site)
    (hlater : ∀ a ∈ later, a.site ∉ (base :: older).map Arrival.site)
    (hpositive : 0 < base.time)
    (hafter : ∀ a ∈ interior, base.time < a.time)
    (hbefore : ∀ a ∈ interior, ∀ b ∈ later, a.time ≤ b.time) :
    insertionBase test (before ++ interior ++ [close] ++ later) = some base := by
  have hp : before.find? test = none := List.find?_eq_none.mpr hmiss
  cases hm : interior.find? test with
  | none =>
    obtain ⟨a, ha, ht⟩ := hmark
    exact False.elim (List.find?_eq_none.mp hm a ha ht)
  | some a =>
    have ha := List.mem_of_find?_eq_some hm
    rw [insertionBase]
    simp only [List.find?_append, hp, hm, Option.none_or, Option.some_or, Option.bind_some]
    rw [show before ++ interior ++ [close] ++ later = before ++ (interior ++ [close] ++ later) by
      simp only [List.append_assoc],
      eraseFrom_append, hprefix]
    exact recoverBase_after_excursion hclose hinterior hlater ⟨hpositive, hafter a ha⟩
      (hbefore a ha)

/-- Decode on the actual finite terminal trace. For each fixed oriented trace
and mark test, only the two alternative old states at the recovered site
need to be tried. -/
noncomputable def insertionCandidates {inside : Finset Vertex} (start : CutStub inside)
    (output : Config) (test : Arrival → Bool) : Finset Config := by
  classical
  exact match insertionBase test (indexedArrivals (start.trace output).dropLast) with
    | none => ∅
    | some a => (OldChoiceSet (output a.site)).image (switch output a.site)

theorem insertionCandidates_card_le {inside : Finset Vertex} (start : CutStub inside)
    (output : Config) (test : Arrival → Bool) :
    (insertionCandidates start output test).card ≤ 2 := by
  classical
  unfold insertionCandidates
  split
  · simp
  · exact Finset.card_image_le.trans (card_distinct_old_pairings _).le

theorem mem_insertionCandidates {inside : Finset Vertex} (start : CutStub inside)
    (old : Config) (test : Arrival → Bool) (base : Arrival) (p : Pairing) (hp : p ≠ old base.site)
    (hbase : insertionBase test (indexedArrivals (start.trace (switch old base.site p)).dropLast) =
      some base) :
    old ∈ insertionCandidates start (switch old base.site p) test := by
  classical
  rw [insertionCandidates, hbase]
  refine Finset.mem_image.mpr ⟨old base.site, ?_, switch_restore old base.site p⟩
  rw [switch_at, mem_oldChoiceSet]
  exact hp.symm

open Classical in
/-- For a marked active passage, each choice of incoming incidence and
geometric template specifies a trace and its mark test. Taking their union
adds only a factor of two for the alternative physical pairings. -/
theorem insertionCandidates_biUnion_card_le {T : Type*} {inside : Finset Vertex}
    (choices : Finset T) (start : T → CutStub inside) (test : T → Arrival → Bool)
    (output : Config) :
    (choices.biUnion fun j ↦ insertionCandidates (start j) output (test j)).card ≤
      choices.card * 2 :=
  Finset.card_biUnion_le_card_mul _ _ _ fun j _ ↦ insertionCandidates_card_le (start j) output (test j)

/-- A fixed inward stub gives the full completed trace and its reversal.
Allowing either orientation costs at most four physical restorations. -/
noncomputable def stubInsertionCandidates {inside : Finset Vertex} (start : CutStub inside)
    (output : Config) (deep : Arrival → Bool) : Finset Config := by
  classical
  exact insertionCandidates start output deep ∪
    insertionCandidates (reverseStub start output) output deep

theorem stubInsertionCandidates_card_le {inside : Finset Vertex} (start : CutStub inside)
    (output : Config) (deep : Arrival → Bool) :
    (stubInsertionCandidates start output deep).card ≤ 4 := by
  classical
  unfold stubInsertionCandidates
  exact (Finset.card_union_le _ _).trans
    (add_le_add (insertionCandidates_card_le _ _ _) (insertionCandidates_card_le _ _ _))

theorem mem_stubInsertionCandidates {inside : Finset Vertex} (start : CutStub inside)
    (output old : Config) (deep : Arrival → Bool)
    (h : ∃ left : CutStub inside, (left = start ∨ left = reverseStub start output) ∧
      old ∈ insertionCandidates left output deep) :
    old ∈ stubInsertionCandidates start output deep := by
  classical
  obtain ⟨left, heq, hold⟩ := h
  unfold stubInsertionCandidates
  rcases heq with rfl | rfl
  · exact Finset.mem_union_left _ hold
  · exact Finset.mem_union_right _ hold

end InsertionInverse

section DepthExploration

open Geometry Exposure Function

/-- A depth exploration records incoming darts. It checks the energy window
before consulting the active mask and stops before the first repeated active
head. Outside the window no active pairing is read. -/
def listFreshHeads (active inside : Finset Vertex) :
    ℕ → Finset Vertex → List Dart → List Dart
  | _, _, [] => []
  | n, seen, e :: rest =>
    if e.head ∉ inside then [] else
    if e.head ∉ active then listFreshHeads active inside n seen rest else
    if e.head ∈ seen then [] else
      match n with
      | 0 => []
      | k + 1 => e :: listFreshHeads active inside k (insert e.head seen) rest

/-- Active arrivals on an oriented finite trace retain their incoming darts. -/
@[expose] def activeArrivals (active : Finset Vertex) (trace : List Dart) : List Dart :=
  trace.filter fun e ↦ decide (e.head ∈ active)

theorem activeArrivals_mem {active : Finset Vertex} {trace : List Dart} {e : Dart} :
    e ∈ activeArrivals active trace ↔ e ∈ trace ∧ e.head ∈ active := by
  simp [activeArrivals]

theorem activeArrivals_append (active : Finset Vertex) (left right : List Dart) :
    activeArrivals active (left ++ right) = activeArrivals active left ++ activeArrivals active right := by
  simp only [activeArrivals, List.filter_append]

/-- Up to the end of any fresh segment inside the energy window, the scanner
lists every active arrival of that segment, even if the remaining trace
eventually exits or repeats a head. -/
theorem freshHeads_prefix_of_segment (active inside : Finset Vertex)
    (n : ℕ) (seen : Finset Vertex) (arc suffix : List Dart)
    (hinside : ∀ e ∈ arc, e.head ∈ inside)
    (hfresh : ∀ e ∈ activeArrivals active arc, e.head ∉ seen)
    (hdistinct : ((activeArrivals active arc).map Dart.head).Nodup)
    (hcap : (activeArrivals active arc).length ≤ n) :
    activeArrivals active arc <+: listFreshHeads active inside n seen (arc ++ suffix) := by
  induction arc generalizing n seen with
  | nil => exact List.nil_prefix
  | cons e arc ih =>
    have hin := hinside e List.mem_cons_self
    have hins : ∀ d ∈ arc, d.head ∈ inside := fun d hd ↦ hinside d (List.mem_cons_of_mem _ hd)
    by_cases ha : e.head ∈ active
    · have he : e.head ∉ seen := hfresh e (activeArrivals_mem.mpr ⟨List.mem_cons_self, ha⟩)
      have ht (d : Dart) (hd : d ∈ activeArrivals active arc) : d.head ∉ seen :=
        hfresh d (activeArrivals_mem.mpr
          ⟨List.mem_cons_of_mem _ (activeArrivals_mem.mp hd).1, (activeArrivals_mem.mp hd).2⟩)
      simp only [activeArrivals, List.filter_cons, decide_eq_true_eq, ha, ite_true,
        List.map_cons, List.nodup_cons, List.length_cons] at hdistinct hcap
      have hseen : ∀ d ∈ activeArrivals active arc, d.head ∉ insert e.head seen := by
        intro d hd hmem
        rcases Finset.mem_insert.mp hmem with heq | hmem
        · exact hdistinct.1 (heq ▸ List.mem_map_of_mem (f := Dart.head) hd)
        · exact ht d hd hmem
      cases n with
      | zero => omega
      | succ k =>
        simp only [activeArrivals, List.filter_cons, decide_eq_true_eq, ha, ite_true,
          List.cons_append, listFreshHeads, hin, not_true_eq_false, ite_false, he]
        exact List.cons_prefix_cons.mpr ⟨rfl, ih k (insert e.head seen) hins hseen hdistinct.2
          (by simpa [activeArrivals] using hcap)⟩
    · simp only [activeArrivals, List.filter_cons, decide_eq_true_eq, ha, ite_false] at hfresh hdistinct hcap
      simpa [activeArrivals, ha, hin, listFreshHeads] using ih n seen hins hfresh hdistinct hcap

/-- The depth prefix is cut at the geometrically first crossing bond. Its
head is eligible for the post-hit list, while every earlier active head is
remembered. The hit itself must lie inside the energy region. -/
@[expose] noncomputable def depthFreshHeads (depth : CutLine) (region : Set Point)
    (active inside : Finset Vertex) (n : ℕ) (trace : List Dart) : List Dart := by
  classical
  let cross : Dart → Bool := fun d ↦ decide (depth.Straddles d)
  let before := trace.takeWhile (fun d ↦ !cross d)
  match trace.dropWhile (fun d ↦ !cross d) with
  | [] => exact []
  | d :: rest =>
    exact if ∃ t ∈ Set.Ioo (0 : ℝ) 1, depth.axis.coord (d.point t) = depth.level ∧ d.point t ∈ region
      then listFreshHeads active inside n ((activeArrivals active before).map Dart.head).toFinset (d :: rest)
      else []

/-- A completed cut stub registers the desired headings when the geometric
first depth hit belongs to the segment and that segment is fresh relative to
the actual pre-hit trace. -/
theorem depthFreshHeads_register_cutStub {cut : Finset Vertex} (stub : CutStub cut)
    (ω : Config) (depth : CutLine) (region : Set Point) (active inside : Finset Vertex)
    (n : ℕ) (before middle after : List Dart) (e : Dart)
    (htrace : stub.trace ω = before ++ ((e :: middle) ++ after))
    (hbefore : ∀ d ∈ before, ¬depth.Straddles d)
    (hhit : ∃ t ∈ Set.Ioo (0 : ℝ) 1, depth.axis.coord (e.point t) = depth.level ∧ e.point t ∈ region)
    (hinside : ∀ d ∈ e :: middle, d.head ∈ inside)
    (hfresh : ∀ d ∈ activeArrivals active (e :: middle),
      d.head ∉ ((activeArrivals active before).map Dart.head).toFinset)
    (hdistinct : ((activeArrivals active (e :: middle)).map Dart.head).Nodup)
    (hcap : (activeArrivals active (e :: middle)).length ≤ n) :
    activeArrivals active (e :: middle) <+:
      depthFreshHeads depth region active inside n (stub.trace ω) := by
  classical
  have hcross : depth.Straddles e := by
    obtain ⟨t, ht, hline, _⟩ := hhit
    exact (depth.straddles_iff_exists_crossing e).mpr ⟨t, ht, hline⟩
  let keep (d : Dart) : Bool := !(decide (depth.Straddles d))
  have hkeep : ∀ d ∈ before, keep d := fun d hd ↦ by simp [keep, hbefore d hd]
  have hstop : ¬keep e := by simp [keep, hcross]
  rw [htrace]
  unfold depthFreshHeads
  change activeArrivals active (e :: middle) <+:
    (match (before ++ ((e :: middle) ++ after)).dropWhile keep with
    | [] => []
    | d :: rest =>
      if ∃ t ∈ Set.Ioo (0 : ℝ) 1, depth.axis.coord (d.point t) = depth.level ∧ d.point t ∈ region
        then listFreshHeads active inside n
          ((activeArrivals active ((before ++ ((e :: middle) ++ after)).takeWhile keep)).map
            Dart.head).toFinset (d :: rest)
        else [])
  rw [List.dropWhile_append_of_pos hkeep, List.takeWhile_append_of_pos hkeep, List.cons_append,
    List.dropWhile_cons_of_neg hstop, List.takeWhile_cons_of_neg hstop, List.append_nil]
  simp only [hhit, ite_true]
  exact freshHeads_prefix_of_segment active inside n
    ((activeArrivals active before).map Dart.head).toFinset (e :: middle) after
    hinside hfresh hdistinct hcap

/-- Each listed arrival belongs to the physical trace, and its head was
neither in the initial memory nor among the other listed heads. -/
theorem freshHeads_trace_properties (active inside : Finset Vertex)
    (n : ℕ) (seen : Finset Vertex) (trace : List Dart) :
    let out := listFreshHeads active inside n seen trace
    List.Sublist out trace ∧ (out.map Dart.head).Nodup ∧
      (∀ d ∈ out, d.head ∉ seen ∧ d.head ∈ active ∧ d.head ∈ inside) ∧ out.length ≤ n := by
  induction trace generalizing n seen with
  | nil => simp [listFreshHeads]
  | cons e trace ih =>
    by_cases hin : e.head ∈ inside
    · by_cases ha : e.head ∈ active
      · by_cases hseen : e.head ∈ seen
        · simp [listFreshHeads, hin, ha, hseen]
        · cases n with
          | zero => simp [listFreshHeads, hin, ha, hseen]
          | succ k =>
            obtain ⟨hsub, hnodup, hmem, hlen⟩ := ih k (insert e.head seen)
            simp only [listFreshHeads, hin, ha, hseen, not_true_eq_false, ite_false, List.map_cons,
              List.nodup_cons, List.length_cons]
            refine ⟨hsub.cons_cons e, ⟨?_, hnodup⟩, ?_, by omega⟩
            · intro hw
              obtain ⟨d, hd, he⟩ := List.mem_map.mp hw
              exact (hmem d hd).1 (Finset.mem_insert.mpr (Or.inl he))
            · intro d hd
              rcases List.mem_cons.mp hd with rfl | hd
              · exact ⟨hseen, ha, hin⟩
              · have hd' := hmem d hd
                exact ⟨fun h ↦ hd'.1 (Finset.mem_insert.mpr (Or.inr h)), hd'.2⟩
      · obtain ⟨hsub, hnodup, hmem, hlen⟩ := ih n seen
        simpa [listFreshHeads, hin, ha] using ⟨hsub.cons e, hnodup, hmem, hlen⟩
    · simp [listFreshHeads, hin]

/-- The scanner reads a whole physical prefix. Its first unprocessed dart
is outside the window, repeats a read active head, or would exceed the
active-head cap. This records the stopping test before reading that head. -/
theorem listFreshHeads_complete_prefix (active inside : Finset Vertex)
    (n : ℕ) (seen : Finset Vertex) (trace : List Dart) :
    ∃ pre rest : List Dart, trace = pre ++ rest ∧
      (∀ e ∈ pre, e.head ∈ inside) ∧
      listFreshHeads active inside n seen trace = activeArrivals active pre ∧
      ∀ e ∈ rest.head?, e.head ∉ inside ∨
        (e.head ∈ active ∧ (e.head ∈ seen ∪ ((activeArrivals active pre).map Dart.head).toFinset ∨
          (activeArrivals active pre).length = n)) := by
  classical
  induction trace generalizing n seen with
  | nil => exact ⟨[], [], rfl, by simp, rfl, by simp⟩
  | cons d trace ih =>
    by_cases hi : d.head ∈ inside
    · by_cases ha : d.head ∈ active
      · by_cases hs : d.head ∈ seen
        · refine ⟨[], d :: trace, rfl, by simp, by simp [listFreshHeads, activeArrivals, hi, ha, hs], ?_⟩
          simp [activeArrivals, ha, hs]
        · cases n with
          | zero =>
            refine ⟨[], d :: trace, rfl, by simp, by simp [listFreshHeads, activeArrivals, hi, ha, hs], ?_⟩
            simp [activeArrivals, ha]
          | succ n =>
            obtain ⟨pre, rest, hsplit, hpre, hscan, hrest⟩ := ih n (insert d.head seen)
            refine ⟨d :: pre, rest, congrArg (d :: ·) hsplit, ?_, ?_, ?_⟩
            · intro e he
              rcases List.mem_cons.mp he with rfl | he
              · exact hi
              · exact hpre e he
            · simp [listFreshHeads, hi, ha, hs, activeArrivals, hscan]
            · intro e he
              simpa only [activeArrivals, List.filter_cons, decide_eq_true_eq, ha, ite_true,
                List.map_cons, List.toFinset_cons, List.length_cons, Nat.succ.injEq,
                Finset.mem_union, Finset.mem_insert, or_assoc, or_left_comm] using hrest e he
      · obtain ⟨pre, rest, hsplit, hpre, hscan, hrest⟩ := ih n seen
        refine ⟨d :: pre, rest, congrArg (d :: ·) hsplit, ?_, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact hi
          · exact hpre e he
        · simpa [listFreshHeads, hi, ha, activeArrivals] using hscan
        · simpa [activeArrivals, ha] using hrest
    · refine ⟨[], d :: trace, rfl, by simp, by simp [listFreshHeads, activeArrivals, hi], ?_⟩
      simp [hi]

theorem depthFreshHeads_trace_properties (depth : CutLine) (region : Set Point)
    (active inside : Finset Vertex) (n : ℕ) (trace : List Dart) :
    let out := depthFreshHeads depth region active inside n trace
    List.Sublist out trace ∧ (out.map Dart.head).Nodup ∧ out.length ≤ n ∧
      (∀ d ∈ out, d.head ∈ active ∩ inside) := by
  classical
  let keep (d : Dart) : Bool := !decide (depth.Straddles d)
  let memory := ((activeArrivals active (trace.takeWhile keep)).map Dart.head).toFinset
  change let out := match trace.dropWhile keep with
    | [] => []
    | d :: rest =>
      if ∃ t ∈ Set.Ioo (0 : ℝ) 1, depth.axis.coord (d.point t) = depth.level ∧ d.point t ∈ region
        then listFreshHeads active inside n memory (d :: rest) else []
    List.Sublist out trace ∧ (out.map Dart.head).Nodup ∧ out.length ≤ n ∧
      (∀ d ∈ out, d.head ∈ active ∩ inside)
  cases ht : trace.dropWhile keep with
  | nil => simp
  | cons d rest =>
    simp only
    split_ifs with h
    · obtain ⟨hsub, hnodup, hmem, hlen⟩ := freshHeads_trace_properties active inside n memory (d :: rest)
      have hdrop : List.Sublist (d :: rest) trace := ht ▸ List.dropWhile_sublist keep
      exact ⟨hsub.trans hdrop, hnodup, hlen, fun e he ↦ Finset.mem_inter.mpr (hmem e he).2⟩
    · simp

/-- A head read on actual terminal traces can be charged by at most four
inward stubs, one for each directed bond entering it. -/
theorem stubHead_multiplicity_of_mem_trace {cut : Finset Vertex}
    (ω : Config) (scan : CutStub cut → List Dart)
    (hscan : ∀ a e, e ∈ scan a → e ∈ a.trace ω) (y : Vertex) :
    ((Finset.univ : Finset (CutStub cut)).filter
      (fun a ↦ decide (y ∈ (scan a).map Dart.head))).card ≤ 4 := by
  classical
  let S := (Finset.univ : Finset (CutStub cut)).filter fun a ↦ decide (y ∈ (scan a).map Dart.head)
  change S.card ≤ 4
  have hvisit (a : CutStub cut) (ha : a ∈ S) : ∃ d ∈ scan a, d.head = y := by
    have hk : y ∈ (scan a).map Dart.head := by simpa using (Finset.mem_filter.mp ha).2
    exact List.mem_map.mp hk
  let port (a : CutStub cut) : Direction := if ha : a ∈ S then (hvisit a ha).choose.direction else .east
  have hinj : (S : Set (CutStub cut)).InjOn port := by
    intro a ha b hb he
    change a ∈ S at ha
    change b ∈ S at hb
    let da := (hvisit a ha).choose
    let db := (hvisit b hb).choose
    have ha' := (hvisit a ha).choose_spec
    have hb' := (hvisit b hb).choose_spec
    have hdir : da.direction = db.direction := by simpa only [port, dite_eq_left ha, dite_eq_left hb] using he
    have hdart : da = db := by
      apply Dart.ext
      · have hh : da.head = db.head := ha'.2.trans hb'.2.symm
        have hadd : da.tail + db.direction.step = db.tail + db.direction.step := by
          simpa only [Dart.head, hdir] using hh
        exact add_right_cancel hadd
      · exact hdir
    apply Surgery.eq_stub_of_shared_dart ω a b da
    · exact hscan a da ha'.1
    · rw [hdart]
      exact hscan b db hb'.1
  exact (Finset.card_le_card_of_injOn port (fun _ _ ↦ Finset.mem_univ _) hinj).trans (by decide)

/-- Each vertex is scored at most four times across all inward stubs of
one fixed cut window and one depth exploration. The starts belong to the
physical cut, which may extend outside the energy window. -/
theorem depthFreshHeads_head_multiplicity {cut : Finset Vertex}
    (ω : Config) (depth : CutLine) (region : Set Point) (active inside : Finset Vertex)
    (n : ℕ) (y : Vertex) :
    let scan (a : CutStub cut) := depthFreshHeads depth region active inside n (a.trace ω)
    ((Finset.univ : Finset (CutStub cut)).filter
      (fun a ↦ decide (y ∈ (scan a).map Dart.head))).card ≤ 4 :=
  stubHead_multiplicity_of_mem_trace ω _
    (fun a _ he => (depthFreshHeads_trace_properties depth region active inside n (a.trace ω)).1.subset he) y

/-- Initial memory for the depth scan, including all active heads strictly
before the first depth crossing. -/
@[expose] noncomputable def depthPreHitHeads (depth : CutLine) (active : Finset Vertex)
    (trace : List Dart) : Finset Vertex := by
  classical
  exact ((activeArrivals active (trace.takeWhile (fun d ↦ !decide (depth.Straddles d)))).map
    Dart.head).toFinset

private def followsThroughInactive (η : Config) (inside active : Finset Vertex)
    (a b : Dart) : Prop :=
  ∃ k : ℕ, b = (successor η)^[k + 1] a ∧
    ∀ j < k, ((successor η)^[j + 1] a).head ∈ spliceInterior inside active

/-- The first listed dart is preceded only by a splice-interior stretch
from the first candidate dart. -/
theorem listFreshHeads_first (η : Config) (inside active : Finset Vertex)
    (trace : List Dart) (htrace : TraceSegment.follows η trace) (n : ℕ)
    (seen : Finset Vertex) (e : Dart) (rest : List Dart)
    (hscan : listFreshHeads active inside n seen trace = e :: rest) :
    ∃ d ∈ trace.head?, ∃ k : ℕ, e = (successor η)^[k] d ∧
      ∀ j < k, ((successor η)^[j] d).head ∈ spliceInterior inside active := by
  induction trace with
  | nil => simp [listFreshHeads] at hscan
  | cons d tail ih =>
    simp only [List.head?_cons, Option.mem_some_iff]
    by_cases hin : d.head ∈ inside
    · by_cases ha : d.head ∈ active
      · by_cases hs : d.head ∈ seen
        · simp [listFreshHeads, hin, ha, hs] at hscan
        · cases n with
          | zero => simp [listFreshHeads, hin, ha, hs] at hscan
          | succ n =>
            simp [listFreshHeads, hin, ha, hs] at hscan
            exact ⟨d, rfl, 0, hscan.1.symm, fun j hj ↦ by omega⟩
      · have htail : TraceSegment.follows η tail := htrace.tail
        have hscan' : listFreshHeads active inside n seen tail = e :: rest := by
          simpa [listFreshHeads, hin, ha] using hscan
        obtain ⟨d', hd', k, hk, hbetween⟩ := ih htail hscan'
        have hdstep : successor η d = d' := (List.isChain_cons.mp htrace).1 _ hd'
        refine ⟨d, rfl, k + 1, ?_, ?_⟩
        · rwa [iterate_succ_apply, hdstep]
        · intro j hj
          cases j with
          | zero => exact Finset.mem_sdiff.mpr ⟨hin, ha⟩
          | succ j =>
            rw [iterate_succ_apply, hdstep]
            exact hbetween j (by omega)
    · simp [listFreshHeads, hin] at hscan

private theorem listFreshHeads_chain (η : Config) (inside active : Finset Vertex)
    (trace : List Dart) (htrace : TraceSegment.follows η trace) (n : ℕ)
    (seen : Finset Vertex) :
    List.IsChain (followsThroughInactive η inside active)
      (listFreshHeads active inside n seen trace) := by
  induction trace generalizing n seen with
  | nil => simp [listFreshHeads]
  | cons d tail ih =>
    have htail : TraceSegment.follows η tail := htrace.tail
    by_cases hin : d.head ∈ inside
    · by_cases ha : d.head ∈ active
      · by_cases hs : d.head ∈ seen
        · simp [listFreshHeads, hin, ha, hs]
        · cases n with
          | zero => simp [listFreshHeads, hin, ha, hs]
          | succ n =>
            simp only [listFreshHeads, hin, ha, hs, not_true_eq_false, ite_false]
            apply List.isChain_cons.mpr
            refine ⟨?_, ih htail n (insert d.head seen)⟩
            intro e he
            obtain ⟨rest, hscan⟩ := List.head?_eq_some_iff.mp he
            obtain ⟨d', hd', k, hk, hbetween⟩ :=
              listFreshHeads_first η inside active tail htail n (insert d.head seen) e rest hscan
            have hdstep : successor η d = d' := (List.isChain_cons.mp htrace).1 _ hd'
            refine ⟨k, ?_, ?_⟩
            · rwa [iterate_succ_apply, hdstep]
            · intro j hj
              rw [iterate_succ_apply, hdstep]
              exact hbetween j hj
      · simpa [listFreshHeads, hin, ha] using ih htail n seen
    · simp [listFreshHeads, hin]

/-- The actual scanner skips only frozen interior sites between successive
listed darts and never lists a head from its pre-crossing memory. -/
theorem depthFreshHeads_adjacent (η : Config) (depth : CutLine) (region : Set Point)
    (active inside : Finset Vertex) (n : ℕ) (trace : List Dart)
    (htrace : TraceSegment.follows η trace) :
    let out := depthFreshHeads depth region active inside n trace
    (∀ e ∈ out, e.head ∉ depthPreHitHeads depth active trace) ∧
    (∀ i (hi : i + 1 < out.length), ∃ k : ℕ,
      out[i + 1] = (successor η)^[k + 1] out[i] ∧
      ∀ j < k, ((successor η)^[j + 1] out[i]).head ∈ spliceInterior inside active) := by
  classical
  let keep (d : Dart) : Bool := !decide (depth.Straddles d)
  let memory := depthPreHitHeads depth active trace
  let check (d : Dart) : Prop :=
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, depth.axis.coord (d.point t) = depth.level ∧ d.point t ∈ region
  let Valid (out : List Dart) : Prop :=
    (∀ e ∈ out, e.head ∉ memory) ∧
    ∀ i (hi : i + 1 < out.length), ∃ k : ℕ,
      out[i + 1] = (successor η)^[k + 1] out[i] ∧
      ∀ j < k, ((successor η)^[j + 1] out[i]).head ∈ spliceInterior inside active
  let scan (suffix : List Dart) := match suffix with
    | [] => []
    | d :: rest => if check d then listFreshHeads active inside n memory (d :: rest) else []
  change Valid (scan (trace.dropWhile keep))
  have hok (suffix : List Dart) (hfollow : TraceSegment.follows η suffix) : Valid (scan suffix) := by
    cases suffix with
    | nil => simp [Valid, scan]
    | cons d rest =>
      simp only [scan]
      split_ifs
      · refine ⟨fun e he ↦ ((freshHeads_trace_properties active inside n memory (d :: rest)).2.2.1 e he).1, ?_⟩
        exact List.isChain_iff_getElem.mp (listFreshHeads_chain η inside active _ hfollow n memory)
      · simp [Valid]
  exact hok _ (htrace.suffix (List.dropWhile_suffix keep))

/-- Summing charges on sets of heads read along actual stubs uses at most
four copies of each available head. -/
theorem stubHead_total_charge_le {cut : Finset Vertex} (ω : Config) (scan : CutStub cut → List Dart)
    (window : Finset Vertex) (htrace : ∀ a e, e ∈ scan a → e ∈ a.trace ω)
    (hwindow : ∀ a e, e ∈ scan a → e.head ∈ window) (charge : Vertex → ℝ) (hn : ∀ y, 0 ≤ charge y) :
    let heads (a : CutStub cut) := ((scan a).map Dart.head).toFinset
    (∑ a, ∑ y ∈ heads a, charge y) ≤ 4 * ∑ y ∈ window, charge y := by
  classical
  let heads (a : CutStub cut) := ((scan a).map Dart.head).toFinset
  change (∑ a, ∑ y ∈ heads a, charge y) ≤ _
  have hsub (a : CutStub cut) : heads a ⊆ window := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact hwindow a d hd
  have hcount (y : Vertex) : ((Finset.univ : Finset (CutStub cut)).filter
      (fun a ↦ y ∈ heads a)).card ≤ 4 := by
    simpa [heads] using stubHead_multiplicity_of_mem_trace ω scan htrace y
  calc
    _ = ∑ a : CutStub cut, ∑ y ∈ window, if y ∈ heads a then charge y else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub a)]
    _ = ∑ y ∈ window,
        (((Finset.univ : Finset (CutStub cut)).filter (fun a ↦ y ∈ heads a)).card : ℝ) * charge y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hcount y) (hn y)

/-- Summing the actual depth lists over all stubs costs at most four
copies of each active energy-window head. This applies separately to the
incidence-star and squared drift terms of the endpoint score. -/
theorem depthFreshHeads_total_charge_le {cut : Finset Vertex}
    (ω : Config) (depth : CutLine) (region : Set Point) (active inside : Finset Vertex)
    (n : ℕ) (charge : Vertex → ℝ) (hn : ∀ y, 0 ≤ charge y) :
    let heads (a : CutStub cut) := ((depthFreshHeads depth region active inside n
      (a.trace ω)).map Dart.head).toFinset
    (∑ a, ∑ y ∈ heads a, charge y) ≤ 4 * ∑ y ∈ active ∩ inside, charge y :=
  stubHead_total_charge_le ω _ _
    (fun a _ he => (depthFreshHeads_trace_properties depth region active inside n (a.trace ω)).1.subset he)
    (fun a e he => (depthFreshHeads_trace_properties depth region active inside n (a.trace ω)).2.2.2 e he)
    charge hn

open Network Exposure

/-- The reverse of a listed physical incoming dart names the endpoint
incidence at the active head, even when the wire is a loop or parallel edge. -/
@[expose] def depthHeadEnd {inside active : Finset Vertex} (e : Dart)
    (he : e.head ∈ inside ∩ active) : WireEnd inside active where
  dart := e.reverse
  atStop := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp he).2
  crossesOrInside := Or.inl (Finset.mem_inter.mp he).1

/-- Follow the named endpoint backwards to the other end of the exposed
wire; that end gives its forward orientation into the listed head. -/
@[expose] noncomputable def depthIncomingIncidence {inside active : Finset Vertex} (ω : Config)
    (e : Dart) (he : e.head ∈ inside ∩ active) : Incidence (ExposedWire.Wires inside active ω) :=
  (ExposedWire.endEquiv ω).symm ((depthHeadEnd e he).other ω)

theorem depthIncomingIncidence_arrive {inside active : Finset Vertex} (ω : Config)
    (e : Dart) (he : e.head ∈ inside ∩ active) :
    (ExposedWire.exterior ω).arrive (depthIncomingIncidence ω e he) = Sum.inl ⟨e.head, he⟩ := by
  rw [ExposedWire.arrive_exterior, depthIncomingIncidence, Equiv.apply_symm_apply, WireEnd.other_other]
  exact (ExposedWire.endVertex_eq_inl_iff _ _).mpr rfl

theorem depthIncomingIncidence_lastDart {inside active : Finset Vertex} (ω : Config)
    (e : Dart) (he : e.head ∈ inside ∩ active) :
    ((ExposedWire.endEquiv ω) (depthIncomingIncidence ω e he)).lastDart ω = e := by
  unfold depthIncomingIncidence
  rw [Equiv.apply_symm_apply]
  have hother := congrArg WireEnd.dart ((depthHeadEnd e he).other_other ω)
  change (((depthHeadEnd e he).other ω).lastDart ω).reverse = e.reverse at hother
  simpa using congrArg Dart.reverse hother

/-- The first fresh depth arrival uses precisely its physical pairing for the
next network wire. The incoming wire is recovered from the frozen exposure,
so its other end can precede the cut start or the depth hit. -/
theorem depthIncomingIncidence_fresh_step {inside active : Finset Vertex} (ω η : Config)
    (e : Dart) (he : e.head ∈ inside ∩ active)
    (seen : Finset (ExposedVertex inside active)) (hf : Sum.inl ⟨e.head, he⟩ ∉ seen) :
    let start : TraceNetwork.State (ExposedVertex inside active)
      (Incidence (ExposedWire.Wires inside active ω)) :=
      ⟨depthIncomingIncidence ω e he, seen⟩
    (ExposedWire.endEquiv ω
      ((ExposedWire.portTrace ω).trace.step start (ExposedWire.completionColors η)).dart).dart =
        successor η e := by
  dsimp only
  have hfresh : (ExposedWire.portTrace ω).trace.freshHead
      ⟨depthIncomingIncidence ω e he, seen⟩ = some (Sum.inl ⟨e.head, he⟩) := by
    simp [TraceNetwork.freshHead, ExposedWire.portTrace, ExposedWire.activeHead,
      depthIncomingIncidence_arrive ω e he, hf]
  rw [ExposedWire.step_dart_eq_successor ω η _ _ hfresh, depthIncomingIncidence_lastDart]

end DepthExploration

section PassageRegistration

open Surgery

/-- A marked directed passage fixes the whole oriented terminal trace in
a given cut window. The filtered finite search avoids choosing any trace
using the source configuration. -/
noncomputable def passageStarts (cut : Finset Vertex) (output : Config) (incoming : Dart) :
    Finset (CutStub cut) := by
  classical
  exact Finset.univ.filter fun a ↦ incoming ∈ a.trace output

theorem passageStarts_card_le (cut : Finset Vertex) (output : Config) (incoming : Dart) :
    (passageStarts cut output incoming).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  exact eq_stub_of_shared_dart output a b incoming
    (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

/-- The completed-output registry at a marked active passage and a fixed
template uses only its completed terminal trace and the incoming dart. -/
noncomputable def markedPassageCandidates (cut : Finset Vertex) (output : Config)
    (incoming : Dart) : Finset Config := by
  classical
  exact (passageStarts cut output incoming).biUnion fun start ↦
    insertionCandidates start output (fun a ↦ decide (a.dart = incoming))

theorem markedPassageCandidates_card_le (cut : Finset Vertex) (output : Config)
    (incoming : Dart) : (markedPassageCandidates cut output incoming).card ≤ 2 := by
  classical
  unfold markedPassageCandidates
  calc
    _ ≤ (passageStarts cut output incoming).card * 2 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun a _ ↦ insertionCandidates_card_le a _ _
    _ ≤ 2 := by simpa using Nat.mul_le_mul_right 2 (passageStarts_card_le cut output incoming)

theorem mem_markedPassageCandidates {cut : Finset Vertex} (start : CutStub cut)
    (old : Config) (incoming : Dart) (base : Arrival) (p : Pairing) (hp : p ≠ old base.site)
    (hpass : incoming ∈ start.trace (switch old base.site p))
    (hbase : insertionBase (fun a ↦ decide (a.dart = incoming))
      (indexedArrivals (start.trace (switch old base.site p)).dropLast) = some base) :
    old ∈ markedPassageCandidates cut (switch old base.site p) incoming := by
  classical
  exact Finset.mem_biUnion.mpr ⟨start, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpass⟩,
    mem_insertionCandidates start old _ base p hp hbase⟩

/-- The route grid indices within the given integral number of grid units
of a marked coordinate. The interval is valid for either sign of the level. -/
noncomputable def passageGridIndices (level : ℝ) (radius : ℕ) : Finset ℤ :=
  Finset.Icc ⌈level - radius⌉ ⌊level + radius⌋

theorem mem_passageGridIndices (level : ℝ) (radius : ℕ) (k : ℤ) :
    k ∈ passageGridIndices level radius ↔ |(k : ℝ) - level| ≤ radius := by
  rw [passageGridIndices, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith, by linarith⟩

theorem passageGridIndices_card_le (level : ℝ) (radius : ℕ) :
    (passageGridIndices level radius).card ≤ 2 * radius + 1 := by
  have h : (⌊level + radius⌋ : ℤ) - ⌈level - radius⌉ ≤ (2 : ℤ) * (radius : ℤ) := by
    exact_mod_cast (show (⌊level + radius⌋ : ℝ) - (⌈level - radius⌉ : ℝ) ≤
        (2 : ℝ) * (radius : ℝ) by
      linarith [Int.floor_le (level + radius : ℝ), Int.le_ceil (level - radius : ℝ)])
  rw [passageGridIndices, Int.card_Icc]
  omega

/-- For spacing `step`, the distance (3D) restriction for the line of an
active passage gives finitely many line indices, with the explicit cap
(6T+1) when (D=T\cdot\mathrm{step}). -/
theorem passage_line_grid_count (coord origin step : ℝ) (T : ℕ) (hstep : 0 < step) :
    ∃ S : Finset ℤ, S.card ≤ 6 * T + 1 ∧
      ∀ k : ℤ, |origin + k * step - coord| ≤ 3 * (T * step) → k ∈ S := by
  refine ⟨passageGridIndices ((coord - origin) / step) (3 * T),
    (passageGridIndices_card_le _ _).trans (by omega), ?_⟩
  intro k hk
  rw [mem_passageGridIndices, Nat.cast_mul, Nat.cast_ofNat]
  have he : ((k : ℝ) - (coord - origin) / step) * step = origin + k * step - coord := by
    field_simp
    ring
  rw [← he, abs_mul, abs_of_pos hstep, ← mul_assoc] at hk
  exact le_of_mul_le_mul_right hk hstep

/-- Distinct proportional-grid lines of one cyclic color have separation
at least one whole period. In particular the excursion can fit between
cuts of one color even though intervening grid lines have other colors. -/
theorem parallelGrid_same_color_dist (origin step : ℝ) (hstep : 0 < step)
    (period : ℕ) (j k : ℤ) (hne : j ≠ k)
    (hcolor : j % (period : ℤ) = k % (period : ℤ)) :
    (period : ℝ) * step ≤ |(origin + j * step) - (origin + k * step)| := by
  have hd : j / (period : ℤ) ≠ k / (period : ℤ) := fun h ↦
    hne (Int.ext_ediv_emod h hcolor)
  have hdiff : j - k = (period : ℤ) * (j / (period : ℤ) - k / (period : ℤ)) := by
    linarith only [Int.mul_ediv_add_emod j (period : ℤ), Int.mul_ediv_add_emod k (period : ℤ),
      hcolor, mul_sub (period : ℤ) (j / (period : ℤ)) (k / (period : ℤ))]
  have hperiod : (0 : ℝ) ≤ period := by positivity
  have hone : (1 : ℝ) ≤ |((j / (period : ℤ) - k / (period : ℤ) : ℤ) : ℝ)| := by
    have hpos : (0 : ℤ) < |j / (period : ℤ) - k / (period : ℤ)| :=
      abs_pos.mpr (sub_ne_zero.mpr hd)
    exact_mod_cast (show (1 : ℤ) ≤ |j / (period : ℤ) - k / (period : ℤ)| by omega)
  rw [show origin + (j : ℝ) * step - (origin + (k : ℝ) * step) =
    (((j - k : ℤ) : ℝ) * step) by push_cast; ring,
    hdiff, Int.cast_mul, Int.cast_natCast, abs_mul, abs_mul,
    abs_of_nonneg hperiod, abs_of_pos hstep]
  exact mul_le_mul_of_nonneg_right
    (by simpa using mul_le_mul_of_nonneg_left hone hperiod) hstep.le

end PassageRegistration

section RegionalResampling

/-- The center of a box on the regular resampling lattice. -/
@[expose] def resamplingBoxAnchor (step : ℕ) (b : Vertex) : Vertex :=
  ((step : ℤ) * b.1, (step : ℤ) * b.2)

/-- The exact number of boxes in a prescribed enlargement that can cover a
fixed physical location is independent of the box scale. -/
theorem resamplingBox_overlap_le (boxes : Finset Vertex) (step radius : ℕ)
    (hstep : 0 < step) (point : Vertex) :
    (boxes.filter fun b ↦ point ∈ square (resamplingBoxAnchor step b) (radius * step)).card ≤
      (2 * radius + 1) ^ 2 := by
  let X := passageGridIndices ((point.1 : ℝ) / step) radius
  let Y := passageGridIndices ((point.2 : ℝ) / step) radius
  have hs : 0 < (step : ℝ) := by positivity
  have hcoord {k y : ℤ} (hl : (step : ℤ) * k - ↑(radius * step) ≤ y)
      (hu : y ≤ (step : ℤ) * k + ↑(radius * step)) :
      k ∈ passageGridIndices ((y : ℝ) / step) radius := by
    rw [mem_passageGridIndices, abs_le]
    have hl' : (step : ℝ) * k - (radius : ℝ) * step ≤ y := by exact_mod_cast hl
    have hu' : (y : ℝ) ≤ (step : ℝ) * k + (radius : ℝ) * step := by exact_mod_cast hu
    have hlow : (k : ℝ) - radius ≤ (y : ℝ) / step :=
      (le_div_iff₀ hs).mpr (by linarith only [hl'])
    have hupp : (y : ℝ) / step ≤ (k : ℝ) + radius :=
      (div_le_iff₀ hs).mpr (by linarith only [hu'])
    exact ⟨by linarith, by linarith⟩
  have hsub : (boxes.filter fun b ↦ point ∈ square (resamplingBoxAnchor step b) (radius * step)) ⊆
      X ×ˢ Y := by
    intro b hb
    have hp := (mem_square _ _ _).mp (Finset.mem_filter.mp hb).2
    exact Finset.mem_product.mpr ⟨hcoord hp.1 hp.2.1, hcoord hp.2.2.1 hp.2.2.2⟩
  exact (Finset.card_le_card hsub).trans (by
    rw [Finset.card_product, pow_two]
    exact Nat.mul_le_mul (passageGridIndices_card_le _ _) (passageGridIndices_card_le _ _))

/-- Sum regional energies or additive geometric charges indexed by a
fixed physical anchor, using the actual regular-box overlap. -/
theorem resamplingBox_total_charge_le {K : Type*} (boxes : Finset Vertex)
    (keys : Finset K) (anchor : K → Vertex) (charge : K → ℝ)
    (step radius : ℕ) (hstep : 0 < step) (hn : ∀ k ∈ keys, 0 ≤ charge k) :
    (∑ b ∈ boxes, ∑ k ∈ keys with
      anchor k ∈ square (resamplingBoxAnchor step b) (radius * step), charge k) ≤
      ((2 * radius + 1 : ℕ) : ℝ) ^ 2 * ∑ k ∈ keys, charge k := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc := resamplingBox_overlap_le boxes step radius hstep (anchor k)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hn k hk)

/-- Summing the grid extension's additive area error over the actual box
indices is bounded uniformly. The centers of boxes intersecting the
physical square are contained in its one-box enlargement. -/
theorem resamplingBox_area_charge_le (boxes : Finset Vertex) (step R : ℕ)
    (hstep : 0 < step) (hR : 0 < R)
    (hboxes : ∀ b ∈ boxes, resamplingBoxAnchor step b ∈ square 0 (R + step)) :
    (∑ _b ∈ boxes, min 1 (((step : ℝ) / R) ^ 2)) ≤ 49 := by
  classical
  have hs : 0 < (step : ℝ) := by positivity
  have hr : 0 < (R : ℝ) := by positivity
  have hcount (radius : ℕ) (hcover : R + step ≤ radius * step) :
      boxes.card ≤ (2 * radius + 1) ^ 2 := by
    have he : boxes.filter (fun b ↦ (0 : Vertex) ∈
        square (resamplingBoxAnchor step b) (radius * step)) = boxes := by
      apply Finset.filter_true_of_mem
      intro b hb
      have hlocal := square_mono 0 hcover (hboxes b hb)
      have hc := (mem_square _ _ _).mp hlocal
      apply (mem_square _ _ _).mpr
      omega
    rw [← he]
    exact resamplingBox_overlap_le boxes step radius hstep 0
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hsmall : R ≤ step
  · have hc : (boxes.card : ℝ) ≤ 25 := by
      exact_mod_cast (hcount 2 (by omega)).trans_eq (by norm_num : (2 * 2 + 1 : ℕ) ^ 2 = 25)
    calc
      _ ≤ (25 : ℝ) * 1 := mul_le_mul hc (min_le_left _ _) (by positivity) (by norm_num)
      _ ≤ _ := by norm_num
  · let radius := R / step + 2
    have hcover : R + step ≤ radius * step := by
      have hm := Nat.mod_lt R hstep
      have he := Nat.mod_add_div R step
      dsimp only [radius]
      rw [Nat.add_mul, Nat.mul_comm (R / step)]
      omega
    have hquotient : ((R / step : ℕ) : ℝ) ≤ (R : ℝ) / step := by
      exact (le_div_iff₀ hs).mpr (by exact_mod_cast Nat.div_mul_le_self R step)
    have hratio : 1 ≤ (R : ℝ) / step :=
      (le_div_iff₀ hs).mpr (by rw [one_mul]; exact_mod_cast (show step ≤ R by omega))
    have ha : ((2 * radius + 1 : ℕ) : ℝ) ≤ 7 * ((R : ℝ) / step) := by
      dsimp only [radius]
      push_cast
      linarith only [hquotient, hratio]
    have hcard : (boxes.card : ℝ) ≤ (7 * ((R : ℝ) / step)) ^ 2 := by
      have hc : (boxes.card : ℝ) ≤ ((2 * radius + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast hcount radius hcover
      exact hc.trans (pow_le_pow_left₀ (by positivity) ha 2)
    calc
      _ ≤ (7 * ((R : ℝ) / step)) ^ 2 * (((step : ℝ) / R) ^ 2) :=
        mul_le_mul hcard (min_le_right _ _) (by positivity) (by positivity)
      _ = _ := by field_simp; ring

end RegionalResampling

section LocalResamplingLaw
open Exposure

variable {L R : Type*} [MeasurableSpace L] [MeasurableSpace R]

/-- Draw a fresh copy of the local seed block and keep the exterior block.
The bad-event indicator from the original local seeds is independent of
every energy measured on the resampled field. -/
theorem localResampling_weighted_energy_eq (localLaw : Measure L)
    (exteriorLaw : Measure R) [IsProbabilityMeasure localLaw] [IsProbabilityMeasure exteriorLaw]
    (bad : Set L) (hb : MeasurableSet bad) (energy : L × R → ℝ≥0∞) (hm : Measurable energy) :
    (∫⁻ p : L × (L × R), bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * energy p.2
      ∂localLaw.prod (localLaw.prod exteriorLaw)) =
      localLaw bad * ∫⁻ p, energy p ∂localLaw.prod exteriorLaw := by
  rw [lintegral_prod_mul (measurable_const.indicator hb).aemeasurable hm.aemeasurable,
    lintegral_indicator hb, lintegral_const, one_mul, Measure.restrict_apply_univ]

/-- Transfer the deterministic local comparison through this exact
resampling coupling. The exceptional charge is integrated separately,
so the small bad-event probability multiplies only the regular comparison. -/
theorem localResampling_weighted_energy_le (localLaw : Measure L)
    (exteriorLaw : Measure R) [IsProbabilityMeasure localLaw] [IsProbabilityMeasure exteriorLaw]
    (bad : Set L) (hb : MeasurableSet bad)
    (localEnergy regionalEnergy : L × R → ℝ≥0∞) (hm : Measurable regionalEnergy)
    (exception : L × (L × R) → ℝ≥0∞)
    {C ξ : ℝ≥0∞} (hprob : localLaw bad ≤ ξ)
    (hcomparison : ∀ p : L × (L × R), p.1 ∈ bad →
      localEnergy (p.1, p.2.2) ≤ C * regionalEnergy p.2 + exception p) :
    (∫⁻ p : L × (L × R), bad.indicator (fun _ ↦ localEnergy (p.1, p.2.2)) p.1
      ∂localLaw.prod (localLaw.prod exteriorLaw)) ≤
      (C * ξ) * (∫⁻ p, regionalEnergy p ∂localLaw.prod exteriorLaw) +
        ∫⁻ p, exception p ∂localLaw.prod (localLaw.prod exteriorLaw) := by
  classical
  let μ := localLaw.prod (localLaw.prod exteriorLaw)
  let cost (p : L × (L × R)) := bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * regionalEnergy p.2
  have hcost : Measurable cost :=
    ((measurable_const.indicator hb).comp measurable_fst).mul (hm.comp measurable_snd)
  have hbound (p : L × (L × R)) :
      bad.indicator (fun _ ↦ localEnergy (p.1, p.2.2)) p.1 ≤ C * cost p + exception p := by
    by_cases h : p.1 ∈ bad
    · simpa [cost, h] using hcomparison p h
    · simp [cost, h]
  calc
    _ ≤ ∫⁻ p, C * cost p + exception p ∂μ := lintegral_mono hbound
    _ = (C * localLaw bad) * (∫⁻ p, regionalEnergy p ∂localLaw.prod exteriorLaw) +
        ∫⁻ p, exception p ∂μ := by
      have hc : Measurable (fun p ↦ C * cost p) := measurable_const.mul hcost
      rw [lintegral_add_left hc, lintegral_const_mul _ hcost]
      rw [show (∫⁻ p, cost p ∂μ) = _ from
        localResampling_weighted_energy_eq localLaw exteriorLaw bad hb regionalEnergy hm, mul_assoc]
    _ ≤ _ := by gcongr

/-- Under the actual seed realization, the local bad indicator and the
regional energy of the copy with fresh local seeds factor exactly. The
energy on the right is measured under the original finite exposure law. -/
theorem finiteExposureResampling_weighted_energy_eq {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c : ℝ≥0∞) (exterior : Config)
    (hcap : ∀ ω i, (∑ x ∈ (tile i).sites, (tile i).siteMass q c ω x) ≤ 1)
    (localSeed : ResamplingCoordinate ι sites → Prop) [DecidablePred localSeed]
    (bad : Set ((j : {j // localSeed j}) → ResamplingCoordinate.value tile j.val)) (hb : MeasurableSet bad)
    (energy : ExposureOutcome ι sites → ℝ≥0∞) (hm : Measurable energy) :
    let μ := resamplingCoordinateLaw (sites := sites) tile q hq c exterior hcap
    let localLaw := Measure.pi fun j : {j // localSeed j} ↦ μ j.val
    let exteriorLaw := Measure.pi fun j : {j // ¬localSeed j} ↦ μ j.val
    let split := MeasurableEquiv.piEquivPiSubtypeProd
      (ResamplingCoordinate.value tile) localSeed
    let decode := readResamplingSample exterior ∘ resamplingSampleEquiv tile ∘ split.symm
    (∫⁻ p, bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * energy (decode p.2)
      ∂localLaw.prod (localLaw.prod exteriorLaw)) =
        localLaw bad * ∫⁻ a, energy a ∂finiteExposureLaw sites exterior tile q hq c
          (fun x ↦ hcap (fill sites exterior x)) := by
  dsimp only
  let μ := resamplingCoordinateLaw (sites := sites) tile q hq c exterior hcap
  let localLaw := Measure.pi fun j : {j // localSeed j} ↦ μ j.val
  let exteriorLaw := Measure.pi fun j : {j // ¬localSeed j} ↦ μ j.val
  let decode := readResamplingSample exterior ∘ resamplingSampleEquiv tile ∘
    (MeasurableEquiv.piEquivPiSubtypeProd (ResamplingCoordinate.value tile) localSeed).symm
  have hdecode : Measurable decode :=
    (measurable_readResamplingSample exterior).comp ((resamplingSampleEquiv tile).measurable.comp
      (MeasurableEquiv.piEquivPiSubtypeProd (ResamplingCoordinate.value tile) localSeed).symm.measurable)
  change (∫⁻ p, bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * (energy ∘ decode) p.2
      ∂localLaw.prod (localLaw.prod exteriorLaw)) = _
  rw [localResampling_weighted_energy_eq localLaw exteriorLaw bad hb _ (hm.comp hdecode)]
  change localLaw bad * (∫⁻ p, energy (decode p) ∂localLaw.prod exteriorLaw) = _
  rw [← lintegral_map hm hdecode]
  have hmap : (localLaw.prod exteriorLaw).map decode =
      finiteExposureLaw sites exterior tile q hq c (fun x ↦ hcap (fill sites exterior x)) :=
    exposureLaw_from_resamplingBlocks sites tile q hq c exterior hcap localSeed
  rw [hmap]

/-- The local probabilistic comparison on the actual finite exposure law.
The original and the resampled exposure share all exterior seeds. Once a
local event and its deterministic good-sample energy comparison have been
specified, the original bad-box contribution is bounded by the resampled
regional energy times the local probability, plus the explicit exception. -/
theorem finiteExposureResampling_local_comparison {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c : ℝ≥0∞) (exterior : Config)
    (hcap : ∀ ω i, (∑ x ∈ (tile i).sites, (tile i).siteMass q c ω x) ≤ 1)
    (localSeed : ResamplingCoordinate ι sites → Prop) [DecidablePred localSeed]
    (bad : Set ((j : {j // localSeed j}) → ResamplingCoordinate.value tile j.val)) (hb : MeasurableSet bad)
    (event : Set (ExposureOutcome ι sites)) (hevent : MeasurableSet event)
    (localEnergy regionalEnergy : ExposureOutcome ι sites → ℝ≥0∞)
    (hl : Measurable localEnergy) (hr : Measurable regionalEnergy)
    (exception : ((j : {j // localSeed j}) → ResamplingCoordinate.value tile j.val) ×
      (((j : {j // localSeed j}) → ResamplingCoordinate.value tile j.val) ×
       ((j : {j // ¬localSeed j}) → ResamplingCoordinate.value tile j.val)) → ℝ≥0∞)
    (C ξ : ℝ≥0∞)
    (hprob : (Measure.pi fun j : {j // localSeed j} ↦
      resamplingCoordinateLaw tile q hq c exterior hcap j.val) bad ≤ ξ)
    (hdata :
      let split := MeasurableEquiv.piEquivPiSubtypeProd (ResamplingCoordinate.value tile) localSeed
      let decode := readResamplingSample exterior ∘ resamplingSampleEquiv tile ∘ split.symm
      (∀ p, decode p ∈ event ↔ p.1 ∈ bad) ∧
      ∀ p, p.1 ∈ bad →
        localEnergy (decode (p.1, p.2.2)) ≤ C * regionalEnergy (decode p.2) + exception p) :
    let μ := resamplingCoordinateLaw (sites := sites) tile q hq c exterior hcap
    let localLaw := Measure.pi fun j : {j // localSeed j} ↦ μ j.val
    let exteriorLaw := Measure.pi fun j : {j // ¬localSeed j} ↦ μ j.val
    let law := finiteExposureLaw sites exterior tile q hq c (fun x ↦ hcap (fill sites exterior x))
    (∫⁻ a, event.indicator localEnergy a ∂law) ≤
      (C * ξ) * (∫⁻ a, regionalEnergy a ∂law) +
        ∫⁻ p, exception p ∂localLaw.prod (localLaw.prod exteriorLaw) := by
  classical
  dsimp only at hdata ⊢
  let μ := resamplingCoordinateLaw (sites := sites) tile q hq c exterior hcap
  let localLaw := Measure.pi fun j : {j // localSeed j} ↦ μ j.val
  let exteriorLaw := Measure.pi fun j : {j // ¬localSeed j} ↦ μ j.val
  let law := finiteExposureLaw sites exterior tile q hq c (fun x ↦ hcap (fill sites exterior x))
  let split := MeasurableEquiv.piEquivPiSubtypeProd (ResamplingCoordinate.value tile) localSeed
  let decode := readResamplingSample exterior ∘ resamplingSampleEquiv tile ∘ split.symm
  have hdecode : Measurable decode :=
    (measurable_readResamplingSample exterior).comp ((resamplingSampleEquiv tile).measurable.comp split.symm.measurable)
  have hmap : (localLaw.prod exteriorLaw).map decode = law :=
    exposureLaw_from_resamplingBlocks sites tile q hq c exterior hcap localSeed
  let L := (j : {j // localSeed j}) → ResamplingCoordinate.value tile j.val
  let R := (j : {j // ¬localSeed j}) → ResamplingCoordinate.value tile j.val
  let oldBlock (p : L × (L × R)) : L × R := (p.1, p.2.2)
  have hblock : Measurable oldBlock := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hprojMap : (localLaw.prod (localLaw.prod exteriorLaw)).map oldBlock =
      localLaw.prod exteriorLaw := by
    change Measure.map (Prod.map id Prod.snd) (localLaw.prod (localLaw.prod exteriorLaw)) = _
    rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hsource :
      (∫⁻ a, event.indicator localEnergy a ∂law) =
        ∫⁻ p, bad.indicator (fun _ ↦ localEnergy (decode (p.1, p.2.2))) p.1
          ∂localLaw.prod (localLaw.prod exteriorLaw) := by
    calc
      _ = ∫⁻ a, event.indicator localEnergy (decode a) ∂localLaw.prod exteriorLaw := by
        rw [← hmap, lintegral_map (hl.indicator hevent) hdecode]
      _ = ∫⁻ p, event.indicator localEnergy (decode (oldBlock p))
            ∂localLaw.prod (localLaw.prod exteriorLaw) := by
        have hmapInt := lintegral_map (μ := localLaw.prod (localLaw.prod exteriorLaw))
          ((hl.indicator hevent).comp hdecode) hblock
        rw [hprojMap] at hmapInt
        exact hmapInt
      _ = _ := by
        apply lintegral_congr
        intro p
        change event.indicator localEnergy (decode (p.1, p.2.2)) =
          bad.indicator (fun _ ↦ localEnergy (decode (p.1, p.2.2))) p.1
        by_cases hp : p.1 ∈ bad
        · have he : decode (p.1, p.2.2) ∈ event := (hdata.1 (p.1, p.2.2)).mpr hp
          exact (Set.indicator_of_mem he _).trans
            (Set.indicator_of_mem hp (fun _ ↦ localEnergy (decode (p.1, p.2.2)))).symm
        · have he : decode (p.1, p.2.2) ∉ event := fun he ↦ hp ((hdata.1 (p.1, p.2.2)).mp he)
          exact (Set.indicator_of_notMem he _).trans
            (Set.indicator_of_notMem hp (fun _ ↦ localEnergy (decode (p.1, p.2.2)))).symm
  have hreg :
      (∫⁻ p, regionalEnergy (decode p) ∂localLaw.prod exteriorLaw) =
        ∫⁻ a, regionalEnergy a ∂law := by
    rw [← lintegral_map hr hdecode, hmap]
  change (∫⁻ a, event.indicator localEnergy a ∂law) ≤
    (C * ξ) * (∫⁻ a, regionalEnergy a ∂law) + ∫⁻ p, exception p ∂localLaw.prod (localLaw.prod exteriorLaw)
  rw [hsource, ← hreg]
  exact localResampling_weighted_energy_le localLaw exteriorLaw bad hb
    (localEnergy ∘ decode) (regionalEnergy ∘ decode) (hr.comp hdecode) exception hprob hdata.2

end LocalResamplingLaw

end Lorentz.Transport
