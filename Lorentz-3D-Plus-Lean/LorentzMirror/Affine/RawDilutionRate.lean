import LorentzMirror.Affine.RawCoupling
import LorentzMirror.Affine.Depth
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal unitInterval Topology

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

noncomputable def diluteCutoff (p : ℝ) : ℕ := ⌈p⁻¹ ^ 2⌉₊ + 2

theorem diluteCutoff_gt_one (p : ℝ) : 1 < diluteCutoff p := by
  unfold diluteCutoff
  omega

theorem searchBudget_exp_le (d n : ℕ) : searchBudget d n ≤ (2 * d + 1)^n := by
  induction n with
  | zero => simp [searchBudget]
  | succ n ih =>
    rw [searchBudget, pow_succ]
    have hp : 0 < searchBudget d n := searchBudget_pos d n
    calc
      _ ≤ (2 * d + 1) * searchBudget d n := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ ih

theorem geometric_pow_mul_linear_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (1 - p)^n * (1 + n * p) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    have hh : (1 - p) * (1 + (n + 1 : ℕ) * p) ≤ 1 + n * p := by
      push_cast
      nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) (sq_nonneg p)]
    exact (mul_le_mul_of_nonneg_left hh (pow_nonneg (sub_nonneg.mpr hp1) _)).trans ih

theorem dilute_timeout_tail {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (1 - p)^(diluteCutoff p - 1) ≤ p := by
  let n := diluteCutoff p - 1
  have hn : p⁻¹ ^ 2 ≤ (n : ℝ) := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast (show ⌈p⁻¹ ^ 2⌉₊ ≤ n by dsimp [n, diluteCutoff]; omega)
  have hinv : p⁻¹ ≤ (n : ℝ) * p := by
    have he : p⁻¹ ^ 2 * p = p⁻¹ := by field_simp
    rw [← he]
    exact mul_le_mul_of_nonneg_right hn hp.le
  have hp' : 1 ≤ p * (1 + (n : ℝ) * p) := by
    have H := mul_le_mul_of_nonneg_left hinv hp.le
    rw [mul_inv_cancel₀ hp.ne'] at H
    linarith
  have hpos : 0 < 1 + (n : ℝ) * p := by positivity
  exact (le_div_iff₀ hpos).mpr (geometric_pow_mul_linear_le hp.le hp1 n) |>.trans
    ((div_le_iff₀ hpos).mpr hp')

noncomputable def geometricBad (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) :
    Set (Site d ⊕ ℕ → Bool) :=
  let s := initial lo₁ lo₂ normal K
  idealFails cutoff s ∪ seedFails cutoff s (seedAnchors lo₁ lo₂ normal) ∪ activeDisagrees cutoff s

theorem two_window_geometric_dilution_of_tail (cutoff : ℕ) (hcutoff : 1 < cutoff)
    (lo₁ lo₂ : Site d) (normal tangent : Fin d)
    (ht : tangent ≠ normal) (hd : lo₁ tangent ≠ lo₂ tangent) (K : ℕ) (p : I)
    (hp : 0 < (p : ℝ)) (hgeom : (1 - (p : ℝ))^(cutoff - 1) ≤ (p : ℝ)) :
    let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true, false, p))
    (μ (geometricBad cutoff lo₁ lo₂ normal K)).toReal ≤
      (40 + 32 * (d : ℝ)) * ((2 * (d : ℝ) + 1) ^ (2 * K)) * (p : ℝ) := by
  dsimp only
  let m := 4 * searchBudget d K
  let b := m * (d * (4 + m)) + 1
  let q := (↑(unitInterval.toNNReal (σ p)) : ℝ≥0∞)
  have h := two_window_raw_joint_failure cutoff lo₁ lo₂ normal tangent ht hd K
    hcutoff p
  have hfinite : ((m : ℝ≥0∞)^2 * ENNReal.ofReal (p : ℝ) + (m : ℝ≥0∞) * q^(cutoff - 1)) +
      (m : ℝ≥0∞) * (4 * ENNReal.ofReal (p : ℝ)) + (b : ℝ≥0∞) * ENNReal.ofReal (p : ℝ) ≠ ⊤ := by
    simp [q, ENNReal.add_ne_top, ENNReal.mul_ne_top, ENNReal.pow_ne_top]
  have hraw := ENNReal.toReal_mono hfinite h
  have hq : q.toReal = 1 - (p : ℝ) := by
    change (unitInterval.toNNReal (σ p) : ℝ) = _
    rfl
  have hraw' :
      (Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true, false, p))
        (geometricBad cutoff lo₁ lo₂ normal K)).toReal ≤
        ((m : ℝ)^2 * (p : ℝ) + (m : ℝ) * (1 - (p : ℝ))^(cutoff - 1)) +
          (m : ℝ) * (4 * (p : ℝ)) + (b : ℝ) * (p : ℝ) := by
    let p₀ := unitInterval.toNNReal p
    let q₀ := unitInterval.toNNReal (σ p)
    have hpc : ENNReal.ofReal (p : ℝ) = (p₀ : ℝ≥0∞) := by
      rw [← unitInterval.coe_toNNReal p, ENNReal.ofReal_coe_nnreal]
    have hval :
        ((m : ℝ≥0∞)^2 * ENNReal.ofReal (p : ℝ) + (m : ℝ≥0∞) * q^(cutoff - 1) +
          (m : ℝ≥0∞) * (4 * ENNReal.ofReal (p : ℝ)) + (b : ℝ≥0∞) * ENNReal.ofReal (p : ℝ)) =
        (((m : ℝ≥0)^2 * p₀ + (m : ℝ≥0) * q₀^(cutoff - 1) +
          (m : ℝ≥0) * (4 * p₀) + (b : ℝ≥0) * p₀ : ℝ≥0) : ℝ≥0∞) := by
      rw [hpc]
      push_cast
      rfl
    rw [hval, ENNReal.coe_toReal] at hraw
    simpa [geometricBad, p₀, q₀, unitInterval.coe_symm_eq] using hraw
  have hm : (m : ℝ) ≤ 4 * (2 * (d : ℝ) + 1)^K := by
    exact_mod_cast (Nat.mul_le_mul_left 4 (searchBudget_exp_le d K))
  let g : ℝ := (2 * (d : ℝ) + 1)^K
  have hg : 1 ≤ g := by
    have hd0 : (0 : ℝ) ≤ d := by positivity
    exact one_le_pow₀ (by linarith)
  have hb : (b : ℝ) = (m : ℝ) * ((d : ℝ) * (4 + (m : ℝ))) + 1 := by simp [b]
  calc
    _ ≤ ((m : ℝ)^2 + 5 * (m : ℝ) + (b : ℝ)) * (p : ℝ) := by
      have hx := mul_le_mul_of_nonneg_left hgeom (show 0 ≤ (m : ℝ) by positivity)
      exact hraw'.trans (by linarith only [hx])
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hp.le
      rw [hb, Nat.mul_comm 2 K, pow_mul]
      simp only [pow_two]
      change (m : ℝ) * (m : ℝ) + 5 * (m : ℝ) + ((m : ℝ) * ((d : ℝ) * (4 + (m : ℝ))) + 1) ≤
        (40 + 32 * (d : ℝ)) * (g * g)
      have hm0 : 0 ≤ (m : ℝ) := by positivity
      have hg0 : 0 ≤ g := by linarith
      have hsq := pow_le_pow_left₀ hm0 hm 2
      have hg2 : g ≤ g * g := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left (show (m : ℝ) * (4 + (m : ℝ)) ≤ 32 * (g * g) by
        nlinarith only [hm, hsq, hg2]) (show 0 ≤ (d : ℝ) by positivity)
      nlinarith only [hm, hsq, hg, hg2, hmul]

theorem two_window_geometric_dilution (lo₁ lo₂ : Site d) (normal tangent : Fin d)
    (ht : tangent ≠ normal) (hd : lo₁ tangent ≠ lo₂ tangent) (K : ℕ) (p : I)
    (hp : 0 < (p : ℝ)) :
    let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true, false, p))
    (μ (geometricBad (diluteCutoff (p : ℝ)) lo₁ lo₂ normal K)).toReal ≤
      (40 + 32 * (d : ℝ)) * ((2 * (d : ℝ) + 1) ^ (2 * K)) * (p : ℝ) :=
  two_window_geometric_dilution_of_tail _ (diluteCutoff_gt_one _) lo₁ lo₂ normal tangent ht hd K p hp
    (dilute_timeout_tail hp p.property.2)

/-- Positive-power dilution bound for the actual pre-matching geometric
coupling at logarithmic depth. This term is uniform in the volume and in
the choice of the two tangentially separated face bonds. -/
theorem eventually_raw_geometric_power (lo₁ lo₂ : Site d) (normal tangent : Fin d)
    (ht : tangent ≠ normal) (hd : lo₁ tangent ≠ lo₂ tangent)
    (c γ : ℝ) (hc : 0 ≤ c) (hγ : γ < 1 - c * Real.log ((2 * (d : ℝ) + 1) ^ 2)) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ q : I, (q : ℝ) = p →
      let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true, false, q))
      (μ (geometricBad (diluteCutoff p) lo₁ lo₂ normal (Affine.depth c p))).toReal ≤
        (40 + 32 * (d : ℝ)) * p ^ γ := by
  let C : ℝ := (2 * (d : ℝ) + 1) ^ 2
  have hC : 1 ≤ C := by
    have hd : 0 ≤ (d : ℝ) := by positivity
    dsimp [C]
    nlinarith
  have hpw := Affine.eventually_exploration_power 0 hc hC hγ
  filter_upwards [hpw, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with p hpw hp0
  intro q hq
  have h := two_window_geometric_dilution lo₁ lo₂ normal tangent ht hd (Affine.depth c p) q
    (by rw [hq]; exact hp0)
  rw [hq] at h
  refine h.trans ?_
  rw [pow_mul]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [C] using hpw) (by positivity)

end LorentzMirror.Affine.Raw
