import LorentzMirror.Statements
import LorentzMirror.Moments.FiniteMoments
import Mathlib.Analysis.Real.Sqrt

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace LorentzMirror.Affine

/-- The actual finite terminal-path energy for coordinate `i`, with the
scaling `p²/(pV)` and with each full path counted once. -/
noncomputable def terminalAffineEnergy {d : ℕ} (i : Fin d) (sites : Finset (Site d))
    (p : ℝ) (rate : unitInterval) : ℝ :=
  let energy (z : Moments.FiniteSample sites) : ℝ :=
    let vol := Moments.sampleVolume sites z.2
    let field := Moments.extendSample sites z.1
    (∑ t : vol.Terminal, (p * vol.terminalDisplacement field t i)^2) / 2
  (∫ z, energy z ∂Moments.finiteLaw sites p rate) / (p * sites.card)

theorem terminalAffineEnergy_nonneg {d : ℕ} (i : Fin d) (sites : Finset (Site d))
    {p : ℝ} (hp : 0 ≤ p) (rate : unitInterval) : 0 ≤ terminalAffineEnergy i sites p rate := by
  unfold terminalAffineEnergy
  exact div_nonneg
    (integral_nonneg fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
    (mul_nonneg hp (Nat.cast_nonneg _))

/-- An upper bound in the order volume first, then cut density. The slack
permits limsup estimates and does not posit a limit of the error. -/
def OrderedUpper {Λ : Type*} (cuts : Filter Λ) (a : ℕ → Λ → ℝ) (bound : ℝ) : Prop :=
  ∀ eps > 0, ∀ᶠ rate in cuts, ∀ᶠ n in atTop, a n rate ≤ bound + eps

/-- The exact iterated limit passes any ordered upper bound. -/
theorem le_of_orderedUpper {Λ : Type*} {cuts : Filter Λ} [cuts.NeBot]
    {a : ℕ → Λ → ℝ} {b : Λ → ℝ} {limit bound : ℝ}
    (h : OrderedUpper cuts a bound)
    (hvolume : ∀ᶠ rate in cuts, Tendsto (fun n => a n rate) atTop (𝓝 (b rate)))
    (hcut : Tendsto b cuts (𝓝 limit)) : limit ≤ bound := by
  apply le_of_forall_pos_le_add
  intro eps he
  apply le_of_tendsto hcut
  filter_upwards [h eps he, hvolume] with rate hrate hv
  exact le_of_tendsto hv hrate

/-- Transfer an ordered root-energy comparison to the exact coefficient
identified by the fixed-`p` volume and cut limits. -/
theorem abs_sqrt_sub_le_of_orderedUpper {Λ : Type*} {cuts : Filter Λ} [cuts.NeBot]
    {a : ℕ → Λ → ℝ} {b : Λ → ℝ} {limit k bound : ℝ}
    (h : OrderedUpper cuts (fun n rate => |√(a n rate) - √k|) bound)
    (hvolume : ∀ᶠ rate in cuts, Tendsto (fun n => a n rate) atTop (𝓝 (b rate)))
    (hcut : Tendsto b cuts (𝓝 limit)) : |√limit - √k| ≤ bound := by
  apply le_of_orderedUpper (b := fun rate => |√(b rate) - √k|) h ?_ ?_
  · filter_upwards [hvolume] with rate hrate
    exact (((Real.continuous_sqrt.tendsto _).comp hrate).sub_const _).abs
  · exact (((Real.continuous_sqrt.tendsto _).comp hcut).sub_const _).abs

private theorem sqrt_difference_bound {x k : ℝ} (hx : 0 ≤ x) (hk : 0 < k) :
    |√x - √k| ≤ |x - k| / √k := by
  have hs := Real.sqrt_pos.2 hk
  apply (le_div_iff₀ hs).2
  have hprod : |√x - √k| * (√x + √k) = |x - k| := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg x) hs.le), ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hk.le]
  rw [← hprod]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg x)) (abs_nonneg _)

/-- Combine the ordered trial-energy and squared-dual estimates. The bounds
may be limsup bounds. The transfer loses a square root only on the dual
error and keeps volume before cut rate throughout. -/
theorem ordered_root_bound_of_trial_dual {Λ : Type*} (cuts : Filter Λ)
    (a trial dualSq : ℕ → Λ → ℝ) {k err dualBound : ℝ} (hk : 0 < k)
    (hdb : 0 ≤ dualBound) (ht0 : ∀ n rate, 0 ≤ trial n rate)
    (hcompare : ∀ n rate, |√(a n rate) - √(trial n rate)| ≤ 2 * √(dualSq n rate))
    (htrial : OrderedUpper cuts (fun n rate => |trial n rate - k|) err)
    (hdual : OrderedUpper cuts dualSq dualBound) :
    OrderedUpper cuts (fun n rate => |√(a n rate) - √k|) (err / √k + 2 * √dualBound) := by
  intro eps he
  have hk' := Real.sqrt_pos.2 hk
  let δ := (eps / 4)^2
  have hδ : 0 < δ := sq_pos_of_pos (by positivity)
  filter_upwards [htrial (eps * √k / 2) (by positivity), hdual δ hδ] with rate hT hD
  filter_upwards [hT, hD] with n hTn hDn
  have hs : √(dualSq n rate) ≤ √dualBound + eps / 4 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hsq := Real.sq_sqrt hdb
    dsimp [δ] at hDn
    nlinarith [mul_nonneg (Real.sqrt_nonneg dualBound) he.le]
  have ht : |√(trial n rate) - √k| ≤ err / √k + eps / 2 := by
    apply (sqrt_difference_bound (ht0 n rate) hk).trans
    calc
      _ ≤ (err + eps * √k / 2) / √k := div_le_div_of_nonneg_right hTn hk'.le
      _ = _ := by field_simp
  calc
    _ ≤ |√(a n rate) - √(trial n rate)| + |√(trial n rate) - √k| := abs_sub_le _ _ _
    _ ≤ _ := by linarith [hcompare n rate]

/-- Squaring the root comparison and removing the escape-mass factor gives
the power error for the same homogenized coefficient. -/
theorem dilute_error_of_sqrt {d : ℕ} (hd : 3 ≤ d)
    {p θ v C D γ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hθ : 1 / 2 ≤ θ) (hv : 0 ≤ v)
    (hescape : |1 - θ| ≤ D * p)
    (hroot : |√((d : ℝ) * θ * v) - √((d : ℝ) * diluteVariance d)| ≤ C * p ^ γ) :
    |v - diluteVariance d| ≤
      (2 * (C * (2 * √((d : ℝ) * diluteVariance d) + C) +
        (d : ℝ) * diluteVariance d * D) / (d : ℝ)) * p ^ γ := by
  let k := (d : ℝ) * diluteVariance d
  let a := (d : ℝ) * θ * v
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hvd : 0 < diluteVariance d := by
    unfold diluteVariance
    exact div_pos (by linarith) (mul_pos hd0 (by linarith))
  have hk : 0 ≤ k := mul_nonneg hd0.le hvd.le
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg hd0.le (by linarith)) hv
  have hpow0 := Real.rpow_nonneg hp.le γ
  have hpow1 : p ^ γ ≤ 1 := by simpa using Real.rpow_le_rpow hp.le hp1 hγ0
  have hpowp : p ≤ p ^ γ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hp hp1 hγ
  change |√a - √k| ≤ C * p ^ γ at hroot
  have hplus : √a + √k ≤ 2 * √k + C := by
    have hh := (le_abs_self (√a - √k)).trans hroot
    linarith [mul_le_mul_of_nonneg_left hpow1 hC]
  have hplus0 : 0 ≤ √a + √k := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hs : |a - k| ≤ C * (2 * √k + C) * p ^ γ := by
    calc
      |a - k| = |√a - √k| * (√a + √k) := by
        rw [← abs_of_nonneg hplus0, ← abs_mul]
        congr 1
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hk]
      _ ≤ (C * p ^ γ) * (2 * √k + C) :=
        mul_le_mul hroot hplus hplus0 (mul_nonneg hC hpow0)
      _ = _ := by ring
  have hh : (d : ℝ) * θ * (v - diluteVariance d) = (a - k) + k * (1 - θ) := by
    dsimp [a, k]
    ring
  have hmul : (d : ℝ) * θ * |v - diluteVariance d| ≤
      (C * (2 * √k + C) + k * D) * p ^ γ := by
    rw [← abs_of_nonneg (mul_nonneg hd0.le (by linarith)) , ← abs_mul, hh]
    calc
      _ ≤ |a - k| + |k * (1 - θ)| := abs_add_le _ _
      _ ≤ C * (2 * √k + C) * p ^ γ + k * (D * p) := by
        rw [abs_mul, abs_of_nonneg hk]
        exact add_le_add hs (mul_le_mul_of_nonneg_left hescape hk)
      _ ≤ _ := by
        rw [add_mul]
        have hh' : k * (D * p) ≤ k * D * p ^ γ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hpowp (mul_nonneg hk hD)
        exact add_le_add le_rfl hh'
  have hhalf : (d : ℝ) / 2 * |v - diluteVariance d| ≤ _ :=
    (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hd0.le (sub_nonneg.mpr hθ)])
      (abs_nonneg (v - diluteVariance d))).trans hmul
  have hdv := (le_div_iff₀ (half_pos hd0)).2 (by simpa [mul_comm] using hhalf)
  convert hdv using 1
  dsimp [k]
  ring

end LorentzMirror.Affine
