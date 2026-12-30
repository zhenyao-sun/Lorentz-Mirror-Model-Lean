import LorentzMirror.Affine.RetainedFacePairBudget
import LorentzMirror.Affine.Depth
import LorentzMirror.Escape.Retention.ClippedProbeLogScales
import LorentzMirror.Moments.PhysicalFaceDensity

open Filter
open scoped Topology Classical BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments Retention CutVolume ClippedProbeScale

/-- The actual face denominator is the number of transverse labels.
A per-cell loss of at most one quarter of those labels leaves at
least half the face for the shared-port test. -/
theorem physicalFace_half_ports {d B : ℕ} [NeZero B] {V : CutVolume d}
    {ω : Environment d} {mark : Site d → Bool} {cells : Finset (Site d)}
    (X : PhysicalCellMeans V ω mark B cells) (loss : ℕ) (hl : X.HasFaceLoss loss)
    (hsmall : 4*loss ≤ B^(d-1)) :
    (∀ (i j : cells) a, ((B^(d-1) : ℕ) : ℝ)/2 ≤ (X.sharedPorts i j a).card) ∧
    (∀ (i : cells) a, ((B^(d-1) : ℕ) : ℝ)/2 ≤ (V.completeFacePorts ω (X.inside i) a).card) := by
  have hhalf : B^(d-1) ≤ 2*(B^(d-1)-2*loss) := by omega
  have hhalfR : ((B^(d-1) : ℕ) : ℝ) ≤ 2 * ((B^(d-1)-2*loss : ℕ) : ℝ) := by
    exact_mod_cast hhalf
  constructor
  · intro i j a
    have hc : ((B^(d-1)-2*loss : ℕ) : ℝ) ≤ (X.sharedPorts i j a).card := by
      exact_mod_cast X.sharedPorts_of_faceLoss hl i j a
    linarith
  · intro i a
    have hc : ((B^(d-1)-2*loss : ℕ) : ℝ) ≤ (V.completeFacePorts ω (X.inside i) a).card := by
      exact_mod_cast X.outerPorts_of_faceLoss hl i a
    linarith

/-- On the stipulated least-odd box scale the face denominator gives
at least two powers of the density in dimension at least three. -/
theorem inverse_kineticFace_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hH : 1 ≤ logDensity p) (n : ℕ) :
    1 / (((box p)^(n+2) : ℕ) : ℝ) ≤ p^2 := by
  have h : 1 ≤ p * (box p : ℝ) := (one_le_pow₀ hH).trans (box_mul_bounds hp).1
  have hB : (1 : ℝ) ≤ box p := h.trans (mul_le_of_le_one_left (by positivity) hp1)
  have h2 : (box p : ℝ)^2 ≤ (box p : ℝ)^(n+2) := pow_le_pow_right₀ hB (by omega)
  push_cast
  apply (div_le_iff₀ (by positivity : 0 < (box p : ℝ)^(n+2))).mpr
  calc
    1 ≤ (p * (box p : ℝ))^2 := one_le_pow₀ h
    _ = p^2 * (box p : ℝ)^2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

/-- The integer search cutoff (\lfloor B/4\rfloor) fits the common
inspection envelope and is nondegenerate at the actual dilute scale. -/
theorem kinetic_quarter_bounds {p : ℝ} (hp : 0 < p) (hp8 : p ≤ 1/8)
    (hH : 1 ≤ logDensity p) : 1 < box p / 4 ∧ box p / 4 ≤ box p := by
  have h : 1 ≤ p * (box p : ℝ) := (one_le_pow₀ hH).trans (box_mul_bounds hp).1
  have hlo : (8 : ℝ) ≤ box p := by
    have hpB := mul_le_mul_of_nonneg_right hp8 (show (0 : ℝ) ≤ box p by positivity)
    linarith
  have hnat : 8 ≤ box p := by exact_mod_cast hlo
  omega

/-- The elementary single-cell loss obtained by summing slices is
below one quarter of the actual face when the density is small. -/
theorem eventually_sliceLoss_quarter (n : ℕ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      4 * (⌊p^(1/20 : ℝ) * (box p : ℝ)⌋₊ * (box p)^n) ≤ (box p)^(n+1) := by
  have hlim : Tendsto (fun p : ℝ => p^(1/20 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuous_rpow_const (show 0 ≤ (1/20 : ℝ) by norm_num)).continuousAt (x := 0)
    simpa only [Real.zero_rpow (by norm_num : (1/20 : ℝ) ≠ 0)] using hc.mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4)),
    self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with p hp4 hp
  have hfloor := Nat.floor_le (show 0 ≤ p^(1/20 : ℝ) * (box p : ℝ) from mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hp).le _) (by positivity))
  have hF : 4*⌊p^(1/20 : ℝ) * (box p : ℝ)⌋₊ ≤ box p := by
    have hh := mul_le_mul_of_nonneg_right hp4.le (show (0 : ℝ) ≤ box p by positivity)
    exact_mod_cast (show (4 : ℝ) * (⌊p^(1/20 : ℝ) * (box p : ℝ)⌋₊ : ℝ) ≤ box p by linarith)
  rw [← mul_assoc, pow_succ']
  exact Nat.mul_le_mul_right _ hF

end LorentzMirror.Affine.Raw
