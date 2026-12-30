module

public import Lorentz.RankedSeedBridge.SupportPicker
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RankedSeedBridge

open Classical MeasureTheory Lorentz.BackwardMoments Lorentz.Geometry

/-- The overflow cutoff releases at most half the lower strip mean. -/
noncomputable def seedOverflowThreshold (c : ℝ) := 4 * (stripMomentConstant + 1) / c

noncomputable def seedCapConstant (c : ℝ) := 32 * seedOverflowThreshold c / c

theorem seedCapConstant_pos {c : ℝ} (hc : 0 < c) : 0 < seedCapConstant c := by
  have h := stripMomentConstant_nonneg
  unfold seedCapConstant seedOverflowThreshold
  positivity

private theorem integrable_selectedCount_for (u cap : ℕ) (μ : Measure Config)
    [IsFiniteMeasure μ] (picker : RankPicker) : Integrable (fun ω => selectedCount u cap ω picker) μ := by
  let s (i : Fin cap) := {ω | picker.selects u cap ω i}
  have hi (i : Fin cap) : Integrable ((s i).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator (measurableSet_selected u cap i picker)
  have he (ω : Config) : selectedCount u cap ω picker =
      ∑ i : Fin cap, (s i).indicator (fun _ => (1 : ℝ)) ω := by
    unfold selectedCount selectedRanks
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp [Set.indicator_apply, s]
  simp_rw [he]
  exact integrable_finsetSum _ fun i _ => hi i

/-- For a picker covering each strip crossing below the cap, any axial strip
crossing mean (ckappa_u) gives a selected mean ((c/2)kappa_u) after
discarding the entire small list on overflow. The strip mean is the
physical input, and all overflow and moment estimates are uniform. -/
theorem mean_selectedCount_ge_of_no_overflow (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ)
    (hreg : RegularOne (κ q hq) u) {c A : ℝ} (hc : 0 < c) (hA : seedCapConstant c ≤ A)
    (picker : RankPicker)
    (hcover : ∀ ω, (crossingStubs (2 ^ u / 8) ω).card ≤ rankCap q hq u A →
      stripCount u ω ≤ selectedCount u (rankCap q hq u A) ω picker)
    (hstrip : c * κ q hq u ≤ ∫ ω, stripCount u ω ∂iidLaw q hq) :
    (c / 2) * κ q hq u ≤
      ∫ ω, selectedCount u (rankCap q hq u A) ω picker ∂iidLaw q hq := by
  let μ := iidLaw q hq
  let K := κ q hq u
  let V := stripMomentConstant
  let H := seedOverflowThreshold c
  let cap := rankCap q hq u A
  have hK : 0 < K := zero_lt_one.trans_le (one_le_κ q hq u)
  have hV : 0 ≤ V := stripMomentConstant_nonneg
  have hH : 0 < H := by unfold H seedOverflowThreshold; positivity
  have hA₀ : 0 < A := (seedCapConstant_pos hc).trans_le hA
  have hpoint (ω : Config) :
      stripCount u ω ≤ selectedCount u cap ω picker +
        stripCount u ω ^ 2 / (H * K) + (H / A) * smallCount u ω := by
    have hsz : 0 ≤ selectedCount u cap ω picker := by unfold selectedCount; positivity
    have hn : 0 ≤ smallCount u ω := by unfold smallCount; positivity
    by_cases hov : (crossingStubs (2 ^ u / 8) ω).card ≤ cap
    · have hc := hcover ω hov
      have h₁ : 0 ≤ stripCount u ω ^ 2 / (H*K) := by positivity
      have h₂ : 0 ≤ (H/A) * smallCount u ω := by positivity
      linarith only [hc, h₁, h₂]
    · have hlarge : A * K ≤ smallCount u ω := (Nat.lt_of_floor_lt (lt_of_not_ge hov)).le
      have hcost : H * K ≤ (H / A) * smallCount u ω := calc
        _ = (H / A) * (A * K) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (by positivity)
      have hm : stripCount u ω ≤ stripCount u ω ^ 2 / (H * K) + H * K := by
        have hh : (stripCount u ω - H * K) * (H * K) ≤ stripCount u ω ^ 2 := by
          nlinarith [sq_nonneg (stripCount u ω - H * K), sq_nonneg (H * K)]
        have hh' := (le_div_iff₀ (mul_pos hH hK)).mpr hh
        linarith
      linarith only [hm, hcost, hsz]
  have hsel := integrable_selectedCount_for u cap μ picker
  have hsq := (integrable_stripCount_pow u 2 μ).div_const (H * K)
  have hsml := (integrable_smallCount u μ).const_mul (H / A)
  have hmean : (∫ ω, stripCount u ω ∂μ) ≤
      (∫ ω, selectedCount u cap ω picker ∂μ) +
        (∫ ω, stripCount u ω ^ 2 ∂μ) / (H*K) + (H / A) * (∫ ω, smallCount u ω ∂μ) := by
    let f (ω : Config) := selectedCount u cap ω picker
    let g (ω : Config) := stripCount u ω ^ 2 / (H * K)
    let w (ω : Config) := (H / A) * smallCount u ω
    calc
      _ ≤ ∫ ω, (f ω + g ω) + w ω ∂μ :=
        integral_mono (integrable_stripCount u μ) ((hsel.add hsq).add hsml) hpoint
      _ = (∫ ω, f ω + g ω ∂μ) + ∫ ω, w ω ∂μ := integral_add (hsel.add hsq) hsml
      _ = ((∫ ω, f ω ∂μ) + ∫ ω, g ω ∂μ) + ∫ ω, w ω ∂μ :=
        congrArg (fun x : ℝ => x + ∫ ω, w ω ∂μ) (integral_add hsel hsq)
      _ = _ := by simp only [f, g, w, integral_const_mul, integral_div]
  have hsqBound : (∫ ω, stripCount u ω ^ 2 ∂μ) / (H * K) ≤ c * K / 4 := calc
    _ ≤ (V * K^2) / (H * K) :=
      div_le_div_of_nonneg_right (mean_stripCount_sq_le q hq u hreg) (by positivity)
    _ = (V / H) * K := by field_simp
    _ ≤ _ := by
      have hh : V / H ≤ c / 4 := by
        apply (div_le_iff₀ hH).mpr
        have he : (c / 4) * H = V + 1 := by unfold H seedOverflowThreshold V; field_simp
        rw [he]
        linarith
      exact (mul_le_mul_of_nonneg_right hh hK.le).trans_eq (by ring)
  have hsmlBound : (H / A) * (∫ ω, smallCount u ω ∂μ) ≤ c * K / 4 := calc
    _ ≤ (H / A) * (8 * K) :=
      mul_le_mul_of_nonneg_left (mean_smallCount_le q hq u hreg) (by positivity)
    _ = (8 * H / A) * K := by ring
    _ ≤ _ := by
      have hh : 8 * H / A ≤ c / 4 := by
        apply (div_le_iff₀ hA₀).mpr
        have he : (c / 4) * seedCapConstant c = 8 * H := by
          unfold seedCapConstant H
          field_simp
          ring
        rw [← he]
        exact mul_le_mul_of_nonneg_left hA (by positivity)
      exact (mul_le_mul_of_nonneg_right hh hK.le).trans_eq (by ring)
  change (c / 2) * K ≤ ∫ ω, selectedCount u cap ω picker ∂μ
  linarith only [hstrip, hmean, hsqBound, hsmlBound]

theorem mean_selectedCount_support_ge (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ)
    (hreg : RegularOne (κ q hq) u) {c A : ℝ} (hc : 0 < c) (hA : seedCapConstant c ≤ A)
    (hstrip : c * κ q hq u ≤ ∫ ω, stripCount u ω ∂iidLaw q hq) :
    (c / 2) * κ q hq u ≤
      ∫ ω, selectedCount u (rankCap q hq u A) ω supportPicker ∂iidLaw q hq :=
  mean_selectedCount_ge_of_no_overflow q hq u hreg hc hA supportPicker
    (fun ω h => (selectedCount_support_of_no_overflow _ _ ω h).le) hstrip

/-- The same seed bound for the canonical infix events used by the
canonical rank switch estimates. -/
theorem mean_selectedCount_infix_ge (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ)
    (hreg : RegularOne (κ q hq) u) {c A : ℝ} (hc : 0 < c) (hA : seedCapConstant c ≤ A)
    (hstrip : c * κ q hq u ≤ ∫ ω, stripCount u ω ∂iidLaw q hq) :
    (c / 2) * κ q hq u ≤
      ∫ ω, selectedCount u (rankCap q hq u A) ω ∂iidLaw q hq :=
  mean_selectedCount_ge_of_no_overflow q hq u hreg hc hA infixPicker
    (fun ω h => (selectedCount_infix_of_no_overflow _ _ ω h).le) hstrip

/-- The axial strip mean and the fixed-rank physical probabilities
needed in the regular small-ratio regime. -/
def PhysicalInputs (q : ℝ) (hq : 0 < q ∧ q < 1) (c A L : ℝ) (picker : RankPicker) : Prop :=
  ∀ u v, u < v → RegularOne (κ q hq) u →
      A * L * (2 : ℝ) ^ (v - u) ≤ (c / 2) * κ q hq u / 2 →
      (c * κ q hq u ≤ ∫ ω, stripCount u ω ∂iidLaw q hq) ∧
      (∀ i : Fin (rankCap q hq u A),
        (iidLaw q hq).real (rankLoss u v (rankCap q hq u A) i picker) ≤
          L * (2 : ℝ) ^ (v - u) / κ q hq u) ∧
      (∀ i j : Fin (rankCap q hq u A), i ≠ j →
        (iidLaw q hq).real (rankCollision u v (rankCap q hq u A) i j picker) ≤
          L * (2 : ℝ) ^ (v - u) / κ q hq u)

/-- Only the physical strip and per-rank surgery bounds remain in the
backward comparison for this picker. -/
theorem backwardPackingBound_of_seedCover (q : ℝ) (hq : 0 < q ∧ q < 1)
    {c A L : ℝ} (hc : 0 < c) (hA : seedCapConstant c ≤ A) (hL : 0 ≤ L)
    (picker : RankPicker)
    (hcover : ∀ u ω, (crossingStubs (2 ^ u / 8) ω).card ≤ rankCap q hq u A →
      stripCount u ω ≤ selectedCount u (rankCap q hq u A) ω picker)
    (hphysical : PhysicalInputs q hq c A L picker) :
    Lorentz.ArmCollisionSums.BackwardPackingBound q hq (backwardConstant A (c / 2) L) := by
  apply backwardPackingBound_of_regular_rankBounds q hq ((seedCapConstant_pos hc).le.trans hA)
    (by positivity : 0 < c / 2) hL (picker := picker)
  intro u v huv hreg hsmall
  obtain ⟨hseed, hloss, hcollision⟩ := hphysical u v huv hreg hsmall
  exact ⟨mean_selectedCount_ge_of_no_overflow q hq u hreg hc hA picker (hcover u) hseed,
    hloss, hcollision⟩

/-- Use the physical support-based picker in the backward comparison. -/
theorem backwardPackingBound_of_supportPicker (q : ℝ) (hq : 0 < q ∧ q < 1)
    {c A L : ℝ} (hc : 0 < c) (hA : seedCapConstant c ≤ A) (hL : 0 ≤ L)
    (hphysical : PhysicalInputs q hq c A L supportPicker) :
    Lorentz.ArmCollisionSums.BackwardPackingBound q hq (backwardConstant A (c / 2) L) :=
  backwardPackingBound_of_seedCover q hq hc hA hL supportPicker
    (fun u ω h => (selectedCount_support_of_no_overflow u _ ω h).le) hphysical

/-- Use the original infix picker with the canonical switch events. -/
theorem backwardPackingBound_of_infixPicker (q : ℝ) (hq : 0 < q ∧ q < 1)
    {c A L : ℝ} (hc : 0 < c) (hA : seedCapConstant c ≤ A) (hL : 0 ≤ L)
    (hphysical : PhysicalInputs q hq c A L infixPicker) :
    Lorentz.ArmCollisionSums.BackwardPackingBound q hq (backwardConstant A (c / 2) L) :=
  backwardPackingBound_of_seedCover q hq hc hA hL infixPicker
    (fun u ω h => (selectedCount_infix_of_no_overflow u _ ω h).le) hphysical

end Lorentz.RankedSeedBridge
