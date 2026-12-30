module

public import Lorentz.Transport.LocalComparison
public import Lorentz.ScaleParameterEnergy
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Lorentz.Transport

open ScaleParameterBudget Exposure ArmCollisionSums MeasureTheory Filter Network Network.PhysicalEnergy
open scoped ENNReal Topology

/-- A physical region of radius `W*L` meets at most `((2*W+5)*L/d)^2`
retained tiles of the prescribed center grid. The bound is uniform in
its center and includes the tile radius. -/
theorem chosenRegionTiles_card_le (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ) (j : ℕ)
    (anchor center : Vertex) (tile : Center q hq n j → NominationTile)
    (window : Finset (Center q hq n j)) (region : Finset Vertex) {W L : ℝ}
    (hW : 0 ≤ W) (hL : mesh q hq n j ≤ L)
    (hregion : ∀ x ∈ region, dist center.toPoint x.toPoint ≤ W * L)
    (htile : ∀ (i : Center q hq n j) x, x ∈ (tile i).sites →
      dist (tileCenter anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ mesh q hq n j) :
    ((resamplingRegionTiles window tile region).card : ℝ) ≤
      ((2 * W + 5) * (L / mesh q hq n j)) ^ 2 := by
  classical
  let d := mesh q hq n j
  let σ := 20 * d
  let R := ⌈(W * L + d) / σ⌉₊
  let X := passageGridIndices (((center.1 : ℝ) - anchor.1) / σ) R
  let Y := passageGridIndices (((center.2 : ℝ) - anchor.2) / σ) R
  have hd : 0 < d := by unfold d mesh; positivity
  have hσ : 0 < σ := by unfold σ; positivity
  have hpos : 0 < L := hd.trans_le hL
  have hratio : 1 ≤ L / d := (le_div_iff₀ hd).mpr (by simpa using hL)
  have hcover : (resamplingRegionTiles window tile region).card ≤ (X ×ˢ Y).card := by
    apply Finset.card_le_card_of_injOn (fun i : Center q hq n j => i.val)
    · intro i hi
      have hw := (Finset.mem_filter.mp hi).2
      obtain ⟨x, hx⟩ := hw
      obtain ⟨ht, hr⟩ := Finset.mem_inter.mp hx
      have hn := dist_triangle (tileCenter anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint center.toPoint
      have hnear : dist (tileCenter anchor (selectedMeshIndex q hq n j) i.val).toPoint center.toPoint ≤ W * L + d := by
        rw [dist_comm x.toPoint] at hn
        linarith only [hn, htile i x ht, hregion x hr]
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hnear
      have hx₁ : |(anchor.1 : ℝ) + σ * i.val.1 - center.1| ≤ W * L + d := by
        simpa [tileCenter, Vertex.toPoint, σ, d, mesh] using hnear.1
      have hx₂ : |(anchor.2 : ℝ) + σ * i.val.2 - center.2| ≤ W * L + d := by
        simpa [tileCenter, Vertex.toPoint, σ, d, mesh] using hnear.2
      have hi' (a c u : ℝ) (hu : |a + σ * u - c| ≤ W * L + d) :
          |u - (c - a) / σ| ≤ R := by
        calc
          _ = |a + σ * u - c| / σ := by
            have he : u - (c - a) / σ = (a + σ * u - c) / σ := by field_simp; ring
            rw [he, abs_div, abs_of_pos hσ]
          _ ≤ (W * L + d) / σ := div_le_div_of_nonneg_right hu hσ.le
          _ ≤ _ := Nat.le_ceil _
      exact Finset.mem_product.mpr ⟨(mem_passageGridIndices _ _ _).mpr (hi' _ _ _ hx₁),
        (mem_passageGridIndices _ _ _).mpr (hi' _ _ _ hx₂)⟩
    · intro i _ k _ h
      exact Subtype.val_injective h
  have hR : (R : ℝ) ≤ W * (L / d) + 2 := by
    have hn : 0 ≤ (W * L + d) / σ := by positivity
    have hceil := Nat.ceil_lt_add_one hn
    have hquot : (W * L + d) / σ = (W * (L / d) + 1) / 20 := by
      unfold σ
      field_simp
    have hb : 0 ≤ W * (L / d) := mul_nonneg hW (zero_le_one.trans hratio)
    change (R : ℝ) < (W * L + d) / σ + 1 at hceil
    rw [hquot] at hceil
    exact le_of_lt (by linarith only [hceil, hb])
  have hcount : ((2 * R + 1 : ℕ) : ℝ) ≤ (2 * W + 5) * (L / d) := by
    push_cast
    linarith only [hR, hratio]
  have ht := Nat.mul_le_mul (passageGridIndices_card_le (((center.1 : ℝ) - anchor.1) / σ) R)
    (passageGridIndices_card_le (((center.2 : ℝ) - anchor.2) / σ) R)
  rw [Finset.card_product] at hcover
  have hc : (resamplingRegionTiles window tile region).card ≤ (2 * R + 1) ^ 2 := by
    simpa [pow_two] using hcover.trans ht
  exact (by exact_mod_cast hc : _ ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 2).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hcount 2)

/-- On the selected time-dependent scale, the local potential-center mean
is bounded by `(2*W+5)^2 M^12`. This is the actual grid count multiplied
by the lifetime survival probability. -/
theorem chosenRegionTiles_mean_le (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ) (j : ℕ)
    (anchor center : Vertex) (tile : Center q hq n j → NominationTile)
    (window : Finset (Center q hq n j)) (region : Finset Vertex) {W s : ℝ}
    (hW : 0 ≤ W) (hs : 0 ≤ s) (hM : 1 ≤ moderate q hq n j)
    (hregion : ∀ x ∈ region, dist center.toPoint x.toPoint ≤ W * blockSide q hq n j s)
    (htile : ∀ (i : Center q hq n j) x, x ∈ (tile i).sites →
      dist (tileCenter anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ mesh q hq n j) :
    ((resamplingRegionTiles window tile region).card : ℝ) * Real.exp (-s) ≤
      (2 * W + 5) ^ 2 * (moderate q hq n j) ^ 12 := by
  let d := mesh q hq n j
  let M := moderate q hq n j
  let L := blockSide q hq n j s
  have hd : 0 < d := by unfold d mesh; positivity
  have hl : L = M ^ 6 * (d * Real.exp (s / 2)) := rfl
  have h₁ : 1 ≤ Real.exp (s / 2) := Real.one_le_exp (by positivity)
  have h₂ : 1 ≤ M ^ 6 := one_le_pow₀ hM
  have hL : d ≤ L := by
    rw [hl]
    calc
      d ≤ d * Real.exp (s / 2) := le_mul_of_one_le_right hd.le h₁
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h₂
  have he : Real.exp (s / 2) ^ 2 * Real.exp (-s) = 1 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    rw [show s / 2 + s / 2 + -s = 0 by ring, Real.exp_zero]
  calc
    _ ≤ ((2 * W + 5) * (L / d)) ^ 2 * Real.exp (-s) := mul_le_mul_of_nonneg_right
      (chosenRegionTiles_card_le q hq n j anchor center tile window region hW hL hregion htile) (Real.exp_pos _).le
    _ = _ := by
      rw [hl, show M ^ 6 * (d * Real.exp (s / 2)) / d = M ^ 6 * Real.exp (s / 2) by field_simp]
      change _ = (2 * W + 5) ^ 2 * M ^ 12
      calc
        _ = (2 * W + 5) ^ 2 * M ^ 12 * (Real.exp (s / 2) ^ 2 * Real.exp (-s)) := by ring
        _ = _ := by rw [he, mul_one]

/-- The local count test is exponentially rare on the very same energy law
used in the circuit drift. Only the geometry of the nomination tile sites
is required for this count estimate. -/
theorem chosenEnergy_regionalActiveCount_tail {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
    (input : EnergyInput q hq n j) (center : Vertex) (region : Finset Vertex) {W s : ℝ}
    (hW : 0 ≤ W) (hs : 0 ≤ s) (hstart : startTime q hq n j ≤ s)
    (hM : 2 ≤ moderate q hq n j) (hbudget : 4 * (2 * W + 5) ^ 2 ≤ (moderate q hq n j) ^ 2)
    (hregion : ∀ x ∈ region, dist center.toPoint x.toPoint ≤ W * blockSide q hq n j s)
    (htile : ∀ (i : Center q hq n j) x, x ∈ (input.tile i).sites →
      dist (tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ mesh q hq n j) :
    (input.law s) {a | ⌈(moderate q hq n j) ^ 14⌉₊ ≤ (a.active ∩ region).card} ≤
      ENNReal.ofReal (Real.exp (-((moderate q hq n j) ^ 2))) := by
  classical
  let M := moderate q hq n j
  let k := ⌈M^14⌉₊
  have hm : 1 ≤ M := by linarith only [hM]
  have hm₀ : 0 < M := by linarith only [hM]
  have hM12 : 4 ≤ M^12 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hM 12
    norm_num at h
    linarith only [h]
  have hsmall : M^2 ≤ M^14 / 4 := by
    have h := mul_le_mul_of_nonneg_left hM12 (sq_nonneg M)
    nlinarith only [h]
  have hmean := chosenRegionTiles_mean_le q hq n j input.anchor center input.tile Finset.univ region
    hW hs hm hregion htile
  have hmean' : ((resamplingRegionTiles Finset.univ input.tile region).card : ℝ) * Real.exp (-s) ≤ M^14 / 4 := by
    have h := mul_le_mul_of_nonneg_right hbudget (pow_nonneg hm₀.le 12)
    nlinarith only [hmean, h]
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := (by norm_num : (1 / 2 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
  have hk : M^14 ≤ (k : ℝ) := Nat.le_ceil _
  have hkk : (1 / 2 : ℝ) * M^14 ≤ (k : ℝ) * Real.log 2 := by
    rw [mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul hk hlog (by norm_num) (by positivity)
  have hb : ((resamplingRegionTiles Finset.univ input.tile region).card : ℝ) * Real.exp (-s) + M ^ 2 ≤
    (k : ℝ) * Real.log 2 := by linarith only [hsmall, hmean', hkk]
  let inside := square input.anchor (energyRadius n j)
  let distance := centerDistance q hq n input.anchor j
  let g := proximity q hq n j
  let α := alpha q hq n j
  let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ distance g
    (startTime q hq n j) s α
  have hsample : Measurable sample := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _
    hstart (proximity_mono q hq n hm₀) (proximity_nonneg q hq n hm₀ s) (alpha_nonneg q hq n j)
  let law := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
  change law.map sample {a | k ≤ (a.active ∩ region).card} ≤ ENNReal.ofReal (Real.exp (-M ^ 2))
  rw [Measure.map_apply hsample ((Set.to_countable _).measurableSet)]
  exact finiteExposureLaw_sampledActiveRegion_exp_tail input.sites inside region input.exterior input.tile q hq
    input.mass input.cap Finset.univ distance g (startTime q hq n j) s α hs k (M ^ 2) hb

/-- The logarithmic cost of a patch whose radius is bounded in mesh units
by the selected square side is at most a fixed multiple of M. This bound
also applies when the physical resampling box is larger than the cut. -/
theorem chosenLocal_patchLog_eventually (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
    (h : Filter.Tendsto (fun j => packing q hq n j / heightBudget (n j)) Filter.atTop Filter.atTop)
    {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ j in Filter.atTop, ∀ m : ℕ, (m : ℝ) ≤ A * (finalSide n j / mesh q hq n j) →
      6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24 ≤
        (6 * Real.log (2 * A + 5) + 30) * moderate q hq n j := by
  have hm := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hl := logSide_div_mesh_div_moderate_tendsto q hq n h
  filter_upwards [hm.eventually_ge_atTop 1, lastIndex_eventually q hq n h,
    hl.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with j hM hj hlog m hmR
  let d := mesh q hq n j
  let R := finalSide n j
  let M := moderate q hq n j
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hd : 0 < d := by unfold d mesh; positivity
  have hdR : d ≤ R := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    ((meshIndex_le (selectedIndex q hq n j) M).trans hj.1.le)
  have hratio : 1 ≤ R/d := (one_le_div hd).mpr hdR
  have hc : 0 < 2 * A + 5 := by linarith only [hA]
  have hg : 0 ≤ 6 * Real.log (2 * A + 5) + 24 := by
    have := Real.log_nonneg (by linarith only [hA] : 1 ≤ 2 * A + 5)
    positivity
  have harg : (((2 * (m + 2) : ℕ) : ℝ) + 1) ≤ (2 * A + 5) * (R / d) := by
    push_cast
    linarith only [hmR, hratio]
  calc
    _ ≤ 6 * Real.log ((2 * A + 5) * (R / d)) + 24 := by
      have h := Real.log_le_log (by positivity) harg
      linarith only [h]
    _ = (6 * Real.log (2 * A + 5) + 24) + 6 * Real.log (R / d) := by
      rw [Real.log_mul hc.ne' (zero_lt_one.trans_le hratio).ne']
      ring
    _ ≤ (6 * Real.log (2 * A + 5) + 24) * M + 6 * M := by
      have ht : Real.log (R / d) ≤ M := by
        have hl' : Real.log (R / d) / M ≤ 1 := hlog
        simpa using (div_le_iff₀ hM₀).mp hl'
      exact add_le_add (le_mul_of_one_le_right hg hM) (mul_le_mul_of_nonneg_left ht (by norm_num))
    _ = _ := by
      change _ = (6 * Real.log (2 * A + 5) + 30) * M
      ring

/-- Round the time-dependent resampling side upward to an integer number
of coarse mesh intervals. Centers then align with the physical grid. -/
noncomputable def chosenResamplingStep (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
    (j : ℕ) (s : ℝ) : ℕ := max 1 ⌈blockSide q hq n j s / mesh q hq n j⌉₊

noncomputable def chosenResamplingPhysicalStep (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
    (j : ℕ) (s : ℝ) : ℕ := 2 ^ selectedMeshIndex q hq n j * chosenResamplingStep q hq n j s

theorem chosenResamplingPhysicalStep_pos (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
    (j : ℕ) (s : ℝ) : 0 < chosenResamplingPhysicalStep q hq n j s := by
  unfold chosenResamplingPhysicalStep chosenResamplingStep
  exact Nat.mul_pos (by positivity) (zero_lt_one.trans_le (le_max_left _ _))

/-- Rounded resampling centers cover the required length scale. The loss
from rounding is at most one mesh interval. -/
theorem chosenResamplingPhysicalStep_bounds (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
    (j : ℕ) (s : ℝ) (hL : mesh q hq n j ≤ blockSide q hq n j s) :
    blockSide q hq n j s ≤ (chosenResamplingPhysicalStep q hq n j s : ℝ) ∧
      (chosenResamplingPhysicalStep q hq n j s : ℝ) ≤
        blockSide q hq n j s + mesh q hq n j := by
  let d := mesh q hq n j
  let L := blockSide q hq n j s
  have hd : 0 < d := by unfold d mesh; positivity
  have hl : 0 ≤ L / d := div_nonneg (hd.le.trans hL) hd.le
  have hge : L / d ≤ (chosenResamplingStep q hq n j s : ℝ) := by
    unfold chosenResamplingStep
    push_cast
    exact (Nat.le_ceil _).trans (le_max_right _ _)
  have hle : (chosenResamplingStep q hq n j s : ℝ) ≤ L / d + 1 := by
    unfold chosenResamplingStep
    push_cast
    exact max_le (by linarith only [hl]) (Nat.ceil_lt_add_one hl).le
  have he : (chosenResamplingPhysicalStep q hq n j s : ℝ) = d * (chosenResamplingStep q hq n j s : ℝ) := by
    unfold chosenResamplingPhysicalStep d mesh
    push_cast
    rfl
  change L ≤ _ ∧ _ ≤ L + d
  rw [he]
  refine ⟨by simpa only [mul_comm] using (div_le_iff₀ hd).mp hge, ?_⟩
  have hb := mul_le_mul_of_nonneg_left hle hd.le
  rw [mul_add, mul_one, show d * (L / d) = L by field_simp] at hb
  exact hb

/-- The physical box center and the actual coarse cell index agree after
rounding to the center grid used to define the weak connections. -/
theorem chosenResamplingAnchor_cell (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ) (j : ℕ)
    (s : ℝ) (anchor box : Vertex) :
    Network.PhysicalGrid.cellOf anchor (energyGeometry q hq n anchor j).mesh
      (anchor + resamplingBoxAnchor (chosenResamplingPhysicalStep q hq n j s) box) =
    resamplingBoxAnchor (chosenResamplingStep q hq n j s) box := by
  let d : ℤ := 2 ^ selectedMeshIndex q hq n j
  have hd : d ≠ 0 := by unfold d; positivity
  let step := chosenResamplingStep q hq n j s
  change Network.PhysicalGrid.cellOf anchor d
    (anchor + resamplingBoxAnchor (chosenResamplingPhysicalStep q hq n j s) box) = _
  have hs : (chosenResamplingPhysicalStep q hq n j s : ℤ) = d * (step : ℤ) := by
    unfold chosenResamplingPhysicalStep d step
    push_cast
    rfl
  ext <;> simp [Network.PhysicalGrid.cellOf, Network.PhysicalGrid.cellCoord, resamplingBoxAnchor, hs, step,
    mul_assoc, Int.mul_ediv_cancel_left _ hd]

/-- All physical charges supported within a fixed multiple of the selected
box side admit bounded overlap, including with a translated grid origin. -/
theorem chosenResamplingPhysical_overlap_le (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ) (j : ℕ)
    (s : ℝ) (anchor point : Vertex) (boxes : Finset Vertex) (radius : ℕ)
    (hL : mesh q hq n j ≤ blockSide q hq n j s) :
    ((boxes.filter fun b => dist (anchor + resamplingBoxAnchor
      (chosenResamplingPhysicalStep q hq n j s) b).toPoint point.toPoint ≤
        (radius : ℝ) * blockSide q hq n j s).card) ≤ (2 * radius + 1) ^ 2 := by
  let step := chosenResamplingPhysicalStep q hq n j s
  have hs : 0 < step := chosenResamplingPhysicalStep_pos q hq n j s
  have hlen := (chosenResamplingPhysicalStep_bounds q hq n j s hL).1
  have hsub : (boxes.filter fun b => dist (anchor + resamplingBoxAnchor step b).toPoint point.toPoint ≤
      (radius : ℝ) * blockSide q hq n j s) ⊆
      boxes.filter (fun b => point - anchor ∈ square (resamplingBoxAnchor step b) (radius * step)) := by
    intro b hb
    obtain ⟨hb, hd⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨hb, ?_⟩
    have he : dist (anchor + resamplingBoxAnchor step b).toPoint point.toPoint ≤
        (radius : ℝ) * (step : ℝ) := hd.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at he
    have h₁ : |(anchor.1 + (resamplingBoxAnchor step b).1 - point.1 : ℤ)| ≤ (radius * step : ℕ) := by
      exact_mod_cast (by simpa [Vertex.toPoint, Int.cast_add, Int.cast_sub, Nat.cast_mul] using he.1 :
        |(anchor.1 : ℝ) + ((resamplingBoxAnchor step b).1 : ℝ) - point.1| ≤ (radius : ℝ) * step)
    have h₂ : |(anchor.2 + (resamplingBoxAnchor step b).2 - point.2 : ℤ)| ≤ (radius * step : ℕ) := by
      exact_mod_cast (by simpa [Vertex.toPoint, Int.cast_add, Int.cast_sub, Nat.cast_mul] using he.2 :
        |(anchor.2 : ℝ) + ((resamplingBoxAnchor step b).2 : ℝ) - point.2| ≤ (radius : ℝ) * step)
    obtain ⟨hl₁, hr₁⟩ := abs_le.mp h₁
    obtain ⟨hl₂, hr₂⟩ := abs_le.mp h₂
    rw [mem_square]
    change _ ≤ point.1 - anchor.1 ∧ point.1 - anchor.1 ≤ _ ∧ _ ≤ point.2 - anchor.2 ∧ point.2 - anchor.2 ≤ _
    omega
  exact (Finset.card_le_card hsub).trans (resamplingBox_overlap_le boxes step radius hs (point - anchor))

/-- Summing the actual grid-extension terms over chosen resampling boxes
has a uniform bound when the patch reaches at most the smaller of the
resampling side and the cut side, up to a fixed enlargement. -/
theorem chosenResampling_additive_budget_sum_le (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
    (j : ℕ) (s : ℝ) (anchor : Vertex) (boxes : Finset Vertex) (m : ℕ) {A : ℝ}
    (hboxes : ∀ b ∈ boxes, resamplingBoxAnchor (chosenResamplingPhysicalStep q hq n j s) b ∈
      square 0 (energyRadius n j + chosenResamplingPhysicalStep q hq n j s))
    (hclip : (m + 2 : ℕ) * mesh q hq n j ≤ A * min (energyGeometry q hq n anchor j).side
      (chosenResamplingPhysicalStep q hq n j s : ℝ)) :
    (∑ _b ∈ boxes,
      ((2 * ((2 * (2 * (m + 2)) : ℕ) + 1) * (2 * (2 * (m + 2)) : ℕ) : ℝ) + 4) *
        (mesh q hq n j / (energyGeometry q hq n anchor j).side)^2) ≤ 49 * 44 * A ^ 2 := by
  let step := chosenResamplingPhysicalStep q hq n j s
  let r := energyRadius n j
  let R := (energyGeometry q hq n anchor j).side
  let d := mesh q hq n j
  let p : ℝ := (m + 2 : ℕ)
  have hr : 0 < r := by unfold r energyRadius; positivity
  have hs := chosenResamplingPhysicalStep_pos q hq n j s
  have hR : 0 < R := (energyGeometry q hq n anchor j).side_pos
  have hrR : (r : ℝ) ≤ R := by
    change (r : ℝ) ≤ 2 * (r : ℝ) + 1
    linarith only [Nat.cast_nonneg (α := ℝ) r]
  have hd : 0 < d := by unfold d mesh; positivity
  have hpc : p = (m : ℝ) + 2 := by unfold p; push_cast; rfl
  have hp : 1 ≤ p := by rw [hpc]; linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hsum := resamplingBox_area_charge_le boxes step r hs hr hboxes
  have hcost : ((2 * ((2 * (2 * (m + 2)) : ℕ) + 1) * (2 * (2 * (m + 2)) : ℕ) : ℝ) + 4) ≤
      44 * p ^ 2 := by
    push_cast
    rw [← hpc]
    change 2 * (2 * (2 * p) + 1) * (2 * (2 * p)) + 4 ≤ _
    nlinarith only [hp, mul_nonneg (show 0 ≤ p by linarith only [hp]) (sub_nonneg.mpr hp)]
  have hclip' : p * d / R ≤ A * min 1 (step / R) := by
    apply (div_le_div_of_nonneg_right hclip hR.le).trans_eq
    rw [mul_div_assoc, ← min_div_div_right hR.le, div_self hR.ne']
  have hp' : 0 ≤ p * d / R := by positivity
  have hsratio : (step : ℝ) / R ≤ (step : ℝ) / r :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hr) hrR
  have hsq : min 1 (step / R) ^ 2 ≤ min 1 ((step / r : ℝ) ^ 2) := by
    by_cases hh : (step : ℝ) / r ≤ 1
    · have h := pow_le_pow_left₀ (by positivity : 0 ≤ (step : ℝ) / R) hsratio 2
      rw [min_eq_right (hsratio.trans hh), min_eq_right (by simpa using pow_le_pow_left₀ (by positivity) hh 2)]
      exact h
    · have hx : 1 ≤ ((step : ℝ) / r) ^ 2 := one_le_pow₀ (le_of_not_ge hh)
      rw [min_eq_left hx]
      simpa using pow_le_pow_left₀ (by positivity : 0 ≤ min 1 ((step : ℝ) / R)) (min_le_left _ _) 2
  have hterm : ((2 * ((2 * (2 * (m + 2)) : ℕ) + 1) * (2 * (2 * (m + 2)) : ℕ) : ℝ) + 4) *
      (d / R)^2 ≤ (44 * A^2) * min 1 ((step / r : ℝ) ^ 2) := by
    calc
      _ ≤ (44 * p^2) * (d / R)^2 := mul_le_mul_of_nonneg_right hcost (sq_nonneg _)
      _ = 44 * (p*d/R)^2 := by ring
      _ ≤ 44 * (A * min 1 (step / R))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp' hclip' _) (by norm_num)
      _ = (44 * A^2) * (min 1 (step / R))^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  calc
    _ ≤ ∑ _b ∈ boxes, (44 * A^2) * min 1 ((step / r : ℝ)^2) := Finset.sum_le_sum fun _ _ => hterm
    _ ≤ (44 * A^2) * 49 := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- The regional ordinary energies overlap at most twice the physical box
multiplicity, since each keyed wire has only two endpoints. The bound is
against the actual subtracted energy of 04b. -/
theorem chosenResampling_totalRegionalOrdinary_le {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
    (input : EnergyInput q hq n j) (s : ℝ) (boxes : Finset Vertex) (radius : ℕ)
    (region : Vertex → Finset Vertex) (a : SquareSample (square input.anchor (energyRadius n j)))
    (hL : mesh q hq n j ≤ blockSide q hq n j s)
    (hregion : ∀ b ∈ boxes, ∀ x ∈ region b, dist (input.anchor + resamplingBoxAnchor
      (chosenResamplingPhysicalStep q hq n j s) b).toPoint x.toPoint ≤ (radius : ℝ) * blockSide q hq n j s) :
    (∑ b ∈ boxes, reducedRegionalOrdinaryEnergy (energyGeometry q hq n input.anchor j)
      input.exterior (region b) a) ≤
      (2 * (((2 * radius + 1 : ℕ) : ℝ) ^ 2)) *
        D (energyGeometry q hq n input.anchor j) (inside := square input.anchor (energyRadius n j))
          (active := a.active) (a.field input.exterior) := by
  classical
  let inside := square input.anchor (energyRadius n j)
  let geo := energyGeometry q hq n input.anchor j
  let ω := a.field input.exterior
  let step := chosenResamplingPhysicalStep q hq n j s
  let near (b : Vertex) (v : Vertex) : Prop := dist (input.anchor + resamplingBoxAnchor step b).toPoint v.toPoint ≤
    (radius : ℝ) * blockSide q hq n j s
  let bound : ℝ := ((2 * radius + 1 : ℕ) : ℝ)^2
  let cost (axis : Bool) (e : ExposedWire.Wires inside a.active ω) : ℝ :=
    let p := ExposedWire.endEquiv ω (e, false)
    let w := reducedResamplingWire (G := Vertex) inside (resamplingBoundaryLabel geo axis) (stableWireKey p ω)
    w.weight * w.step (commonPhysicalLabel geo (minimizer (active := a.active) geo axis ω)) ^ 2
  have hn (axis : Bool) (e : ExposedWire.Wires inside a.active ω) : 0 ≤ cost axis e :=
    mul_nonneg (Wire.weight_nonneg _) (sq_nonneg _)
  have henergy (axis : Bool) : (∑ e, cost axis e) ≤ subtracted geo axis ω
      (minimizer (inside := inside) (active := a.active) geo axis ω) := by
    let w := commonPhysicalLabel geo (minimizer (inside := inside) (active := a.active) geo axis ω)
    have hrep : (∑ e, cost axis e) = energy (fun k : reducedResamplingKeys inside a.active ω =>
        reducedResamplingWire inside (resamplingBoundaryLabel geo axis) k.val) w := by
      rw [reducedResamplingEnergy_eq_exposed_sum]
      exact Finset.sum_congr rfl (fun e _ => reducedResamplingWire_energy_at_key _ ω _ w)
    rw [hrep]
    apply le_trans _ (physical_minimizer_reduced_le_subtracted geo axis ω)
    rw [physicalResamplingGraph, energy_join]
    exact le_add_of_nonneg_left (energy_nonneg _ _)
  have h₁ (v : Vertex) (c : ℝ) (hc : 0 ≤ c) :
      (∑ b ∈ boxes, if near b v then c else 0) ≤ bound * c := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hc
    unfold bound near step
    exact_mod_cast (chosenResamplingPhysical_overlap_le q hq n j s input.anchor v boxes radius hL)
  have hnear (b : Vertex) (hb : b ∈ boxes) (e : ExposedWire.Wires inside a.active ω)
      (h : endInRegion (region b) (tailVertex ω e) ∨ endInRegion (region b) (headVertex ω e)) :
      near b (ExposedWire.endEquiv ω (e, false)).dart.tail ∨
        near b ((ExposedWire.endEquiv ω (e, false)).other ω).dart.tail := by
    rw [(physical_wireEnds ω e).1, (physical_wireEnds ω e).2] at h
    have ht (p : WireEnd inside a.active) (hp : endInRegion (region b) (ExposedWire.endVertex p)) :
        near b p.dart.tail := by
      have hm : p.dart.tail ∈ region b := by
        by_cases hi : p.dart.tail ∈ inside
        · simpa [ExposedWire.endVertex, hi, endInRegion, ExposedWire.activeLocation] using hp
        · simp [ExposedWire.endVertex, hi, endInRegion] at hp
      exact hregion b hb _ hm
    exact h.imp (ht _) (ht _)
  unfold reducedRegionalOrdinaryEnergy D
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro axis _
  rw [Finset.sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (henergy axis) (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  let p := ExposedWire.endEquiv ω (e, false)
  let c := cost axis e
  calc
    _ ≤ ∑ b ∈ boxes, ((if near b p.dart.tail then c else 0) + (if near b (p.other ω).dart.tail then c else 0)) := by
      apply Finset.sum_le_sum
      intro b hb
      change (if endInRegion (region b) (tailVertex ω e) ∨ endInRegion (region b) (headVertex ω e) then c else 0) ≤ _
      have hc : 0 ≤ c := hn axis e
      by_cases ha : endInRegion (region b) (tailVertex ω e) ∨ endInRegion (region b) (headVertex ω e)
      · have hh : near b p.dart.tail ∨ near b (p.other ω).dart.tail := hnear b hb e ha
        rcases hh with hl | hr
        · by_cases hr : near b (p.other ω).dart.tail <;> simp [ha, hl, hr, hc]
        · by_cases hl : near b p.dart.tail <;> simp [ha, hl, hr, hc]
      · rw [ite_eq_right ha]
        apply add_nonneg <;> split_ifs <;> first | exact hc | exact le_rfl
    _ ≤ (2 * bound) * c := by
      rw [Finset.sum_add_distrib]
      linarith only [h₁ p.dart.tail c (hn axis e), h₁ (p.other ω).dart.tail c (hn axis e)]

/-- The two local mesh sums have bounded overlap in the common coarse
network. Choosing centers on the rounded grid makes both the grid-wire
anchor and the weak-connection anchor exact integer coordinates. -/
theorem chosenResampling_grid_connection_overlap_le {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
    (input : EnergyInput q hq n j) (s : ℝ) (boxes : Finset Vertex) (axis : Bool) (m J : ℕ)
    (u : Vertex ⊕ square input.anchor (energyRadius n j) → ℝ)
    (hpatch : 5 * (m + 2) ≤ J * chosenResamplingStep q hq n j s) :
    let inside := square input.anchor (energyRadius n j)
    let geo := energyGeometry q hq n input.anchor j
    let center (b : Vertex) := resamplingBoxAnchor (chosenResamplingStep q hq n j s) b
    (∑ b ∈ boxes, (2 * regionalResamplingGridEnergy geo axis inside (center b) (m + 2) u +
      regionalResamplingConnections geo (square (center b) (m + 2)) u)) ≤
      (2 * (((2 * J + 1 : ℕ) : ℝ)^2)) *
        energy (fullResamplingBase (physicalResamplingCoarse (inside := inside) geo axis)
          (fun a : inside => Network.PhysicalGrid.cellOf geo.origin geo.mesh a.val) geo.weak geo.weak_nonneg) u := by
  classical
  dsimp only
  let inside := square input.anchor (energyRadius n j)
  let geo := energyGeometry q hq n input.anchor j
  let step := chosenResamplingStep q hq n j s
  let center := resamplingBoxAnchor step
  let grid := fun k : Network.PhysicalGrid.Key => Network.PhysicalGrid.coarseWire (cells geo inside) axis
    (position geo axis geo.origin) ((geo.mesh : ℝ) / geo.side) k
  let cost := fun k : Network.PhysicalGrid.Key => (grid k).weight * (grid k).step (fun z => u (.inl z)) ^ 2
  let conn := fun a : inside => geo.weak * (u (.inr a) - u (.inl (Network.PhysicalGrid.cellOf geo.origin geo.mesh a.val))) ^ 2
  let C : ℝ := ((2 * J + 1 : ℕ) : ℝ)^2
  have hstep : 0 < step := zero_lt_one.trans_le (le_max_left _ _)
  have hcost (k : Network.PhysicalGrid.Key) : 0 ≤ cost k := mul_nonneg (grid k).weight_nonneg (sq_nonneg _)
  have hconn (a : inside) : 0 ≤ conn a := mul_nonneg geo.weak_nonneg (sq_nonneg _)
  have hgridBox (b : Vertex) : regionalResamplingGridEnergy geo axis inside (center b) (m + 2) u ≤
      ∑ k ∈ keys geo inside with k.1 ∈ square (center b) (J * step), cost k := by
    let patch := localCoarseWireKeys (center b) (5 * (m + 2))
    change (∑ k ∈ patch, cost k) ≤ _
    have hzero (k : Network.PhysicalGrid.Key) (hk : k ∉ keys geo inside) : cost k = 0 := by
      have hn := not_or.mp (mt (coarse_key_mem_of_incident geo inside k) hk)
      simp [cost, grid, Network.PhysicalGrid.coarseWire, hn.1, hn.2]
    have he : (∑ k ∈ patch.filter (fun k => k ∈ keys geo inside), cost k) = ∑ k ∈ patch, cost k := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      exact fun k hk hn => hzero k (fun h => hn (Finset.mem_filter.mpr ⟨hk, h⟩))
    rw [← he]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => hcost k)
    intro k hk
    obtain ⟨hp, hkey⟩ := Finset.mem_filter.mp hk
    have hh : k.1 ∈ square (center b) (5 * (m + 2)) := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    exact Finset.mem_filter.mpr ⟨hkey, square_mono _ hpatch hh⟩
  have hgridTotal : (∑ b ∈ boxes, regionalResamplingGridEnergy geo axis inside (center b) (m + 2) u) ≤
      C * ∑ k ∈ keys geo inside, cost k := by
    exact (Finset.sum_le_sum fun b _ => hgridBox b).trans
      (resamplingBox_total_charge_le boxes (keys geo inside) Prod.fst cost step J hstep (fun k _ => hcost k))
  have hconnTotal : (∑ b ∈ boxes, regionalResamplingConnections geo (square (center b) (m + 2)) u) ≤
      C * ∑ a : inside, conn a := by
    have hp : m + 2 ≤ J * step := by
      change 5 * (m + 2) ≤ J * step at hpatch
      omega
    have hsingle (b : Vertex) : regionalResamplingConnections geo (square (center b) (m + 2)) u ≤
        ∑ a ∈ (Finset.univ : Finset inside) with
          Network.PhysicalGrid.cellOf geo.origin geo.mesh a.val ∈ square (center b) (J * step), conn a := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => hconn a)
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, square_mono _ hp (Finset.mem_filter.mp ha).2⟩
    exact (Finset.sum_le_sum fun b _ => hsingle b).trans
      (resamplingBox_total_charge_le boxes Finset.univ
        (fun a : inside => Network.PhysicalGrid.cellOf geo.origin geo.mesh a.val) conn step J hstep
        (fun a _ => hconn a))
  let base := fullResamplingBase (physicalResamplingCoarse (inside := inside) geo axis)
    (fun a : inside => Network.PhysicalGrid.cellOf geo.origin geo.mesh a.val) geo.weak geo.weak_nonneg
  have hbase : energy base u = (∑ k ∈ keys geo inside, cost k) + ∑ a : inside, conn a := by
    simp only [energy, Fintype.sum_sum_type]
    rw [Finset.sum_subtype (keys geo inside) (fun _ => Iff.rfl)]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    change (embedResamplingWire Sum.inl (grid k.val)).weight *
      (embedResamplingWire Sum.inl (grid k.val)).step u ^ 2 = _
    rw [embedResamplingWire_weight, embedResamplingWire_step]
    rfl
  change (∑ b ∈ boxes, (2 * regionalResamplingGridEnergy geo axis inside (center b) (m + 2) u +
    regionalResamplingConnections geo (square (center b) (m + 2)) u)) ≤ (2 * C) * energy base u
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hbase]
  have hsum : 0 ≤ ∑ a : inside, conn a := Finset.sum_nonneg fun a _ => hconn a
  have hC : 0 ≤ C := sq_nonneg _
  nlinarith only [hgridTotal, hconnTotal, mul_nonneg hC hsum]

/-- The sum of local comparison budgets is bounded by the actual physical
energy, including both coordinate grids, all weak connections and the
additive patch terms. The clipped patch radius permits large boxes. -/
theorem chosenResampling_totalTrialBudget_le {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
    (input : EnergyInput q hq n j) (s : ℝ) (boxes : Finset Vertex) (radius m J : ℕ)
    (region : Vertex → Finset Vertex) (a : SquareSample (square input.anchor (energyRadius n j)))
    (hL : mesh q hq n j ≤ blockSide q hq n j s) {A : ℝ}
    (hregion : ∀ b ∈ boxes, ∀ x ∈ region b, dist (input.anchor + resamplingBoxAnchor
      (chosenResamplingPhysicalStep q hq n j s) b).toPoint x.toPoint ≤ (radius : ℝ) * blockSide q hq n j s)
    (hpatch : 5 * (m + 2) ≤ J * chosenResamplingStep q hq n j s)
    (hboxes : ∀ b ∈ boxes, resamplingBoxAnchor (chosenResamplingPhysicalStep q hq n j s) b ∈
      square 0 (energyRadius n j + chosenResamplingPhysicalStep q hq n j s))
    (hclip : (m + 2 : ℕ) * mesh q hq n j ≤ A * min (energyGeometry q hq n input.anchor j).side
      (chosenResamplingPhysicalStep q hq n j s : ℝ)) :
    (∑ b ∈ boxes, physicalRegionalTrialBudget (energyGeometry q hq n input.anchor j) input.exterior
      (region b) (resamplingBoxAnchor (chosenResamplingStep q hq n j s) b) (m + 2) a) ≤
      (2 * (((2 * radius + 1 : ℕ) : ℝ)^2) + 2 * (((2 * J + 1 : ℕ) : ℝ)^2) + 4312 * A ^ 2) *
        a.fullEnergy (energyGeometry q hq n input.anchor j) input.exterior := by
  classical
  let inside := square input.anchor (energyRadius n j)
  let geo := energyGeometry q hq n input.anchor j
  let ω := a.field input.exterior
  let step := chosenResamplingStep q hq n j s
  let center := resamplingBoxAnchor step
  let C : ℝ := ((2 * J + 1 : ℕ) : ℝ)^2
  let Co : ℝ := ((2 * radius + 1 : ℕ) : ℝ)^2
  let E := D geo (inside := inside) (active := a.active) ω
  have hE : 0 ≤ E := D_nonneg geo ω
  have hd : (geo.mesh : ℝ) = mesh q hq n j := by simp [geo, energyGeometry, mesh]
  have hOrd := chosenResampling_totalRegionalOrdinary_le input s boxes radius region a hL hregion
  have hExt := chosenResampling_additive_budget_sum_le q hq n j s input.anchor boxes m hboxes hclip
  have hB (axis : Bool) : (∑ b ∈ boxes, physicalResamplingBudget geo axis inside (center b) (m + 2)
      (commonPhysicalLabel geo (minimizer (inside := inside) (active := a.active) geo axis ω))) ≤
      (2 * C) * subtracted geo axis ω (minimizer (inside := inside) (active := a.active) geo axis ω) +
        49 * 44 * A ^ 2 := by
    let w := commonPhysicalLabel geo (minimizer (inside := inside) (active := a.active) geo axis ω)
    let base := fullResamplingBase (physicalResamplingCoarse (inside := inside) geo axis)
      (fun k : inside => Network.PhysicalGrid.cellOf geo.origin geo.mesh k.val) geo.weak geo.weak_nonneg
    have hGrid := chosenResampling_grid_connection_overlap_le input s boxes axis m J w hpatch
    change (∑ b ∈ boxes, (2 * regionalResamplingGridEnergy geo axis inside (center b) (m + 2) w +
      regionalResamplingConnections geo (square (center b) (m + 2)) w)) ≤ (2 * C) * energy base w at hGrid
    have hf : energy base w ≤ subtracted geo axis ω (minimizer (inside := inside) (active := a.active) geo axis ω) := by
      apply le_trans _ (physical_minimizer_reduced_le_subtracted geo axis ω)
      rw [physicalResamplingGraph, energy_join]
      exact le_add_of_nonneg_right (energy_nonneg _ _)
    unfold physicalResamplingBudget
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hd]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, w] at hGrid
    change (∑ _b ∈ boxes,
      ((2 * ((2 * (2 * (m + 2)) : ℕ) + 1) * (2 * (2 * (m + 2)) : ℕ) : ℝ) + 4) *
        (mesh q hq n j / geo.side)^2) ≤ _ at hExt
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hExt
    linarith only [hExt, hGrid, mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2 * C)]
  change (∑ b ∈ boxes, physicalRegionalTrialBudget geo input.exterior (region b) (center b) (m + 2) a) ≤
      (2 * Co + 2 * C + 4312 * A ^ 2) * (1 + E)
  unfold physicalRegionalTrialBudget
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := boxes)]
  have hsum : (∑ axis : Bool, ∑ b ∈ boxes, physicalResamplingBudget geo axis inside (center b) (m + 2)
      (commonPhysicalLabel geo (minimizer (inside := inside) (active := a.active) geo axis ω))) ≤
        (2 * C) * E + 4312 * A ^ 2 := by
    calc
      _ ≤ ∑ axis : Bool, ((2 * C) * subtracted geo axis ω
          (minimizer (inside := inside) (active := a.active) geo axis ω) + 49 * 44 * A ^ 2) :=
        Finset.sum_le_sum fun axis _ => hB axis
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        norm_num [E, D, nsmul_eq_mul]
        ring
  change (∑ b ∈ boxes, reducedRegionalOrdinaryEnergy geo input.exterior (region b) a) ≤ (2 * Co) * E at hOrd
  have hCo : 0 ≤ Co := sq_nonneg _
  have hC : 0 ≤ C := sq_nonneg _
  nlinarith only [hOrd, hsum, hCo, hC, mul_nonneg (by norm_num : 0 ≤ (4312 : ℝ)) (mul_nonneg (sq_nonneg A) hE)]

/-- Changing independent seeds in a box changes the physical pairings and
active mask only in the explicitly enlarged box. A margin for the tile
radius, clock separation test and return radius is charged to the box. -/
theorem physicalResampling_changedSites_local {ι : Type*} {sites inside : Finset Vertex}
    (tile : ι → NominationTile) (exterior : Config) (center : ι → Vertex) (box : Point)
    (radius reach : ℝ) (hreach : 0 ≤ reach)
    (htile : ∀ i v, v ∈ (tile i).sites → dist (center i).toPoint v.toPoint ≤ reach)
    (seed seed' : (j : ResamplingCoordinate ι sites) → ResamplingCoordinate.value tile j)
    (hseed : ∀ j, radius < dist box (resamplingSeedLocation center j).toPoint → seed j = seed' j)
    (window : Finset ι) (g : ℝ → ℝ) (S s α : ℝ) (hmono : Monotone g) (hg : 0 ≤ g s) (hα : 0 ≤ α)
    (hdata : let o := readResamplingSample exterior (resamplingSampleEquiv tile seed)
      let o' := readResamplingSample exterior (resamplingSampleEquiv tile seed')
      (∀ i, 0 ≤ o.2.2 (.inr i) ∧ 0 ≤ o'.2.2 (.inr i)) ∧
        ∀ i v, (o.2.1 i = some v ∨ o'.2.1 i = some v) → v ∈ (tile i).sites) :
    let o := readResamplingSample exterior (resamplingSampleEquiv tile seed)
    let o' := readResamplingSample exterior (resamplingSampleEquiv tile seed')
    let distance i j := dist (center i).toPoint (center j).toPoint
    let a := SquareSample.fromExposure sites inside exterior window distance g S s α o
    let a' := SquareSample.fromExposure sites inside exterior window distance g S s α o'
    let margin := radius + g s + 2 * reach + α * g s
    let changed := inside.filter (fun x => dist box x.toPoint ≤ margin)
    (∀ x ∉ changed, a.field exterior x = a'.field exterior x) ∧
      ∀ x ∉ changed, x ∈ a.active ↔ x ∈ a'.active := by
  classical
  dsimp only at hdata ⊢
  let o := readResamplingSample exterior (resamplingSampleEquiv tile seed)
  let o' := readResamplingSample exterior (resamplingSampleEquiv tile seed')
  let ω := fill sites exterior o.1
  let ω' := fill sites exterior o'.1
  let distance := fun i j => dist (center i).toPoint (center j).toPoint
  let margin := radius + g s + 2 * reach + α * g s
  let changed := inside.filter (fun x => dist box x.toPoint ≤ margin)
  let U : Set Vertex := {x | dist box x.toPoint ≤ radius}
  have hs : ∀ j, resamplingSeedLocation center j ∉ U → seed j = seed' j := fun j h => hseed j (lt_of_not_ge h)
  obtain ⟨hf, hc, hn⟩ := readResamplingSample_agree_off_region tile exterior center U seed seed' hs
  have hn' (i : ι) (hi : radius + reach < dist box (center i).toPoint) : o.2.1 i = o'.2.1 i := by
    have hfar : radius < dist box (center i).toPoint := by linarith only [hi, hreach]
    apply hn i (not_le_of_gt hfar)
    intro v hv hclose
    have h := dist_triangle box v.toPoint (center i).toPoint
    rw [dist_comm v.toPoint (center i).toPoint] at h
    exact (not_lt_of_ge (h.trans (add_le_add hclose (htile i v hv)))) hi
  have hcenter (i : ι) (hi : radius + g s + reach + α * g s < dist box (center i).toPoint) :
      SampledActive (fun k => o.2.2 (.inl k)) distance g (fun k => o.2.2 (.inr k)) S s α o.2.1 ω inside i ↔
      SampledActive (fun k => o'.2.2 (.inl k)) distance g (fun k => o'.2.2 (.inr k)) S s α o'.2.1 ω' inside i := by
    let D : ClockTest ι := ⟨distance, g, S, s, α, o.2.1, ω, inside⟩
    change D.active _ _ i ↔ ({D with nomination := o'.2.1, field := ω'}).active _ _ i
    have hαg := mul_nonneg hα hg
    have hown : radius < dist box (center i).toPoint := by linarith only [hi, hαg, hreach, hg]
    have hnom := hn' i (by linarith only [hi, hg, hαg])
    refine D.active_congr_local i hmono hg hα (hdata.1 i).1
      (hc (.inr i) (not_le_of_gt hown)) (hc (.inl i) (not_le_of_gt hown)) ?_ o'.2.1 ω' hnom ?_
    · intro k hk
      have h := dist_triangle box (center k).toPoint (center i).toPoint
      rw [dist_comm (center k).toPoint (center i).toPoint] at h
      change dist (center i).toPoint (center k).toPoint ≤ g s at hk
      have hfar : radius < dist box (center k).toPoint := by linarith only [h, hk, hi, hreach, hαg]
      exact hc (.inl k) (not_le_of_gt hfar)
    · intro x hx v _ hv _
      apply hf v
      have h₁ := dist_triangle box v.toPoint (center i).toPoint
      have h₂ := dist_triangle v.toPoint x.toPoint (center i).toPoint
      have hnear := htile i x (hdata.2 i x (Or.inl hx))
      rw [dist_comm v.toPoint x.toPoint, dist_comm x.toPoint (center i).toPoint] at h₂
      change dist x.toPoint v.toPoint ≤ α * g s at hv
      have hfar : radius < dist box v.toPoint := by linarith only [hi, hg, h₁, h₂, hv, hnear]
      exact not_le_of_gt hfar
  let a := SquareSample.fromExposure sites inside exterior window distance g S s α o
  let a' := SquareSample.fromExposure sites inside exterior window distance g S s α o'
  change (∀ x ∉ changed, a.field exterior x = a'.field exterior x) ∧
    ∀ x ∉ changed, x ∈ a.active ↔ x ∈ a'.active
  constructor
  · intro x hx
    by_cases hin : x ∈ inside
    · rw [SquareSample.fromExposure_field_eq_of_mem _ _ _ _ _ _ _ _ _ _ hin,
        SquareSample.fromExposure_field_eq_of_mem _ _ _ _ _ _ _ _ _ _ hin]
      have hc' : radius ≤ margin := by unfold margin; linarith only [hg, hreach, mul_nonneg hα hg]
      exact hf x (fun h => hx (Finset.mem_filter.mpr ⟨hin, h.trans hc'⟩))
    · simp [SquareSample.field, fill, hin]
  · intro x hx
    have hfar (h : x ∈ inside) : margin < dist box x.toPoint :=
      lt_of_not_ge (fun hh => hx (Finset.mem_filter.mpr ⟨h, hh⟩))
    have hclose (i : ι) (hnom : o.2.1 i = some x ∨ o'.2.1 i = some x) (hin : x ∈ inside) :
        radius + g s + reach + α * g s < dist box (center i).toPoint := by
      have h := dist_triangle box (center i).toPoint x.toPoint
      have hh := htile i x (hdata.2 i x hnom)
      have hd := hfar hin
      unfold margin at hd
      linarith only [h, hh, hd]
    change x ∈ (SquareSample.fromExposure sites inside exterior window distance g S s α o).active ↔
      x ∈ (SquareSample.fromExposure sites inside exterior window distance g S s α o').active
    rw [SquareSample.fromExposure_active_eq, SquareSample.fromExposure_active_eq]
    constructor
    · intro hm
      obtain ⟨i, hi, hix⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨hw, htest⟩ := Finset.mem_filter.mp hi
      have hnom : o.2.1 i = some x := by
        cases he : o.2.1 i with
        | none => simp [he] at hix
        | some v =>
          have hv : x = v := by simpa [he] using hix
          exact congrArg some hv.symm
      obtain ⟨v, hv, hn₀, _⟩ := htest.2
      have hin : x ∈ inside := (Option.some.inj (hn₀.symm.trans hnom)) ▸ hv
      have hc' := hclose i (Or.inl hnom) hin
      have hn₁ := hn' i (by linarith only [hc', hg, mul_nonneg hα hg])
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hw, (hcenter i hc').mp htest⟩, hn₁ ▸ hix⟩
    · intro hm
      obtain ⟨i, hi, hix⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨hw, htest⟩ := Finset.mem_filter.mp hi
      have hnom : o'.2.1 i = some x := by
        cases he : o'.2.1 i with
        | none => simp [he] at hix
        | some v =>
          have hv : x = v := by simpa [he] using hix
          exact congrArg some hv.symm
      obtain ⟨v, hv, hn₀, _⟩ := htest.2
      have hin : x ∈ inside := (Option.some.inj (hn₀.symm.trans hnom)) ▸ hv
      have hc' := hclose i (Or.inr hnom) hin
      have hn₁ := hn' i (by linarith only [hc', hg, mul_nonneg hα hg])
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hw, (hcenter i hc').mpr htest⟩, hn₁.symm ▸ hix⟩

/-- At a chosen time, all activity changes fit within one additional
`L_s` of margin beyond the resampled seed region. The good-wire diameter
adds at most a second `L_s` beyond the seed radius. -/
theorem chosenResampling_activity_halo_le {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
    {s : ℝ} (hstart : startTime q hq n j ≤ s) (hs : 0 ≤ s) (hM : 2 ≤ moderate q hq n j) :
    proximity q hq n j s + 2 * mesh q hq n j + alpha q hq n j * proximity q hq n j s ≤
      blockSide q hq n j s := by
  let M := moderate q hq n j
  let d := mesh q hq n j
  let l := lambda q hq n j s
  let g := proximity q hq n j s
  have hm : 1 ≤ M := by linarith only [hM]
  have hm₀ : 0 < M := zero_lt_one.trans_le hm
  have hd : 0 < d := by unfold d mesh; positivity
  have hα : 0 ≤ alpha q hq n j := alpha_nonneg q hq n j
  have hα₁ : alpha q hq n j ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm (by norm_num)
  have hl : 0 ≤ l := by unfold l lambda scale; positivity
  have hdL : d ≤ l := le_mul_of_one_le_right hd.le (Real.one_le_exp (by positivity))
  have hstartScale : scale d (startTime q hq n j) ≤ l := by
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hstart])) hd.le
  have hg : g ≤ l := by
    change max (scale d (startTime q hq n j) * M ^ (-(1 / 20 : ℝ))) (l / M) ≤ l
    exact max_le ((mul_le_of_le_one_right (by unfold scale; positivity) hα₁).trans hstartScale)
      (div_le_self hl hm)
  have hαg : alpha q hq n j * g ≤ l :=
    (mul_le_of_le_one_left (proximity_nonneg q hq n hm₀ s) hα₁).trans hg
  have hpow : (4 : ℝ) ≤ M^6 := (by norm_num : (4 : ℝ) ≤ 2^6).trans
    (pow_le_pow_left₀ (by norm_num) hM 6)
  change g + 2 * d + alpha q hq n j * g ≤ M^6 * l
  exact (by linarith only [hg, hdL, hαg] : g + 2 * d + alpha q hq n j * g ≤ 4 * l).trans
    (mul_le_mul_of_nonneg_right hpow hl)

/-- The full-bond wire failure on the actual physical energy record. It
uses the same oriented `hasSpan` test as the deterministic comparison. -/
def chosenWireFailure {inside : Finset Vertex} (exterior : Config) (span : ℝ) :
    Set (SquareSample inside) :=
  {a | ∃ w : WireEnd inside a.active, w.hasSpan (a.field exterior) 0 1 span}

/-- For both samples in the true seed-resampling coupling, the chosen
regional count contributes only `2 exp(-M²)`. The remaining probability
input is exactly the actual full-bond wire failure. -/
theorem chosenResampling_wire_count_exception_le {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
    (input : EnergyInput q hq n j) (center : Vertex) (region : Finset Vertex) {W s span : ℝ}
    (hW : 0 ≤ W) (hs : 0 ≤ s) (hstart : startTime q hq n j ≤ s)
    (hM : 2 ≤ moderate q hq n j) (hbudget : 4 * (2 * W + 5) ^ 2 ≤ (moderate q hq n j) ^ 2)
    (hregion : ∀ x ∈ region, dist center.toPoint x.toPoint ≤ W * blockSide q hq n j s)
    (htile : ∀ (i : Center q hq n j) x, x ∈ (input.tile i).sites →
      dist (tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ mesh q hq n j)
    (hcap : ∀ ω i, (∑ x ∈ (input.tile i).sites, (input.tile i).siteMass q input.mass ω x) ≤ 1)
    (localSeed : ResamplingCoordinate (Center q hq n j) input.sites → Prop) [DecidablePred localSeed]
    (η : ℝ≥0∞) (hwire : input.law s (chosenWireFailure input.exterior span) ≤ η) :
    let μ := resamplingCoordinateLaw (sites := input.sites) input.tile q hq input.mass input.exterior hcap
    let localLaw := Measure.pi fun k : {k // localSeed k} => μ k.val
    let exteriorLaw := Measure.pi fun k : {k // ¬localSeed k} => μ k.val
    let split := MeasurableEquiv.piEquivPiSubtypeProd (ResamplingCoordinate.value input.tile) localSeed
    let decode := readResamplingSample input.exterior ∘ resamplingSampleEquiv input.tile ∘ split.symm
    let inside := square input.anchor (energyRadius n j)
    let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
      (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j)
    let bad := {a : SquareSample inside | ⌈(moderate q hq n j) ^ 14⌉₊ ≤ (a.active ∩ region).card} ∪
      chosenWireFailure input.exterior span
    (localLaw.prod (localLaw.prod exteriorLaw)) {p | sample (decode (p.1, p.2.2)) ∈ bad ∨
      sample (decode p.2) ∈ bad} ≤
        2 * (ENNReal.ofReal (Real.exp (-((moderate q hq n j) ^ 2))) + η) := by
  classical
  dsimp only
  let inside := square input.anchor (energyRadius n j)
  let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
    (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j)
  let badCount : Set (SquareSample inside) := {a | ⌈(moderate q hq n j) ^ 14⌉₊ ≤ (a.active ∩ region).card}
  let bad := badCount ∪ chosenWireFailure (inside := inside) input.exterior span
  have hm₀ : 0 < moderate q hq n j := by linarith only [hM]
  have hsample : Measurable sample := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _
    hstart (proximity_mono q hq n hm₀) (proximity_nonneg q hq n hm₀ s) (alpha_nonneg q hq n j)
  have hbad : MeasurableSet bad := (Set.to_countable _).measurableSet
  have h := finiteExposureResampling_two_sample_failure_le input.sites input.tile q hq input.mass
    input.exterior hcap localSeed (sample ⁻¹' bad) (hsample hbad)
  dsimp only at h
  rw [← Measure.map_apply hsample hbad] at h
  have hbadLaw : (input.law s) bad ≤ ENNReal.ofReal (Real.exp (-((moderate q hq n j)^2))) + η :=
    (measure_union_le _ _).trans (add_le_add (chosenEnergy_regionalActiveCount_tail input center region
      hW hs hstart hM hbudget hregion htile) hwire)
  exact h.trans (mul_le_mul' le_rfl hbadLaw)

end Lorentz.Transport
