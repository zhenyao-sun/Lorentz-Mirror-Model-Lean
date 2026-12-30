module

public import Lorentz.ScaleParameterEnergy

@[expose] public section

namespace Lorentz.Transport

open Filter Set
open scoped Topology
open ScaleParameterBudget Exposure

variable (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)

local notation "M" => moderate q hq n
local notation "b" => selectedMeshIndex q hq n
local notation "d" => mesh q hq n
local notation "S" => startTime q hq n
local notation "g" => proximity q hq n

private theorem startSpacing_lower {j : ℕ} (hM : 1 ≤ M j)
    (hindex : b j + offset (M j) = selectedIndex q hq n j)
    (hpacking : κ q hq (selectedIndex q hq n j) ≤ M j) :
    d j * (M j ^ (1/4 : ℝ) / 2) ≤ startSpacing q hq n j := by
  have hm := zero_lt_one.trans_le hM
  have hd : 0 < d j := by unfold mesh; positivity
  have hp : 0 < κ q hq (selectedIndex q hq n j) :=
    zero_lt_one.trans_le (one_le_κ q hq _)
  rw [startSpacing, initialRadius, ← hindex, pow_add, ← mesh]
  calc
    _ ≤ d j * ((2 : ℝ) ^ offset (M j) / Real.sqrt (M j)) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      apply (le_div_iff₀ (Real.sqrt_pos.2 hm)).2
      rw [Real.sqrt_eq_rpow, show M j ^ (1/4 : ℝ) / 2 * M j ^ (1/2 : ℝ) =
        (M j ^ (1/4 : ℝ) * M j ^ (1/2 : ℝ)) / 2 by ring,
        ← Real.rpow_add hm, show (1/4 : ℝ) + 1/2 = 3/4 by norm_num]
      exact (div_le_iff₀ (by norm_num)).2 (by simpa [mul_comm] using offset_pow_ge hM)
    _ ≤ d j * ((2 : ℝ) ^ offset (M j) /
          Real.sqrt (κ q hq (selectedIndex q hq n j))) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hp) (Real.sqrt_le_sqrt hpacking))
        hd.le
    _ = _ := by ring

/-- The fixed start-scale term in the proximity threshold gives the
mesh separation required for every tested dyadic band, uniformly in time. -/
theorem chosenBand_cutoff_eventually
    (h : Tendsto (fun j => packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ s : ℝ,
      d j * (M j ^ (1/10 : ℝ) / 2) ≤ g j s * M j ^ (-(1/10 : ℝ)) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [hM.eventually_ge_atTop 1, lastIndex_eventually q hq n h,
    meshIndex_offset_eventually q hq n h] with j hm hi hindex
  intro s
  have hm₀ := zero_lt_one.trans_le hm
  have hstart := startSpacing_lower q hq n hm hindex hi.2.2.1
  have hlower : startSpacing q hq n j * M j ^ (-(1/20 : ℝ)) ≤ g j s := by
    rw [← lambda_start q hq n j]
    exact le_max_left _ _
  have hpow : M j ^ (1/4 : ℝ) * M j ^ (-(1/20 : ℝ)) * M j ^ (-(1/10 : ℝ)) =
      M j ^ (1/10 : ℝ) := by
    rw [← Real.rpow_add hm₀, ← Real.rpow_add hm₀]
    norm_num
  calc
    _ = (d j * (M j ^ (1/4 : ℝ) / 2) * M j ^ (-(1/20 : ℝ))) *
        M j ^ (-(1/10 : ℝ)) := by rw [← hpow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hstart (Real.rpow_nonneg hm₀.le _)).trans hlower)
      (Real.rpow_nonneg hm₀.le _)

theorem chosenBand_mesh_le_eventually
    (h : Tendsto (fun j => packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ s : ℝ, d j ≤ g j s * M j ^ (-(1/10 : ℝ)) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).comp hM
  filter_upwards [chosenBand_cutoff_eventually q hq n h, hpow.eventually_ge_atTop 2] with j hj hn s
  have hd : 0 ≤ d j := by unfold mesh; positivity
  exact (le_mul_of_one_le_right hd ((le_div_iff₀ (by norm_num)).2 (by simpa using hn))).trans (hj s)

private theorem chosenSquare_distance_le (center : Vertex) (j : ℕ) {x y : Point}
    (hx : x ∈ squarePoints center (energyRadius n j))
    (hy : y ∈ squarePoints center (energyRadius n j)) :
    euclideanDistance x y ≤ 4 * (energyRadius n j : ℝ) := by
  let r : ℝ := energyRadius n j
  have hr : 0 ≤ r := Nat.cast_nonneg _
  change (center.1 : ℝ) - r ≤ x.1 ∧ x.1 ≤ (center.1 : ℝ) + r ∧
    (center.2 : ℝ) - r ≤ x.2 ∧ x.2 ≤ (center.2 : ℝ) + r at hx
  change (center.1 : ℝ) - r ≤ y.1 ∧ y.1 ≤ (center.1 : ℝ) + r ∧
    (center.2 : ℝ) - r ≤ y.2 ∧ y.2 ≤ (center.2 : ℝ) + r at hy
  have h₁ : |x.1 - y.1| ≤ 2 * r := abs_le.2 ⟨by linarith [hx.1, hy.2.1], by linarith [hx.2.1, hy.1]⟩
  have h₂ : |x.2 - y.2| ≤ 2 * r :=
    abs_le.2 ⟨by linarith [hx.2.2.1, hy.2.2.2], by linarith [hx.2.2.2, hy.2.2.1]⟩
  have h₁sq := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₂sq := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₁sq h₂sq
  change euclideanDistance x y ≤ 4 * r
  rw [euclideanDistance]
  exact (Real.sqrt_le_sqrt (show (x.1 - y.1)^2 + (x.2 - y.2)^2 ≤ (4*r)^2 by nlinarith)).trans_eq
    (Real.sqrt_sq (by positivity))

/-- The diameter estimate includes points in the interiors of bonds. -/
theorem chosenSquare_diameterAtMost (center : Vertex) (j : ℕ) (trace : List Dart)
    (htrace : ∀ e ∈ trace, ∀ t ∈ Icc (0 : ℝ) 1, e.point t ∈ squarePoints center (energyRadius n j)) :
    diameterAtMost (4 * (energyRadius n j : ℝ)) trace := by
  intro e he f hf u hu v hv
  exact chosenSquare_distance_le n center j (htrace e he u hu) (htrace f hf v hv)

theorem chosenSquare_index_le (center : Vertex) (j v : ℕ) {x y : Point}
    (hx : x ∈ squarePoints center (energyRadius n j))
    (hy : y ∈ squarePoints center (energyRadius n j))
    (hdiam : (2 : ℝ)^v ≤ euclideanDistance x y) : v ≤ n j + 2 := by
  have hr : (energyRadius n j : ℝ) ≤ (2 : ℝ) ^ (n j) := by
    rw [energyRadius, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have he := chosenSquare_distance_le n center j hx hy
  have hpow : (2 : ℝ)^v ≤ 2 ^ (n j + 2) := by
    rw [pow_add]
    exact (hdiam.trans he).trans (by norm_num; linarith only [hr])
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow

/-- A nominee with a good mark rejects any physical first return whose
dyadic upper endpoint lies below twice the band cutoff. -/
theorem chosenBand_cutoff_le_test_eventually
    (h : Tendsto (fun j => packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ (s z : ℝ), z ≤ Real.log (M j) / 40 →
      2 * (g j s * M j ^ (-(1/10 : ℝ))) ≤ alpha q hq n j * (g j s * Real.exp (-z)) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/40)).comp hM
  filter_upwards [hM.eventually_ge_atTop 1, hpow.eventually_ge_atTop 2] with j hm hz s z hzle
  have hm₀ := zero_lt_one.trans_le hm
  have hg := proximity_nonneg q hq n hm₀ s
  have hmark : M j ^ (-(1/40 : ℝ)) ≤ Real.exp (-z) := by
    rw [Real.rpow_def_of_pos hm₀]
    exact Real.exp_le_exp.mpr (by linarith only [hzle])
  have hscale : 2 * M j ^ (-(1/10 : ℝ)) ≤ M j ^ (-(3/40 : ℝ)) := by
    calc
      _ ≤ M j ^ (1/40 : ℝ) * M j ^ (-(1/10 : ℝ)) :=
        mul_le_mul_of_nonneg_right hz (Real.rpow_nonneg hm₀.le _)
      _ = _ := by rw [← Real.rpow_add hm₀]; norm_num
  calc
    _ = g j s * (2 * M j ^ (-(1/10 : ℝ))) := by ring
    _ ≤ g j s * M j ^ (-(3/40 : ℝ)) := mul_le_mul_of_nonneg_left hscale hg
    _ = alpha q hq n j * (g j s * M j ^ (-(1/40 : ℝ))) := by
      unfold alpha
      rw [show M j ^ (-(3/40 : ℝ)) = M j ^ (-(1/20 : ℝ)) * M j ^ (-(1/40 : ℝ)) by
        rw [← Real.rpow_add hm₀]; norm_num]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmark hg)
      (alpha_nonneg q hq n j)

/-- On the good-mark event, a physical first return at an active nominee
cannot have its dyadic lower endpoint below the band cutoff. -/
theorem activeFirstReturn_chosenBand_lower_eventually {ι : Type*}
    (h : Tendsto (fun j => packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ (lifetime : ι → ℝ) (distance : ι → ι → ℝ) (z : ι → ℝ)
      (nomination : ι → Option Vertex) (ω : Config) (inside : Set Vertex)
      (s : ℝ) (i : ι) (x : Vertex) (v : ℕ),
      z i ≤ Real.log (M j) / 40 →
      SampledActive lifetime distance (g j) z (S j) s (alpha q hq n j) nomination ω inside i →
      nomination i = some x →
      ReturnWithin ω x inside (diameterAtMost (2 * (2 : ℝ) ^ v)) →
      g j s * M j ^ (-(1/10 : ℝ)) ≤ (2 : ℝ) ^ v := by
  filter_upwards [chosenBand_cutoff_le_test_eventually q hq n h] with j hcap
  intro lifetime distance z nomination ω inside s i x v hz hactive hnom hreturn
  obtain ⟨_, y, _, hy, htest⟩ := hactive
  cases Option.some.inj (hy.symm.trans hnom)
  by_contra! hlower
  apply htest
  refine hreturn.mono Set.Subset.rfl (fun _ hd e he f hf u hu w hw ↦ ?_)
  exact (hd e he f hf u hu w hw).trans
    ((mul_le_mul_of_nonneg_left hlower.le (by norm_num)).trans (hcap s (z i) hz))

/-- A dyadic scale with a realized lower endpoint and passing the
lower band cutoff belongs to the finite interval used in transport. -/
theorem chosenBand_index_mem_eventually
    (h : Tendsto (fun j => packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ (s : ℝ) (center : Vertex) (v : ℕ) (x y : Point),
      x ∈ squarePoints center (energyRadius n j) →
      y ∈ squarePoints center (energyRadius n j) →
      g j s * M j ^ (-(1/10 : ℝ)) ≤ (2 : ℝ) ^ v →
      (2 : ℝ) ^ v ≤ euclideanDistance x y →
      v ∈ Finset.Icc (b j) (n j + 2) := by
  filter_upwards [chosenBand_mesh_le_eventually q hq n h] with j hj
  intro s center v x y hx hy hlo hhi
  have hle : (2 : ℝ)^(b j) ≤ 2^v := (hj s).trans hlo
  exact Finset.mem_Icc.2 ⟨(pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hle,
    chosenSquare_index_le n center j v hx hy hhi⟩

end Lorentz.Transport
