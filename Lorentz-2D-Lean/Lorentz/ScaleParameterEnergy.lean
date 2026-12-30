module

public import Lorentz.ScaleParameterWindow
public import Lorentz.ArmCollisionSums.Grid

@[expose] public section

namespace Lorentz.ScaleParameterBudget

open Filter MeasureTheory Exposure Network.PhysicalEnergy
open scoped Topology ENNReal

section Sequence

variable (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
local notation "K" => packing q hq n
local notation "M" => moderate q hq n
local notation "i" => selectedIndex q hq n
local notation "b" => selectedMeshIndex q hq n
local notation "R" => finalSide n
local notation "r" => initialRadius q hq n
local notation "d" => mesh q hq n
local notation "P" => fun j => κ q hq (i j)
local notation "S" => startTime q hq n
local notation "T" => endTime q hq n

/-- The radius is half the nominal dyadic side. The actual cut through
bond midpoints adds one to that side. -/
def energyRadius (j : ℕ) : ℕ := 2^(n j - 1)

noncomputable def energyGeometry (anchor : Vertex) (j : ℕ) : Geometry where
  origin := anchor
  mesh := (2 : ℤ)^(b j)
  side := 2 * (energyRadius n j : ℝ) + 1
  weak := weak q hq n j
  mesh_pos := by positivity
  side_pos := by positivity
  weak_nonneg := by unfold weak; positivity

theorem energyGeometry_side_ge (anchor : Vertex) (j : ℕ) :
    R j ≤ (energyGeometry q hq n anchor j).side := by
  by_cases hn : n j = 0
  · norm_num [finalSide, energyGeometry, energyRadius, hn]
  · have he : n j - 1 + 1 = n j := by omega
    have he' : (2 : ℝ)^(n j) = 2^(n j - 1) * 2 := by rw [← pow_succ, he]
    simp only [finalSide, energyGeometry, energyRadius, Nat.cast_pow, Nat.cast_ofNat]
    rw [he']
    linarith

/-- A padded finite window of center indices on the nominal tile grid. -/
noncomputable def centerIndices (j : ℕ) : Finset Vertex :=
  square 0 (2^(n j - b j))

abbrev Center (j : ℕ) := ↥(centerIndices q hq n j)

noncomputable def centerDistance (anchor : Vertex) (j : ℕ) (x y : Center q hq n j) : ℝ :=
  ArmCollisionSums.latticeSeparation (ArmCollisionSums.tileCenter anchor (b j) x.val)
    (ArmCollisionSums.tileCenter anchor (b j) y.val)

theorem center_card (j : ℕ) (hbn : b j ≤ n j) :
    (Finset.univ : Finset (Center q hq n j)).card ≤ (9 : ℝ) * (R j / d j)^2 := by
  have hc := ArmCollisionSums.tile_core_card (centerIndices q hq n j) hbn (by
    unfold centerIndices
    exact Finset.Subset.rfl)
  simpa only [Finset.card_univ, Fintype.card_coe, finalSide, mesh] using hc

theorem end_occupancy_budget (j : ℕ) (hbn : b j ≤ n j) (hm : 0 < M j) :
    ((Finset.univ : Finset (Center q hq n j)).card : ℝ) * Real.exp (-T j) ≤ 9 * M j := by
  have hR : 0 < R j := by unfold finalSide; positivity
  have hd : 0 < d j := by unfold mesh; positivity
  calc
    _ ≤ (9 * (R j / d j)^2) * Real.exp (-T j) :=
      mul_le_mul_of_nonneg_right (center_card q hq n j hbn) (Real.exp_pos _).le
    _ = _ := by
      rw [exp_neg_endTime q hq n hm]
      field_simp

noncomputable def shortDiameter (j : ℕ) : ℝ := 80 * r j

theorem start_occupancy_budget (anchor : Vertex) (j : ℕ) (hbn : b j ≤ n j)
    (hmid : P j ≤ M j) :
    (((Finset.univ : Finset (Center q hq n j)).card : ℝ) * Real.exp (-S j)) *
      (shortDiameter q hq n j / (energyGeometry q hq n anchor j).side)^2 ≤ 57600 * M j := by
  have hR : 0 < R j := by unfold finalSide; positivity
  have hd : 0 < d j := by unfold mesh; positivity
  have hr : 0 < r j := by unfold initialRadius; positivity
  have hcap : shortDiameter q hq n j / (energyGeometry q hq n anchor j).side ≤
      shortDiameter q hq n j / R j := div_le_div_of_nonneg_left (by unfold shortDiameter; positivity)
    hR (energyGeometry_side_ge q hq n anchor j)
  have hsq := pow_le_pow_left₀ (show 0 ≤ shortDiameter q hq n j /
    (energyGeometry q hq n anchor j).side by
      unfold shortDiameter
      exact div_nonneg (by positivity) (energyGeometry q hq n anchor j).side_pos.le) hcap 2
  calc
    _ ≤ ((9 * (R j / d j)^2) * Real.exp (-S j)) * (shortDiameter q hq n j / R j)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (center_card q hq n j hbn) (Real.exp_pos _).le)
        hsq (sq_nonneg _) (by positivity)
    _ = 57600 * P j := by
      rw [exp_neg_startTime_spatial, shortDiameter]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmid (by norm_num)

theorem energyGeometry_mesh_le_short (anchor : Vertex) (j : ℕ) :
    ((energyGeometry q hq n anchor j).mesh : ℝ) ≤ shortDiameter q hq n j := by
  have hmesh : b j ≤ i j := meshIndex_le (i j) (M j)
  have hpow : (2 : ℝ)^(b j) ≤ (2 : ℝ)^(i j) := pow_le_pow_right₀ (by norm_num) hmesh
  simp only [energyGeometry, Int.cast_pow, Int.cast_ofNat, shortDiameter, initialRadius]
  exact hpow.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem energyGeometry_weak_le_one (anchor : Vertex) {j : ℕ} (hm : 1 ≤ M j) :
    (energyGeometry q hq n anchor j).weak ≤ 1 := by
  unfold energyGeometry weak
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hm)

variable (h : Tendsto (fun j => packing q hq n j / heightBudget (n j)) atTop atTop)

include h in
theorem shortDiameter_le_half_eventually (anchor : ℕ → Vertex) :
    ∀ᶠ j in atTop, shortDiameter q hq n j ≤
      (energyGeometry q hq n (anchor j) j).side / 2 := by
  filter_upwards [(initialRadius_div_finalSide_tendsto q hq n h).eventually_le_const
    (show (0 : ℝ) < 1/160 by norm_num)] with j hj
  have hR : 0 < R j := by unfold finalSide; positivity
  have hle := (div_le_iff₀ hR).mp hj
  unfold shortDiameter
  linarith only [hle, energyGeometry_side_ge q hq n (anchor j) j]

include h in
theorem crossing_occupation_separation_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ j in atTop, 9 * M j ≤ c * K j / 8 := by
  filter_upwards [(moderate_div_packing_tendsto q hq n h).eventually_le_const
    (show 0 < c / 72 by positivity)] with j hj
  have hk : 0 < K j := zero_lt_one.trans_le (one_le_κ q hq _)
  have hle := (div_le_iff₀ hk).mp hj
  linarith only [hle]

theorem proximity_mono {j : ℕ} (hm : 0 < M j) : Monotone (proximity q hq n j) := by
  intro s t hst
  unfold proximity Exposure.proximityThreshold Exposure.scale
  have hd : 0 ≤ d j := by unfold mesh; positivity
  exact max_le_max le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hd) hm.le)

theorem proximity_nonneg {j : ℕ} (hm : 0 < M j) (s : ℝ) : 0 ≤ proximity q hq n j s := by
  unfold proximity Exposure.proximityThreshold Exposure.scale mesh
  positivity

theorem alpha_nonneg (j : ℕ) : 0 ≤ alpha q hq n j := by
  unfold alpha moderate
  exact Real.rpow_nonneg (by rw [Transport.moderatePacking_eq_sqrt]; positivity) _

/-- Finite physical data and the certified nomination kernel for one
selected energy window. The clocks and the test are fixed by the scales. -/
structure EnergyInput (j : ℕ) where
  anchor : Vertex
  sites : Finset Vertex
  exterior : Config
  tile : Center q hq n j → NominationTile
  mass : ℝ≥0∞
  cap : ∀ (x : sites → Pairing) idx,
    (∑ y ∈ (tile idx).sites, (tile idx).siteMass q mass (fill sites exterior x) y) ≤ 1
  inside : square anchor (energyRadius n j) ⊆ sites

variable {q hq n}

noncomputable def EnergyInput.law {j : ℕ} (input : EnergyInput q hq n j) (s : ℝ) :
    Measure (SquareSample (square input.anchor (energyRadius n j))) :=
  physicalEnergyLaw input.sites _ input.exterior input.tile q hq input.mass input.cap
    Finset.univ (centerDistance q hq n input.anchor j) (proximity q hq n j)
    (S j) s (alpha q hq n j)

noncomputable def EnergyInput.expectedEnergy {j : ℕ} (input : EnergyInput q hq n j) (s : ℝ) : ℝ :=
  ∫ a, a.fullEnergy (energyGeometry q hq n input.anchor j) input.exterior ∂input.law s

theorem EnergyInput.law_probability {j : ℕ} (input : EnergyInput q hq n j) {s : ℝ}
    (hm : 0 < M j) (hs : S j ≤ s) : IsProbabilityMeasure (input.law s) :=
  physicalEnergyLaw_probability _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs
    (proximity_mono q hq n hm) (proximity_nonneg q hq n hm s) (alpha_nonneg q hq n j)

theorem EnergyInput.occupancy_bound {j : ℕ} (input : EnergyInput q hq n j) {s : ℝ}
    (hm : 0 < M j) (hs : S j ≤ s) (hs₀ : 0 ≤ s) :
    (∫ a, a.occupancy ∂input.law s) ≤
      ((Finset.univ : Finset (Center q hq n j)).card : ℝ) * Real.exp (-s) :=
  occupancy_mean_finiteExposureLaw _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs₀ hs
    (proximity_mono q hq n hm) (proximity_nonneg q hq n hm s) (alpha_nonneg q hq n j)

/-- Apply the retained-pair energy bound directly to the original iid
oriented crossing count. -/
theorem EnergyInput.final_energy_lower {j : ℕ} (input : EnergyInput q hq n j)
    (hm : 0 < M j) (hbn : b j ≤ n j) (hs : 0 ≤ S j) (ht : S j ≤ T j)
    {c : ℝ} (hsep : 9 * M j ≤ c * K j / 8)
    (hcross : c * K j ≤ ∫ ω, ((oppositeStarts (square input.anchor (energyRadius n j)) ω).card : ℝ)
      ∂iidLaw q hq) :
    c * K j / 8 ≤ input.expectedEnergy (T j) := by
  have hb := energy_end_of_iid_crossings input.sites input.exterior input.tile q hq input.mass
    input.cap Finset.univ (centerDistance q hq n input.anchor j) (proximity q hq n j)
    (S j) (T j) (alpha q hq n j) (hs.trans ht) ht (proximity_mono q hq n hm)
    (proximity_nonneg q hq n hm _) (alpha_nonneg q hq n j)
    input.anchor (energyRadius n j) (energyGeometry q hq n input.anchor j) rfl
    input.inside (c * K j) hcross
  change _ ≤ input.expectedEnergy (T j) at hb
  linarith only [hb, hsep, end_occupancy_budget q hq n j hbn hm]

/-- Apply the actual start-energy theorem with the selected weak graph and
short-wire threshold. The named-wire expectation is the only wire input. -/
theorem EnergyInput.initial_energy_upper {j : ℕ} (input : EnergyInput q hq n j)
    (hm : 1 ≤ M j) (hbn : b j ≤ n j) (hmid : P j ≤ M j) (hs : 0 ≤ S j)
    (hsmall : shortDiameter q hq n j ≤ (energyGeometry q hq n input.anchor j).side / 2)
    {C exponent decay : ℝ} (hC : 0 ≤ C) (hdecay : 0 < decay)
    (hwire : ∀ l : ℕ, (∫ a, a.longCount input.exterior
      (diameterScale (shortDiameter q hq n j) l) ∂input.law (S j)) ≤
      (C * M j) * (1 + (energyGeometry q hq n input.anchor j).side /
        diameterScale (shortDiameter q hq n j) l)^2 *
      (((2 : ℝ)^l)^exponent * Real.exp (-decay * Real.sqrt ((2 : ℝ)^l)))) :
    input.expectedEnergy (S j) ≤
      (73 + (17 / 2) * 57600 + 72 * C *
        ∑' l : ℕ, (((2 : ℝ)^l)^exponent * Real.exp (-decay * Real.sqrt ((2 : ℝ)^l)))) * M j := by
  have hm₀ := zero_lt_one.trans_le hm
  let geo := energyGeometry q hq n input.anchor j
  have hshort : 0 < shortDiameter q hq n j := by unfold shortDiameter initialRadius; positivity
  obtain ⟨N, hN⟩ := exists_diameterScale_ge hshort (3 * geo.side)
  let _ := input.law_probability hm₀ (le_refl (S j))
  exact energy_start_orderM input.anchor (energyRadius n j) geo rfl input.exterior (input.law (S j))
    hm hshort hsmall (energyGeometry_mesh_le_short q hq n input.anchor j)
    (energyGeometry_weak_le_one q hq n input.anchor hm) (mul_nonneg hC hm₀.le) hdecay N hN
    (input.occupancy_bound hm₀ le_rfl hs) (start_occupancy_budget q hq n input.anchor j hbn hmid)
    le_rfl (fun l _ => hwire l)

theorem EnergyInput.one_le_expectedEnergy {j : ℕ} (input : EnergyInput q hq n j) {s : ℝ}
    (hm : 0 < M j) (hs : S j ≤ s) : 1 ≤ input.expectedEnergy s := by
  let _ := input.law_probability hm hs
  let obs := fun a : SquareSample (square input.anchor (energyRadius n j)) =>
    a.fullEnergy (energyGeometry q hq n input.anchor j) input.exterior
  have hobs := SquareSample.integrable (μ := input.law s) obs
  have hpoint (a : SquareSample (square input.anchor (energyRadius n j))) : 1 ≤ obs a :=
    one_le_F (inside := square input.anchor (energyRadius n j)) (active := a.active)
      (energyGeometry q hq n input.anchor j) (a.field input.exterior)
  have he := integral_mono (integrable_const (1 : ℝ)) hobs hpoint
  simpa [EnergyInput.expectedEnergy, obs] using he

include h in
theorem chosenEnergy_endpoints_eventually
    (input : (j : ℕ) → EnergyInput q hq n j)
    {c C exponent decay : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hdecay : 0 < decay)
    (hcross : ∀ᶠ j in atTop, c * K j ≤ ∫ ω, ((oppositeStarts
      (square (input j).anchor (energyRadius n j)) ω).card : ℝ) ∂iidLaw q hq)
    (hwire : ∀ᶠ j in atTop, ∀ l : ℕ, (∫ a, a.longCount (input j).exterior
      (diameterScale (shortDiameter q hq n j) l) ∂(input j).law (S j)) ≤
      (C * M j) * (1 + (energyGeometry q hq n (input j).anchor j).side /
        diameterScale (shortDiameter q hq n j) l)^2 *
      (((2 : ℝ)^l)^exponent * Real.exp (-decay * Real.sqrt ((2 : ℝ)^l)))) :
    ∀ᶠ j in atTop, 0 < M j ∧ 0 < (input j).expectedEnergy (S j) ∧
      0 < (input j).expectedEnergy (T j) ∧
      (input j).expectedEnergy (S j) ≤
        (73 + (17 / 2) * 57600 + 72 * C *
          ∑' l : ℕ, (((2 : ℝ)^l)^exponent * Real.exp (-decay * Real.sqrt ((2 : ℝ)^l)))) * M j ∧
      c / 8 * K j ≤ (input j).expectedEnergy (T j) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hsmall := shortDiameter_le_half_eventually q hq n h (fun j => (input j).anchor)
  filter_upwards [hM.eventually_ge_atTop 1, lastIndex_eventually q hq n h,
    time_order_eventually q hq n h, crossing_occupation_separation_eventually q hq n h hc,
    hsmall, hcross, hwire] with j hm hi ht hsep hs hcross hwire
  have hbn : b j ≤ n j := (meshIndex_le (i j) (M j)).trans hi.1.le
  have hm₀ := zero_lt_one.trans_le hm
  refine ⟨hm₀, zero_lt_one.trans_le ((input j).one_le_expectedEnergy hm₀ le_rfl),
    zero_lt_one.trans_le ((input j).one_le_expectedEnergy hm₀ ht.2.le),
    (input j).initial_energy_upper hm hbn hi.2.2.1 ht.1 hs hC hdecay hwire, ?_⟩
  have hend := (input j).final_energy_lower hm₀ hbn ht.1 ht.2.le hsep hcross
  linarith only [hend]

end Sequence

end Lorentz.ScaleParameterBudget
