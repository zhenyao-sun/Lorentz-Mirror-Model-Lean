module

public import Lorentz.Transport.InitialWireRates
public import Lorentz.Transport.FinalCrossings
public import Lorentz.Transport.ChosenLocal

@[expose] public section

namespace Lorentz.Transport

open Classical Exposure Geometry Network.ExposedWire Network.PhysicalEnergy
open ScaleParameterBudget ArmCollisionSums MeasureTheory Filter
open scoped ENNReal Topology

section Scales

variable (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
local notation "K" => packing q hq n
local notation "M" => moderate q hq n
local notation "i" => selectedIndex q hq n
local notation "b" => selectedMeshIndex q hq n
local notation "S" => startTime q hq n
local notation "T" => endTime q hq n
local notation "D0" => shortDiameter q hq n

noncomputable def energyInputAtCap (c : ℕ) (C η : ℝ) (hη : 0 ≤ η)
    (hsmall : (4*C^2)*η ≤ 1/2) (j : ℕ) (hc : (c : ℝ) ≤ C * κ q hq (b j)) :
    EnergyInput q hq n j := by
  let Q (x : Center q hq n j) :=
    centredNominationSquare (tileCenter 0 (b j) x.val) (2^(b j-1)) (by positivity)
  refine ⟨0, square 0 (1024 * 2^(n j)), (fun _ ↦ Pairing.straight),
    fun x ↦ (Q x).nominationTile c, nominationConstant q hq (b j) η, ?_, ?_⟩
  · intro x idx
    exact ((Q idx).nomination_mass_cap c q hq (b j) η C _ hη hc hsmall).trans ENNReal.half_le_self
  · exact square_mono 0 ((Nat.pow_le_pow_right (by decide) (Nat.sub_le (n j) 1)).trans
      (by omega : (2 : ℕ)^(n j) ≤ 1024*2^(n j)))

/-- The chosen energy law uses its fixed padded center window at all
times. The single physical domain includes the auxiliary entrance tests. -/
noncomputable def paddedEnergyInput (cap : ℕ → ℕ) (C η : ℝ) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hsmall : (4*C^2)*η ≤ 1/2) (j : ℕ) : EnergyInput q hq n j := by
  classical
  by_cases hcap : (cap (b j) : ℝ) ≤ C * κ q hq (b j)
  · exact energyInputAtCap q hq n _ C η hη hsmall j hcap
  · exact energyInputAtCap q hq n 0 C η hη hsmall j (by
      rw [Nat.cast_zero]
      exact mul_nonneg hC (zero_le_one.trans (one_le_κ q hq _)))

theorem paddedEnergyInput_anchor (cap : ℕ → ℕ) (C η : ℝ) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hsmall : (4*C^2)*η ≤ 1/2) (j : ℕ) :
    (paddedEnergyInput q hq n cap C η hC hη hsmall j).anchor = 0 := by
  unfold paddedEnergyInput
  split <;> rfl

theorem paddedEnergyInput_sites (cap : ℕ → ℕ) (C η : ℝ) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hsmall : (4*C^2)*η ≤ 1/2) (j : ℕ) :
    (paddedEnergyInput q hq n cap C η hC hη hsmall j).sites = square 0 (1024*2^(n j)) := by
  unfold paddedEnergyInput
  split <;> rfl

set_option maxHeartbeats 700000 in
/-- The untrimmed cut-wire count is exactly the count used by the
dyadic energy bins. This adapter reads the same law as `EnergyInput`. -/
theorem ofReal_paddedEnergyInput_longCount {j : ℕ} (cap : ℕ → ℕ) (C η : ℝ)
    (hC : 0 ≤ C) (hη : 0 ≤ η) (hsmall : (4*C^2)*η ≤ 1/2) (hcap : (cap (b j) : ℝ) ≤ C * κ q hq (b j))
    (hm : 0 < M j) (s threshold : ℝ) (hs : S j ≤ s) :
    let input := paddedEnergyInput q hq n cap C η hC hη hsmall j
    let D := wireClockTest q hq n (grid := centerIndices q hq n j) 0 j s
    let Q (x : Center q hq n j) :=
      centredNominationSquare (tileCenter 0 (b j) x.val) (2^(b j-1)) (by positivity)
    let μ := squareExposureLaw input.sites input.exterior Q (fun _ ↦ cap (b j)) q hq (b j)
      η C hη (fun _ ↦ hcap) hsmall
    ENNReal.ofReal (∫ a, a.longCount input.exterior threshold ∂input.law s) =
      ∫⁻ z, (longWireCount (square 0 (energyRadius n j))
        (sampledCutActive D input.exterior (square 0 (energyRadius n j)) z)
        (fill input.sites input.exterior z.1) threshold : ℝ≥0∞) ∂μ := by
  intro input D Q μ
  have hDist (x y : Center q hq n j) : centerDistance q hq n 0 j x y = D.distance x y := by
    change ((latticeSeparation (tileCenter 0 (b j) x.val) (tileCenter 0 (b j) y.val) : ℕ) : ℝ) =
      dist (tileCenter 0 (b j) x.val).toPoint (tileCenter 0 (b j) y.val).toPoint
    rw [tileSeparation_eq, tileCenter_dist_eq]
  have hEq : centerDistance q hq n 0 j = D.distance := funext fun x ↦ funext (hDist x)
  have hInput : input = energyInputAtCap q hq n (cap (b j)) C η hη hsmall j hcap := by
    simp only [input, paddedEnergyInput, dite_eq_left hcap]
  let sites := square 0 (1024*2^(n j))
  let exterior : Config := fun _ ↦ Pairing.straight
  let tile := fun x ↦ (Q x).nominationTile (cap (b j))
  let mass := nominationConstant q hq (b j) η
  let hC' (f : sites → Pairing) (x : Center q hq n j) :
      (∑ y ∈ (tile x).sites, (tile x).siteMass q mass (fill sites exterior f) y) ≤ 1 :=
    ((Q x).nomination_mass_cap _ _ hq _ _ _ _ hη hcap hsmall).trans ENNReal.half_le_self
  dsimp only [μ]
  rw [hInput]
  have hLaw : (energyInputAtCap q hq n (cap (b j)) C η hη hsmall j hcap).law s =
      physicalEnergyLaw sites (square 0 (energyRadius n j)) exterior tile q hq mass hC'
        Finset.univ D.distance D.threshold D.start D.time D.alpha := by
    unfold EnergyInput.law
    change physicalEnergyLaw sites (square 0 (energyRadius n j)) exterior tile q hq mass hC'
      Finset.univ (centerDistance q hq n 0 j) D.threshold D.start D.time D.alpha = _
    rw [hEq]
  rw [hLaw]
  exact ofReal_physicalEnergyLaw_longCount_eq sites (square 0 (energyRadius n j))
    exterior tile q hq mass hC' D hs (proximity_mono q hq n hm) (proximity_nonneg q hq n hm s)
    (alpha_nonneg q hq n j) threshold


theorem paddedEnergyInput_global_half_cap (cap : ℕ → ℕ) (C η : ℝ) (hC : 0 ≤ C)
    (hη : 0 ≤ η) (hsmall : (4*C^2)*η ≤ 1/2) (j : ℕ) (ω : Config) (x : Center q hq n j) :
    let input := paddedEnergyInput q hq n cap C η hC hη hsmall j
    (∑ y ∈ (input.tile x).sites, (input.tile x).siteMass q input.mass ω y) ≤ 1/2 := by
  dsimp only
  unfold paddedEnergyInput
  split
  next hcap =>
    exact (centredNominationSquare (tileCenter 0 (b j) x.val) (2^(b j-1))
      (by positivity)).nomination_mass_cap _ _ hq _ _ _ ω hη hcap hsmall
  next =>
    have hzero : ((0 : ℕ) : ℝ) ≤ C * κ q hq (b j) := by
      rw [Nat.cast_zero]
      exact mul_nonneg hC (zero_le_one.trans (one_le_κ q hq _))
    exact (centredNominationSquare (tileCenter 0 (b j) x.val) (2^(b j-1))
      (by positivity)).nomination_mass_cap _ _ hq _ _ _ ω hη hzero hsmall

theorem paddedEnergyInput_global_cap (cap : ℕ → ℕ) (C η : ℝ) (hC : 0 ≤ C)
    (hη : 0 ≤ η) (hsmall : (4*C^2)*η ≤ 1/2) (j : ℕ) (ω : Config) (x : Center q hq n j) :
    let input := paddedEnergyInput q hq n cap C η hC hη hsmall j
    (∑ y ∈ (input.tile x).sites, (input.tile x).siteMass q input.mass ω y) ≤ 1 :=
  (paddedEnergyInput_global_half_cap q hq n cap C η hC hη hsmall j ω x).trans
    ENNReal.half_le_self

theorem paddedEnergyInput_tile_dist (cap : ℕ → ℕ) (C η : ℝ) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hsmall : (4*C^2)*η ≤ 1/2) (j : ℕ) (x : Center q hq n j) {v : Vertex} :
    let input := paddedEnergyInput q hq n cap C η hC hη hsmall j
    v ∈ (input.tile x).sites →
      dist (tileCenter input.anchor (b j) x.val).toPoint v.toPoint ≤ mesh q hq n j := by
  dsimp only
  unfold paddedEnergyInput
  split <;> intro hv <;>
    change v ∈ (centredNominationSquare (tileCenter 0 (b j) x.val) (2^(b j-1))
      (by positivity)).rectangle.vertices at hv <;>
    exact (dist_toPoint_le_of_mem_square (centredNominationSquare_vertices_subset _ _ _ hv)).trans
      (by
        unfold mesh
        push_cast
        exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))

set_option maxHeartbeats 700000 in
/-- Transfer the regional wire exception to the exact same chosen energy
law as the initial dyadic count. -/
theorem paddedEnergyInput_wireFailure_le {j : ℕ} (cap : ℕ → ℕ) (C η : ℝ)
    (hC : 0 ≤ C) (hη : 0 ≤ η) (hsmall : (4*C^2)*η ≤ 1/2) (hcap : (cap (b j) : ℝ) ≤ C * κ q hq (b j))
    (hm : 0 < M j) (s threshold : ℝ) (hs : S j ≤ s) :
    let input := paddedEnergyInput q hq n cap C η hC hη hsmall j
    let D := wireClockTest q hq n (grid := centerIndices q hq n j) 0 j s
    let Q (x : Center q hq n j) :=
      centredNominationSquare (tileCenter 0 (b j) x.val) (2^(b j-1)) (by positivity)
    let cut := square 0 (energyRadius n j)
    let μ := squareExposureLaw input.sites input.exterior Q (fun _ ↦ cap (b j)) q hq (b j)
      η C hη (fun _ ↦ hcap) hsmall
    input.law s (chosenWireFailure input.exterior threshold) ≤
      μ {z | ∃ (w : WireEnd cut (sampledCutActive D input.exterior cut z)) (p t : ℝ),
        0 ≤ p ∧ t ≤ 1 ∧ w.hasSpan (fill input.sites input.exterior z.1) p t threshold} := by
  intro input D Q cut μ
  have hDist (x y : Center q hq n j) : centerDistance q hq n 0 j x y = D.distance x y := by
    change ((latticeSeparation (tileCenter 0 (b j) x.val) (tileCenter 0 (b j) y.val) : ℕ) : ℝ) =
      dist (tileCenter 0 (b j) x.val).toPoint (tileCenter 0 (b j) y.val).toPoint
    rw [tileSeparation_eq, tileCenter_dist_eq]
  have hEq : centerDistance q hq n 0 j = D.distance := funext fun x ↦ funext (hDist x)
  have hInput : input = energyInputAtCap q hq n (cap (b j)) C η hη hsmall j hcap := by
    simp only [input, paddedEnergyInput, dite_eq_left hcap]
  let sites := square 0 (1024*2^(n j))
  let exterior : Config := fun _ ↦ Pairing.straight
  let tile := fun x ↦ (Q x).nominationTile (cap (b j))
  let mass := nominationConstant q hq (b j) η
  let hC' (f : sites → Pairing) (x : Center q hq n j) :
      (∑ y ∈ (tile x).sites, (tile x).siteMass q mass (fill sites exterior f) y) ≤ 1 :=
    ((Q x).nomination_mass_cap _ _ hq _ _ _ _ hη hcap hsmall).trans ENNReal.half_le_self
  let read := SquareSample.fromExposure sites cut exterior Finset.univ
    D.distance D.threshold D.start D.time D.alpha
  have hread : Measurable read := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _
    hs (proximity_mono q hq n hm) (proximity_nonneg q hq n hm s) (alpha_nonneg q hq n j)
  dsimp only [μ]
  rw [hInput]
  have hLaw : (energyInputAtCap q hq n (cap (b j)) C η hη hsmall j hcap).law s =
      (finiteExposureLaw sites exterior tile q hq mass hC').map read := by
    unfold EnergyInput.law
    change physicalEnergyLaw sites cut exterior tile q hq mass hC'
      Finset.univ (centerDistance q hq n 0 j) D.threshold D.start D.time D.alpha = _
    rw [hEq]
    rfl
  rw [hLaw]
  change (Measure.map read (finiteExposureLaw sites exterior tile q hq mass hC'))
    (chosenWireFailure (inside := cut) exterior threshold) ≤ _
  rw [Measure.map_apply hread ((Set.to_countable _).measurableSet)]
  apply measure_mono
  intro z hz
  change (read z) ∈ chosenWireFailure exterior threshold at hz
  change ∃ (w : WireEnd cut (sampledCutActive D exterior cut z)) (p t : ℝ),
    0 ≤ p ∧ t ≤ 1 ∧ w.hasSpan (fill sites exterior z.1) p t threshold
  have ha : (read z).active = sampledCutActive D exterior cut z := by
    rw [SquareSample.fromExposure_active_eq, sampledActiveVertices_eq_sampledCutActive]
  rw [← ha]
  obtain ⟨w, hw⟩ := hz
  refine ⟨w, 0, 1, le_rfl, le_rfl, ?_⟩
  have hfield : ∀ x ∈ spliceInterior cut (read z).active,
      (read z).field exterior x = fill sites exterior z.1 x := by
    intro x hx
    exact SquareSample.fromExposure_field_eq_of_mem _ _ _ _ _ _ _ _ _ _
      (Finset.mem_sdiff.mp hx).1
  unfold WireEnd.hasSpan at hw ⊢
  rw [← w.trace_eq_of_agree_inactive hfield]
  exact hw

set_option maxHeartbeats 1500000 in
/-- Actual initial expected counts for every dyadic threshold on the chosen
finite energy law. The bounded depths are estimated by packing and the
remaining depths use the checked half-depth entrance iteration. -/
private theorem exists_chosenEnergy_wire_estimates_insertion
    (h : Tendsto (fun j ↦ K j / heightBudget (n j)) atTop atTop)
    (hbest : ∀ j v, v ≤ n j → κ q hq v ≤ K j) :
    ∃ (input : ∀ j, EnergyInput q hq n j) (C Cwire cwire : ℝ),
      0 ≤ C ∧ 0 ≤ Cwire ∧ 0 < cwire ∧ (∀ j, (input j).anchor = 0) ∧
      (∀ j, square 0 (1024 * 2^(n j)) ⊆ (input j).sites) ∧
      (∀ j ω x, (∑ y ∈ ((input j).tile x).sites, ((input j).tile x).siteMass q
        (input j).mass ω y) ≤ 1/2) ∧
      (∀ j x v, v ∈ ((input j).tile x).sites →
        dist (tileCenter (input j).anchor (b j) x.val).toPoint v.toPoint ≤ mesh q hq n j) ∧
      (∀ᶠ j in atTop, ∀ l : ℕ,
        (∫ a, a.longCount (input j).exterior (diameterScale (D0 j) l) ∂(input j).law (S j)) ≤
          (C * M j) * (1 + (energyGeometry q hq n (input j).anchor j).side /
            diameterScale (D0 j) l)^2 *
          ((((2 : ℝ)^l)^(3 : ℝ)) * Real.exp (-(Real.log 2/16) * Real.sqrt ((2 : ℝ)^l))) ) ∧
      (∀ᶠ j in atTop, ∀ s, S j ≤ s → s ≤ T j →
        (input j).law s (chosenWireFailure (input j).exterior (blockSide q hq n j s / M j)) ≤
          ENNReal.ofReal (Cwire * Real.exp (-cwire * (M j)^2))) := by
  obtain ⟨B,hback,_⟩ := ExactTubeParameters.backwardPackingBound_and_regularAt q hq
  have hB : 0 ≤ B := by
    have hp := zero_lt_one.trans_le (one_le_κ q hq 0)
    have hh := hback 0 0 (by decide)
    norm_num at hh
    exact zero_le_one.trans ((le_mul_iff_one_le_left hp).mp hh)
  let Cmatch := max 1 (2 * Real.sqrt (2*B))
  let β := (Real.sqrt (40*Cmatch))⁻¹
  have hCmatch : 0 < Cmatch := zero_lt_one.trans_le (le_max_left _ _)
  have hU : 1 ≤ Cmatch^2 := one_le_pow₀ (le_max_left _ _)
  have hβ : 0 < β := inv_pos.mpr (Real.sqrt_pos_of_pos (by positivity))
  obtain ⟨cap,C,η,Kseed,Kcell,δ,τ,Cwire,Kmean,Nmin,hη,hsmall,hC,_,_,hδ,hτ,hCwire,hKmean,hSup⟩ :=
    exists_squareExposureLaw_entranceMeans_and_wire_tail q hq (Cmatch^2) (B+740353) β
      (by positivity) (by positivity) hβ
  let input := paddedEnergyInput q hq n cap C η hC.le hη hsmall
  let c := Real.log 2 / 16
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let Ksmall : ℝ := 2 * (4*(Nmin : ℝ)+5)^2 * (2*B)
  let Cdecay : ℝ := 1440 / (Real.log 2 / 32)^6
  let Kall := max (Cdecay*Kmean) (Ksmall * Real.exp (c * Real.sqrt Nmin))
  have hKsmall : 0 ≤ Ksmall := by unfold Ksmall; positivity
  have hKall : 0 ≤ Kall := (mul_nonneg (by unfold Cdecay; positivity) hKmean).trans (le_max_left _ _)
  let cwire := Real.log 2 / 32 * β / 2
  have hcwire : 0 < cwire := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    unfold cwire
    positivity
  refine ⟨input, 102400*Kall, Cwire, cwire, by positivity, hCwire, hcwire,
    fun j ↦ paddedEnergyInput_anchor q hq n cap C η hC.le hη hsmall j,
    fun j ↦ (paddedEnergyInput_sites q hq n cap C η hC.le hη hsmall j).ge,
    fun j ω x ↦ paddedEnergyInput_global_half_cap q hq n cap C η hC.le hη hsmall j ω x,
    fun j x _ ↦ paddedEnergyInput_tile_dist q hq n cap C η hC.le hη hsmall j x, ?_, ?_⟩
  case refine_1 =>
    filter_upwards [initialWireBudget_eventually q hq n h hbest (Kseed := Kseed) (Kcell := Kcell) hB hδ hτ hback] with j hPar l
    let R := energyRadius n j
    let H := (2 : ℕ)^(n j)
    let a := i j
    let step := (2 : ℕ)^a
    let u := a-6
    let N := 4*(2 : ℕ)^l
    let dTest := diameterScale (D0 j) l
    let X := ((2 : ℝ)^l)^3 * Real.exp (-c * Real.sqrt ((2 : ℝ)^l))
    let D := wireClockTest q hq n (grid := centerIndices q hq n j) 0 j (S j)
    let Q (x : Center q hq n j) :=
      centredNominationSquare (tileCenter 0 (b j) x.val) (2^(b j-1)) (by positivity)
    obtain ⟨hcap, hProvider⟩ := hSup (b j) hPar.meshIndex hPar.meshPacking
    let μ := squareExposureLaw (input j).sites (input j).exterior Q (fun _ ↦ cap (b j)) q hq
      (b j) η C hη (fun _ ↦ hcap) hsmall
    have hMpos := zero_lt_one.trans_le hPar.moderate
    have hR : R ≤ H := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have hH : 0 < H := by dsimp [H]; positivity
    have hN4 : 4 ≤ N := by
      dsimp only [N]
      have hp : 0 < (2 : ℕ)^l := by positivity
      omega
    have ht : 0 < step := by dsimp [step]; positivity
    have hr4 : 4 ≤ N*step := hN4.trans (Nat.le_mul_of_pos_right _ ht)
    have hθ : 20 * ((N*step : ℕ) : ℝ) = dTest := initialWire_dyadic_threshold q hq n j l
    have ha : u+6 = a := by
      dsimp [u, a]
      have := hPar.indexSep
      have := hPar.meshIndex
      omega
    have hlarge : u+11 = a+5 := by omega
    have hsites : square 0 (1024*H) ⊆ (input j).sites :=
      (paddedEnergyInput_sites q hq n cap C η hC.le hη hsmall j).ge
    have hAnchor : (input j).anchor = 0 :=
      paddedEnergyInput_anchor q hq n cap C η hC.le hη hsmall j
    have hCut : ∀ z : ExposureOutcome (Center q hq n j) (input j).sites,
        ∀ x ∈ spliceInterior (square 0 R) (sampledCutActive D (input j).exterior (square 0 R) z),
          x ∉ entranceActiveVertices (entranceSampleTest D (input j).exterior z) z.2.2 ∅ :=
      fun z x hx ↦ planeActive_disjoint_spliceInterior D rfl (input j).exterior _ z x hx
    have hObs : ENNReal.ofReal (∫ z, z.longCount (input j).exterior dTest ∂(input j).law (S j)) =
        ∫⁻ z, (longWireCount (square 0 R) (sampledCutActive D (input j).exterior (square 0 R) z)
          (fill (input j).sites (input j).exterior z.1) dTest : ℝ≥0∞) ∂μ :=
      ofReal_paddedEnergyInput_longCount q hq n cap C η hC.le hη hsmall hcap hMpos _ _ le_rfl
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hGeo : (energyGeometry q hq n (input j).anchor j).side = 2*(R : ℝ)+1 := rfl
    rw [hGeo, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    change (∫ z, z.longCount (input j).exterior dTest ∂(input j).law (S j)) ≤
      (102400*Kall*M j) * (1+(2*(R : ℝ)+1)/dTest)^2 * X
    by_cases hlong : dTest ≤ 3*(2*(R : ℝ)+1)
    · have hDepth : N*step ≤ H := by
        have hr : (R : ℝ) ≤ H := by exact_mod_cast hR
        have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
        have hh : ((N*step : ℕ) : ℝ) ≤ H := by linarith only [hθ, hlong, hr, hH']
        exact_mod_cast hh
      have hMean : ∀ v ∈ wireCoverCenters 0 R (N*step),
          sampleEntranceMean μ D (input j).exterior v (N*step) ((N/2)*step) ≤ Kall * M j * X := by
        intro v hv
        by_cases hRec : Nmin ≤ N
        · have hW : WireExposureWindows (input j).sites (centerIndices q hq n j) 0 0 R N u (b j) (u+11) := by
            apply wireExposureWindows_of_paddedEnergyDomain (n := n j) _ hsites hR
            · rw [ha]; have := hPar.indexSep; omega
            · rw [ha]; exact hPar.indexLe
            · omega
            · rwa [ha]
          have hgaps : 9*step ≤ (2 : ℕ)^(a+5) := by
            rw [pow_add]
            dsimp only [step]
            omega
          have hls : b j+10 ≤ a+5 := by have := hPar.indexSep; omega
          have hI := initialWire_matching_intensity q hq n j
          have hIhi : Real.exp (-(S j)) * ((2 : ℝ)^a / (2 : ℝ)^(b j))^2 ≤ Cmatch^2*κ q hq a := by
            change Real.exp (-(S j)) * (initialRadius q hq n j / mesh q hq n j)^2 ≤ _
            rw [hI]
            exact le_mul_of_one_le_left (zero_le_one.trans (one_le_κ q hq a)) hU
          have hshort : D.alpha * D.threshold D.time ≤ ((2^(a+5) : ℕ) : ℝ) := by
            push_cast
            exact hPar.short_le
          have hprox : D.threshold D.time ≤ (step : ℝ) := by
            change proximity q hq n j (S j) ≤ ((2^a : ℕ) : ℝ)
            push_cast
            exact hPar.proximity_le
          have hCrowd : 9*D.alpha^2 + 9*Real.exp 1*(⌈D.time-D.start⌉₊+1 : ℕ)/(M j)^2 ≤ τ := by
            change 9*alpha q hq n j^2 + 9*Real.exp 1*(⌈S j-S j⌉₊+1 : ℕ)/(M j)^2 ≤ τ
            simpa only [sub_self, Nat.ceil_zero, zero_add, Nat.cast_one, mul_one] using hPar.crowding
          have hP := hProvider (input j).sites (centerIndices q hq n j) (input j).exterior
            0 0 R N u (u+11) D (M j) dTest
          simp only [ha, hlarge] at hP
          have hmean := (hP (by have := hPar.indexSep; omega) hPar.scaleSep hls hgaps hPar.cellPacking
            hRec (by simpa only [hlarge] using hW) hMpos hPar.start_nonneg le_rfl hPar.alpha_bounds
            (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ _ ↦ Set.subset_univ _)
            hprox hPar.margin hshort hI.ge hIhi hPar.reciprocal hCrowd).1 v hv
          calc
            _ ≤ Kmean * (N : ℝ)^3 * κ q hq a * (1/2 : ℝ)^((Nat.sqrt N+1)/16) := hmean
            _ = Kmean * κ q hq a * ((N : ℝ)^3 * (1/2 : ℝ)^((Nat.sqrt N+1)/16)) := by ring
            _ ≤ Kmean * κ q hq a * (Cdecay*X) := mul_le_mul_of_nonneg_left
              (by simpa only [X, N, c, Cdecay] using dyadicEntrance_decay l)
              (mul_nonneg hKmean (zero_le_one.trans (one_le_κ q hq a)))
            _ = (Cdecay*Kmean) * κ q hq a * X := by ring
            _ ≤ Kall * M j * X := mul_le_mul_of_nonneg_right
              (mul_le_mul (le_max_left _ _) hPar.initialPacking
                (zero_le_one.trans (one_le_κ q hq a)) hKall) hX
        · let u0 := a-1
          have ha' : u0+1 = a := by
            dsimp [u0,a]; have := hPar.indexSep; omega
          have hbase : 4*(2 : ℕ)^u0 ≤ (N/2)*step := by
            have he : step = 2^u0 * 2 := by dsimp only [step]; rw [← ha', pow_succ]
            rw [he]
            have hh : 2 ≤ N/2 := by omega
            nlinarith only [Nat.mul_le_mul_right ((2 : ℕ)^u0) hh]
          have hp : (2 : ℕ)^u0 ≤ H := Nat.pow_le_pow_right (by decide) (by have := hPar.indexLe; omega)
          have hw p (hp' : p ∈ wireCoverCenters v (N*step) (8*(2^u0-1))) :
              square p (8*2^u0+1) ⊆ (input j).sites :=
            packingWindows_of_paddedEnergyDomain _ hsites hH hR hDepth hp hv hp'
          have hmean := finiteExposureLaw_sampleEntranceMean_le_packing
            (input j).sites (input j).exterior (fun x ↦ (Q x).nominationTile (cap (b j))) q hq
            (nominationConstant q hq (b j) η)
            (fun f x ↦ ((Q x).nomination_mass_cap _ _ hq _ _ _ _ hη hcap hsmall).trans ENNReal.half_le_self)
            D v (Nat.mul_le_mul_right step (Nat.div_le_self N 2)) u0 hbase hw
            le_rfl (proximity_mono q hq n hMpos) (proximity_nonneg q hq n hMpos _) hPar.alpha_bounds.1
          have hCard : ((wireCoverCenters v (N*step) (8*(2^u0-1))).card : ℝ) ≤ (4*(Nmin : ℝ)+5)^2 := by
            have hh := boundedDepth_packingCover_card v N u0
            rw [ha'] at hh
            exact_mod_cast hh.trans (Nat.pow_le_pow_left (by omega) 2)
          have hPack : κ q hq u0 ≤ (2*B)*M j := by
            have hb := hback u0 a (by omega)
            rw [show a-u0 = 1 by omega, pow_one, mul_comm B 2] at hb
            exact hb.trans (mul_le_mul_of_nonneg_left hPar.initialPacking (by positivity))
          have hRpow : (1 : ℝ) ≤ ((2 : ℝ)^l)^3 := one_le_pow₀ (one_le_pow₀ (by norm_num))
          have hNl : ((2 : ℕ)^l : ℝ) ≤ (Nmin : ℝ) := by
            have hn : (2 : ℕ)^l ≤ N := by dsimp only [N]; omega
            exact_mod_cast hn.trans (by omega : N ≤ Nmin)
          have hXR : 1 ≤ Real.exp (c*Real.sqrt Nmin) * X := by
            unfold X
            rw [mul_left_comm, ← Real.exp_add]
            apply one_le_mul_of_one_le_of_one_le hRpow
            apply Real.one_le_exp
            have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNl) hc.le
            push_cast at hh
            linarith only [hh]
          calc
            _ ≤ 2 * (wireCoverCenters v (N*step) (8*(2^u0-1))).card * κ q hq u0 := hmean
            _ ≤ 2 * (4*(Nmin : ℝ)+5)^2 * ((2*B)*M j) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hCard (by norm_num)) hPack
                (zero_le_one.trans (one_le_κ q hq u0)) (by positivity)
            _ = Ksmall*M j := by unfold Ksmall; ring
            _ ≤ (Ksmall*M j)*(Real.exp (c*Real.sqrt Nmin)*X) :=
              le_mul_of_one_le_right (by positivity) hXR
            _ = (Ksmall*Real.exp (c*Real.sqrt Nmin))*M j*X := by ring
            _ ≤ Kall * M j * X := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hMpos.le) hX
      have hK : 0 ≤ Kall*M j*X := by positivity
      have hCount := lintegral_sampleLongWireCount_le μ D (input j).exterior 0 R N step hr4
        dTest hθ.le le_rfl (proximity_mono q hq n hMpos) (proximity_nonneg q hq n hMpos _)
        hPar.alpha_bounds.1 (sampledCutActive D (input j).exterior (square 0 R)) hCut _ hMean
      have hCard := wireCover_card_le_diameterRatio 0 R (N*step) (by omega)
      rw [hθ] at hCard
      have hCount' : ENNReal.ofReal (∫ z, z.longCount (input j).exterior dTest ∂(input j).law (S j)) ≤
          ENNReal.ofReal (((wireCoverCenters 0 R (N*step)).card : ℝ) * (Kall*M j*X)) := by
        rw [hObs, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        exact hCount
      have hReal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤
          ((wireCoverCenters 0 R (N*step)).card : ℝ) * (Kall*M j*X))).mp hCount'
      refine hReal.trans ((mul_le_mul_of_nonneg_right hCard hK).trans_eq ?_)
      ring
    · have hZ : ENNReal.ofReal (∫ z, z.longCount (input j).exterior dTest ∂(input j).law (S j)) = 0 := by
        rw [hObs]
        simp_rw [longWireCount_eq_zero_of_cutDiameter _ _ (le_of_not_ge hlong), Nat.cast_zero,
          lintegral_zero]
      have hh : (∫ z, z.longCount (input j).exterior dTest ∂(input j).law (S j)) ≤ 0 :=
        ENNReal.ofReal_eq_zero.mp hZ
      exact hh.trans (by positivity)

  case refine_2 =>
    have hBudget := wireScalarBudget_eventually q hq n h hbest (Kseed := Kseed) (Kcell := Kcell)
      hB (show (0 : ℝ) ≤ 12 by norm_num) hback hδ hτ Nmin
    have hPar := initialWireBudget_eventually q hq n h hbest (Kseed := Kseed)
      (Kcell := Kcell) hB hδ hτ hback
    filter_upwards [hBudget, hPar] with j hBudgetJ hp s hs ht
    obtain ⟨hcap, hProvider⟩ := hSup (b j) hp.meshIndex hp.meshPacking
    let H := (2 : ℕ)^(n j)
    let R := energyRadius n j
    let θ := blockSide q hq n j s / M j
    let D := wireClockTest q hq n (grid := centerIndices q hq n j) 0 j s
    let Q (x : Center q hq n j) :=
      centredNominationSquare (tileCenter 0 (b j) x.val) (2^(b j-1)) (by positivity)
    let μ := squareExposureLaw (input j).sites (input j).exterior Q (fun _ ↦ cap (b j)) q hq
      (b j) η C hη (fun _ ↦ hcap) hsmall
    have hR : R ≤ H := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have hMpos := zero_lt_one.trans_le hp.moderate
    have hsites : square 0 (1024*H) ⊆ (input j).sites :=
      (paddedEnergyInput_sites q hq n cap C η hC.le hη hsmall j).ge
    let cut := square 0 R
    let active := sampledCutActive (sites := (input j).sites) D (input j).exterior cut
    refine (paddedEnergyInput_wireFailure_le q hq n cap C η hC.le hη hsmall hcap hMpos s θ hs).trans ?_
    change μ {z | ∃ (w : WireEnd cut (active z)) (p t : ℝ),
      0 ≤ p ∧ t ≤ 1 ∧ w.hasSpan (fill (input j).sites (input j).exterior z.1) p t θ} ≤ _
    by_cases hθ : θ ≤ 12 * (H : ℝ)
    · obtain ⟨a, han, N, hr⟩ := hBudgetJ s hs ht (by simpa only [H, finalSide, Nat.cast_pow,
        Nat.cast_ofNat] using hθ)
      let u := a-6
      let step := (2 : ℕ)^a
      have hu : u+6 = a := by dsimp [u]; have := hr.index_sep; have := hp.meshIndex; omega
      have hlarge : u+11 = a+5 := by omega
      have hDepth : N*step ≤ H := by
        have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg _
        have hh : ((N*step : ℕ) : ℝ) ≤ H := by linarith only [hr.span, hθ, hH]
        exact_mod_cast hh
      have hNpos : 0 < N := by
        have hn : (0 : ℝ) < N := (by positivity : 0 < β^2*(M j)^4).trans_le hr.coverDepth_lower
        exact_mod_cast hn
      have hWindows : WireExposureWindows (input j).sites (centerIndices q hq n j) 0 0 R N u (b j)
          (a+5) := by
        rw [← hlarge]
        apply wireExposureWindows_of_paddedEnergyDomain (n := n j) _ hsites hR
        · rw [hu]; have := hr.index_sep; omega
        · rw [hu]; exact han
        · exact hNpos
        · rwa [hu]
      have hCover : (((2 * ((R+1) / (N*step/8+1) + 1) + 1)^2 : ℕ) : ℝ) ≤
          Real.exp ((Real.log 2/32) * β * (M j)^2 / 4) := by
        have hd : (R+1)/(N*step/8+1) ≤ (H+1)/(N*step/8+1) :=
          Nat.div_le_div_right (Nat.succ_le_succ hR)
        have hh : (2*((R+1)/(N*step/8+1)+1)+1)^2 ≤ (2*((H+1)/(N*step/8+1)+1)+1)^2 :=
          Nat.pow_le_pow_left (by omega) 2
        exact (Nat.cast_le.mpr hh).trans hr.cover_size
      have hsep : b j ≤ a := by have := hr.index_sep; omega
      have hgaps : 9*step ≤ (2 : ℕ)^(a+5) := by rw [pow_add]; dsimp only [step]; omega
      have hl : b j+10 ≤ a+5 := by have := hr.index_sep; omega
      have hshort : D.alpha * D.threshold D.time ≤ ((2^(a+5) : ℕ) : ℝ) := by
        push_cast
        exact hr.short_le
      have hprox : D.threshold D.time ≤ (step : ℝ) := by
        change proximity q hq n j s ≤ ((2^a : ℕ) : ℝ)
        push_cast
        exact hr.proximity_le
      have hP := hProvider (input j).sites (centerIndices q hq n j) (input j).exterior
        0 0 R N u (u+11) D (M j) θ
      simp only [hu, hlarge] at hP
      exact (hP hsep hr.scale_sep hl hgaps hr.cellPacking hr.coverDepth hWindows
        hMpos hr.start_nonneg hs hr.alpha_bounds (fun _ _ ↦ rfl) (fun _ ↦ rfl)
        (fun _ _ _ _ ↦ Set.subset_univ _) hprox hr.anchor_margin hshort hr.intensity_lower
        hr.intensity_upper hr.reciprocal hr.crowding).2 hr.cellPacking_upper hr.coverDepth_lower
        hr.span hCover active (fun z x hx ↦
          planeActive_disjoint_spliceInterior D rfl (input j).exterior cut z x hx)
    · have hEmpty : {z | ∃ (w : WireEnd cut (active z)) (p t : ℝ),
          0 ≤ p ∧ t ≤ 1 ∧ w.hasSpan (fill (input j).sites (input j).exterior z.1) p t θ} =
          (∅ : Set (ExposureOutcome (Center q hq n j) (input j).sites)) := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro z ⟨w,p,t,hp',ht',hw⟩
        have hcap := square_wire_span_le w _ hp' ht' hw
        push_cast at hcap
        have hHnat : 0 < H := by dsimp [H]; positivity
        have hH : (1 : ℝ) ≤ H := by exact_mod_cast hHnat
        have hRH : (R : ℝ) ≤ H := by exact_mod_cast hR
        exact hθ (by linarith only [hcap,hH,hRH])
      rw [hEmpty, measure_empty]
      exact bot_le

theorem exists_chosenEnergy_initialWireCounts
    (h : Tendsto (fun j ↦ K j / heightBudget (n j)) atTop atTop)
    (hbest : ∀ j v, v ≤ n j → κ q hq v ≤ K j) :
    ∃ (input : ∀ j, EnergyInput q hq n j) (C : ℝ), 0 ≤ C ∧ (∀ j, (input j).anchor = 0) ∧
      ∀ᶠ j in atTop, ∀ l : ℕ,
        (∫ a, a.longCount (input j).exterior (diameterScale (D0 j) l) ∂(input j).law (S j)) ≤
          (C * M j) * (1 + (energyGeometry q hq n (input j).anchor j).side /
            diameterScale (D0 j) l)^2 *
          ((((2 : ℝ)^l)^(3 : ℝ)) * Real.exp (-(Real.log 2/16) * Real.sqrt ((2 : ℝ)^l))) := by
  obtain ⟨input, C, _, _, hC, _, _, hAnchor, _, _, _, hInit, _⟩ :=
    exists_chosenEnergy_wire_estimates_insertion q hq n h hbest
  exact ⟨input, C, hC, hAnchor, hInit⟩

/-- Initial dyadic wire counts and the uniform wire tail on the same physical law. -/
theorem exists_chosenEnergy_wire_estimates
    (h : Tendsto (fun j ↦ K j / heightBudget (n j)) atTop atTop)
    (hbest : ∀ j v, v ≤ n j → κ q hq v ≤ K j) :
    ∃ (input : ∀ j, EnergyInput q hq n j) (C Cwire cwire : ℝ),
      0 ≤ C ∧ 0 ≤ Cwire ∧ 0 < cwire ∧ (∀ j, (input j).anchor = 0) ∧
      (∀ j ω x, (∑ y ∈ ((input j).tile x).sites, ((input j).tile x).siteMass q
        (input j).mass ω y) ≤ 1) ∧
      (∀ j x v, v ∈ ((input j).tile x).sites →
        dist (tileCenter (input j).anchor (b j) x.val).toPoint v.toPoint ≤ mesh q hq n j) ∧
      (∀ᶠ j in atTop, ∀ l : ℕ,
        (∫ a, a.longCount (input j).exterior (diameterScale (D0 j) l) ∂(input j).law (S j)) ≤
          (C * M j) * (1 + (energyGeometry q hq n (input j).anchor j).side /
            diameterScale (D0 j) l)^2 *
          ((((2 : ℝ)^l)^(3 : ℝ)) * Real.exp (-(Real.log 2/16) * Real.sqrt ((2 : ℝ)^l))) ) ∧
      (∀ᶠ j in atTop, ∀ s, S j ≤ s → s ≤ T j →
        (input j).law s (chosenWireFailure (input j).exterior (blockSide q hq n j s / M j)) ≤
          ENNReal.ofReal (Cwire * Real.exp (-cwire * (M j)^2))) := by
  obtain ⟨input,C,Cwire,cwire,hC,hCW,hcW,hanchor,_,hhalf,htile,hinit,hwire⟩ :=
    exists_chosenEnergy_wire_estimates_insertion q hq n h hbest
  exact ⟨input,C,Cwire,cwire,hC,hCW,hcW,hanchor,
    fun j ω x ↦ (hhalf j ω x).trans ENNReal.half_le_self,htile,hinit,hwire⟩

/-- Both endpoint bounds hold for the same chosen physical energy law. -/
theorem exists_chosenEnergy_endpoints
    (h : Tendsto (fun j ↦ K j / heightBudget (n j)) atTop atTop)
    (hbest : ∀ j v, v ≤ n j → κ q hq v ≤ K j) :
    ∃ (input : ∀ j, EnergyInput q hq n j) (c U : ℝ), 0 < c ∧ (∀ j, (input j).anchor = 0) ∧
      ∀ᶠ j in atTop, 0 < (input j).expectedEnergy (S j) ∧
        (input j).expectedEnergy (S j) ≤ U*M j ∧ c*K j ≤ (input j).expectedEnergy (T j) := by
  obtain ⟨input,C,hC,hAnchor,hw⟩ := exists_chosenEnergy_initialWireCounts q hq n h hbest
  obtain ⟨c,U,hc,hEnds⟩ := chosenEnergy_endpoints_of_initialWireTail q hq n h input hAnchor
    hC (div_pos (Real.log_pos (by norm_num)) (by norm_num)) hw
  exact ⟨input,c,U,hc,hAnchor,hEnds⟩

/-- Both energy endpoints and the time-uniform regional wire exception
hold on one chosen physical law, with the global cap, tile bounds,
and padding needed by the actual insertion outputs. The half cap
ensures the cleared nomination has mass at least one half. -/
theorem exists_chosenEnergy_insertion_input
    (h : Tendsto (fun j ↦ K j / heightBudget (n j)) atTop atTop)
    (hbest : ∀ j v, v ≤ n j → κ q hq v ≤ K j) :
    ∃ (input : ∀ j, EnergyInput q hq n j) (c U Cwire cwire : ℝ),
      0 < c ∧ 0 ≤ Cwire ∧ 0 < cwire ∧ (∀ j, (input j).anchor = 0) ∧
      (∀ j, square 0 (1024 * 2^(n j)) ⊆ (input j).sites) ∧
      (∀ j ω x, (∑ y ∈ ((input j).tile x).sites, ((input j).tile x).siteMass q
        (input j).mass ω y) ≤ 1/2) ∧
      (∀ j x v, v ∈ ((input j).tile x).sites →
        dist (tileCenter (input j).anchor (b j) x.val).toPoint v.toPoint ≤ mesh q hq n j) ∧
      (∀ᶠ j in atTop, 0 < (input j).expectedEnergy (S j) ∧
        (input j).expectedEnergy (S j) ≤ U*M j ∧ c*K j ≤ (input j).expectedEnergy (T j)) ∧
      (∀ᶠ j in atTop, ∀ s, S j ≤ s → s ≤ T j →
        (input j).law s (chosenWireFailure (input j).exterior (blockSide q hq n j s / M j)) ≤
          ENNReal.ofReal (Cwire * Real.exp (-cwire * (M j)^2))) := by
  obtain ⟨input,C,Cwire,cwire,hC,hCwire,hcwire,hAnchor,hSites,hCap,hTile,hInit,hWire⟩ :=
    exists_chosenEnergy_wire_estimates_insertion q hq n h hbest
  obtain ⟨c,U,hc,hEnds⟩ := chosenEnergy_endpoints_of_initialWireTail q hq n h input hAnchor
    hC (div_pos (Real.log_pos (by norm_num)) (by norm_num)) hInit
  exact ⟨input,c,U,Cwire,cwire,hc,hCwire,hcwire,hAnchor,hSites,hCap,hTile,hEnds,hWire⟩

/-- Both energy endpoints and the time-uniform regional wire exception
hold on one chosen physical law, with the global cap and tile bounds
needed for the seed-resampling comparison. -/
theorem exists_chosenEnergy_endpoints_and_wireFailure
    (h : Tendsto (fun j ↦ K j / heightBudget (n j)) atTop atTop)
    (hbest : ∀ j v, v ≤ n j → κ q hq v ≤ K j) :
    ∃ (input : ∀ j, EnergyInput q hq n j) (c U Cwire cwire : ℝ),
      0 < c ∧ 0 ≤ Cwire ∧ 0 < cwire ∧ (∀ j, (input j).anchor = 0) ∧
      (∀ j ω x, (∑ y ∈ ((input j).tile x).sites, ((input j).tile x).siteMass q
        (input j).mass ω y) ≤ 1) ∧
      (∀ j x v, v ∈ ((input j).tile x).sites →
        dist (tileCenter (input j).anchor (b j) x.val).toPoint v.toPoint ≤ mesh q hq n j) ∧
      (∀ᶠ j in atTop, 0 < (input j).expectedEnergy (S j) ∧
        (input j).expectedEnergy (S j) ≤ U*M j ∧ c*K j ≤ (input j).expectedEnergy (T j)) ∧
      (∀ᶠ j in atTop, ∀ s, S j ≤ s → s ≤ T j →
        (input j).law s (chosenWireFailure (input j).exterior (blockSide q hq n j s / M j)) ≤
          ENNReal.ofReal (Cwire * Real.exp (-cwire * (M j)^2))) := by
  obtain ⟨input,c,U,Cwire,cwire,hc,hCwire,hcwire,hAnchor,_,hHalf,hTile,hEnds,hWire⟩ :=
    exists_chosenEnergy_insertion_input q hq n h hbest
  exact ⟨input,c,U,Cwire,cwire,hc,hCwire,hcwire,hAnchor,
    fun j ω x ↦ (hHalf j ω x).trans ENNReal.half_le_self,hTile,hEnds,hWire⟩

end Scales
end Lorentz.Transport
