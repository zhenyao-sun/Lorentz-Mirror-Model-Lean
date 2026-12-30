module

public import Lorentz.ExposureCoreTileCounts

@[expose] public section

namespace Lorentz.Exposure

open Classical MeasureTheory ArmCollisionSums
open scoped ENNReal

private theorem gridTileCenter_dist_ge (anchor : Vertex) (b : ℕ) {i j : Vertex} (hij : i ≠ j) :
    20 * (2 : ℝ)^b ≤ dist (tileCenter anchor b i).toPoint (tileCenter anchor b j).toPoint := by
  have hL : 1 ≤ latticeSeparation i j := by
    by_contra! h
    have hx := (max_lt_iff.mp h).1
    have hy := (max_lt_iff.mp h).2
    apply hij
    apply Prod.ext <;> omega
  rw [tileCenter_dist_eq, tileSeparation]
  push_cast
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hL)

/-- Finite sampling windows for every entrance cell used by a square
wire cover. The two packing radii include the boundary bonds. -/
structure WireExposureWindows (sites grid : Finset Vertex) (anchor origin : Vertex)
    (R N u b large : ℕ) : Prop where
  tiles : ∀ i : grid, square (tileCenter anchor b i.val) (2^(u+6+8)) ⊆ sites
  arms : ∀ i : grid, square (tileCenter anchor b i.val) (2^(large+3)) ⊆ sites
  entrance : ∀ v ∈ wireCoverCenters origin R (N * 2^(u+6)), square v (N * 2^(u+6)) ⊆ sites
  packing : ∀ v ∈ wireCoverCenters origin R (N * 2^(u+6)),
    ∀ j ∈ wireCoverCenters v (N * 2^(u+6)) (8 * (2^(u+6) - 1)), square j (8 * 2^(u+6) + 1) ⊆ sites
  cells : ∀ v ∈ wireCoverCenters origin R (N * 2^(u+6)),
    ∀ cell ∈ entranceBandCellDomain (N * 2^(u+6)) (2^(u+6)),
      square (entranceCellCenter v (2^(u+6)) cell) (10 * 2^(u+6)) ⊆ sites
  coreGrid : ∀ v ∈ wireCoverCenters origin R (N * 2^(u+6)),
    ∀ cell ∈ entranceBandCellDomain (N * 2^(u+6)) (2^(u+6)),
      square (cellGridOrigin anchor (entranceCellCenter v (2^(u+6)) cell) b)
        (2^(u+6-b) / 100) ⊆ grid

/-- All sampling windows can be chosen as one finite enlargement of
the physical field and grid. Existing sites and tile indices stay in
the enlarged domain. -/
theorem exists_wireExposureWindows (baseSites baseGrid : Finset Vertex) (anchor origin : Vertex)
    (R N u b large : ℕ) :
    ∃ sites grid, baseSites ⊆ sites ∧ baseGrid ⊆ grid ∧
      WireExposureWindows sites grid anchor origin R N u b large := by
  let step := (2 : ℕ)^(u+6)
  let cover := wireCoverCenters origin R (N * step)
  let cells := entranceBandCellDomain (N * step) step
  let centers := cover.biUnion fun v ↦ cells.image (entranceCellCenter v step)
  let demand := centers.biUnion fun center ↦
    square (cellGridOrigin anchor center b) (2^(u+6-b) / 100)
  let grid := baseGrid ∪ demand
  let tileWindows := grid.biUnion fun i ↦ square (tileCenter anchor b i) (2^(u+6+8))
  let armWindows := grid.biUnion fun i ↦ square (tileCenter anchor b i) (2^(large+3))
  let entranceWindows := cover.biUnion fun v ↦ square v (N*step)
  let packingWindows := cover.biUnion fun v ↦
    (wireCoverCenters v (N*step) (8*(step-1))).biUnion fun j ↦ square j (8*step+1)
  let cellWindows := centers.biUnion fun center ↦ square center (10*step)
  let sites := ((((baseSites ∪ tileWindows) ∪ armWindows) ∪ entranceWindows) ∪ packingWindows) ∪ cellWindows
  have center_mem (v : Vertex) (hv : v ∈ cover) (cell : Vertex) (hc : cell ∈ cells) :
      entranceCellCenter v step cell ∈ centers :=
    Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image_of_mem _ hc⟩
  refine ⟨sites, grid, fun v hv ↦ ?_, Finset.subset_union_left, ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ hv))))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, i.property, hx⟩)))))
  · intro i x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, i.property, hx⟩))))
  · intro v hv x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv, hx⟩)))
  · intro v hv j hj x hx
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨v, hv, Finset.mem_biUnion.mpr ⟨j, hj, hx⟩⟩))
  · intro v hv cell hc x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, center_mem v hv cell hc, hx⟩)
  · intro v hv cell hc i hi
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, center_mem v hv cell hc, hi⟩)

/-- The source matching inequality is the two-sided thinning intensity
bound needed by the core density and collision estimates. -/
theorem lifetimeIntensity_of_matchedScale {k d t C time : ℝ} (hk : 0 ≤ k) (hd : 0 < d)
    (lower : d * Real.exp (time/2) * Real.sqrt k ≤ t)
    (upper : t ≤ C * (d * Real.exp (time/2) * Real.sqrt k)) :
    k ≤ Real.exp (-time) * (t/d)^2 ∧ Real.exp (-time) * (t/d)^2 ≤ C^2 * k := by
  have h0 : 0 ≤ d * Real.exp (time/2) * Real.sqrt k := by positivity
  have ht : 0 ≤ t := h0.trans lower
  have hex : Real.exp (-time) * (Real.exp (time/2))^2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    simp
    ring
  have hLower : Real.exp (time/2) * Real.sqrt k ≤ t / d :=
    (le_div_iff₀ hd).mpr (by nlinarith only [lower])
  have hUpper : t / d ≤ C * (Real.exp (time/2) * Real.sqrt k) :=
    (div_le_iff₀ hd).mpr (by nlinarith only [upper])
  have hs : (Real.sqrt k)^2 = k := Real.sq_sqrt hk
  constructor
  · have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLower 2) (Real.exp_pos (-time)).le
    rw [mul_pow, ← mul_assoc, hex, one_mul, hs] at h
    exact h
  · have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg ht hd.le) hUpper 2) (Real.exp_pos (-time)).le
    rw [mul_pow, mul_pow, ← mul_assoc, mul_comm (Real.exp (-time)) (C^2),
      mul_assoc, ← mul_assoc (Real.exp (-time)), hex, one_mul, hs] at h
    exact h

/-- A cover by squares at least eight mesh units wide uses at most a
quadratic number of tiles in the side-to-mesh ratio. -/
theorem wireCover_count_le_side_mesh (R r d : ℕ) (hd : 0 < d) (hr : 8*d ≤ r) :
    ((((2 * ((R+1) / (r/8+1) + 1) + 1)^2 : ℕ)) : ℝ) ≤
      (2 * (R : ℝ) / d + 5)^2 := by
  let J := (R+1) / (r/8+1)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : d ≤ r/8+1 := by omega
  have hj : J * d ≤ R+1 :=
    (Nat.mul_le_mul_left J hden).trans (Nat.div_mul_le_self (R+1) (r/8+1))
  have hj' : (J : ℝ) ≤ ((R : ℝ)+1)/d :=
    (le_div_iff₀ hd').mpr (by exact_mod_cast hj)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hinv : 1/(d : ℝ) ≤ 1 := (div_le_iff₀ hd').mpr (by simpa using hd1)
  have hi : (2 * (J : ℝ) + 3) ≤ 2 * (R : ℝ)/d + 5 := by
    rw [add_div] at hj'
    linarith only [hj', hinv, show (2 * (R : ℝ)) / d = 2 * ((R : ℝ) / d) by ring]
  have he : ((2 * (J+1) + 1 : ℕ) : ℝ) = 2 * (J : ℝ) + 3 := by push_cast; ring
  change (((2*(J+1)+1)^2 : ℕ) : ℝ) ≤ _
  rw [Nat.cast_pow, he]
  exact pow_le_pow_left₀ (by positivity) hi 2

/-- The long-wire probability for the actual exposure, at finite
matched scales. The inputs are spatial containment, scale ratios,
the reciprocal-scale budget and clock crowding. All cell probabilities
and the entrance recurrence are supplied by the physical exposure law. -/
theorem exists_squareExposureLaw_entranceMeans_and_wire_tail (q : ℝ) (hq : 0 < q ∧ q < 1)
    (U0 Cpack β : ℝ) (hU0 : 0 ≤ U0) (hCpack : 0 ≤ Cpack) (hβ : 0 < β) :
    ∃ (cap : ℕ → ℕ) (C η Kseed Kcell δ τ Cwire Kmean : ℝ) (Nmin : ℕ)
      (hη : 0 ≤ η) (hsmall : (4*C^2)*η ≤ 1/2),
      0 < C ∧ 0 < Kseed ∧ 0 < Kcell ∧ 0 < δ ∧ 0 < τ ∧ 0 ≤ Cwire ∧ 0 ≤ Kmean ∧
      ∀ b, 10 ≤ b → Kseed ≤ κ q hq b →
      ∃ hcap : (cap b : ℝ) ≤ C * κ q hq b,
      ∀ (sites grid : Finset Vertex) (exterior : Config) (anchor origin : Vertex)
        (R N u large : ℕ) (D : ClockTest grid) (M threshold : ℝ),
        let a := u+6
        let step := 2^a
        let k := κ q hq a
        let centers (i : grid) := tileCenter anchor b i.val
        let Q (i : grid) := centredNominationSquare (centers i) (2^(b-1)) (by positivity)
        b ≤ a → 200 ≤ 2^(a-b) → b+10 ≤ large → 9*step ≤ 2^large →
        Kcell ≤ k → Nmin ≤ N →
        WireExposureWindows sites grid anchor origin R N u b large →
        0 < M → 0 ≤ D.start → D.start ≤ D.time → 0 ≤ D.alpha ∧ D.alpha ≤ 1/4 →
        (∀ i j, D.distance i j = dist (centers i).toPoint (centers j).toPoint) →
        (∀ t, D.threshold t = max (((2 : ℝ)^b * Real.exp (D.start/2)) * D.alpha)
          (((2 : ℝ)^b * Real.exp (t/2)) / M)) →
        (∀ v ∈ wireCoverCenters origin R (N * step),
          ∀ cell ∈ entranceBandCellDomain (N * step) step,
            (entranceAnchorCore (entranceCellCenter v step cell) step : Set Vertex) ⊆ D.inside) →
        D.threshold D.time ≤ step →
        3 * (2 : ℝ)^b + 2 + D.alpha * D.threshold D.time < (((8*step : ℕ) : ℝ) + 1/2) / 2 →
        D.alpha * D.threshold D.time ≤ ((2^large : ℕ) : ℝ) →
        k ≤ Real.exp (-D.time) * ((2 : ℝ)^a / 2^b)^2 →
        Real.exp (-D.time) * ((2 : ℝ)^a / 2^b)^2 ≤ U0 * k →
        (∑ v ∈ Finset.Ico (b+10) large, (κ q hq v)⁻¹) ≤ δ →
        9 * D.alpha^2 + 9 * Real.exp 1 * (⌈D.time-D.start⌉₊ + 1 : ℕ) / M^2 ≤ τ →
        let μ := squareExposureLaw sites exterior Q (fun _ ↦ cap b) q hq b η C hη (fun _ ↦ hcap) hsmall
        (∀ v ∈ wireCoverCenters origin R (N * step),
          sampleEntranceMean μ D exterior v (N * step) ((N/2) * step) ≤
            Kmean * (N : ℝ)^3 * k * (1/2 : ℝ)^((Nat.sqrt N + 1)/16)) ∧
        (k ≤ Cpack * M^2 → β^2 * M^4 ≤ N → 20 * ((N*step : ℕ) : ℝ) ≤ threshold →
          (((2 * ((R + 1) / (N * step / 8 + 1) + 1) + 1)^2 : ℕ) : ℝ) ≤
            Real.exp ((Real.log 2 / 32) * β * M^2 / 4) →
          ∀ (cutActive : ExposureOutcome grid sites → Finset Vertex),
            (∀ z, ∀ x ∈ spliceInterior (square origin R) (cutActive z),
              x ∉ entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅) →
            μ {z | ∃ (wire : WireEnd (square origin R) (cutActive z)) (p t : ℝ),
              0 ≤ p ∧ t ≤ 1 ∧ wire.hasSpan (fill sites exterior z.1) p t threshold} ≤
              ENNReal.ofReal (Cwire * Real.exp (-(Real.log 2 / 32 * β / 2) * M^2))) := by
  let ε : ℝ := (324 : ℝ)⁻¹^882
  let U := 9 * U0 + 1
  let V : ℝ := 1/10000
  obtain ⟨cap, C, η, Kseed, K, δ, τ, capRate, anchorRate, routeRate, hη, hsmall, hC, hKs, hK,
    hδ, hτ, hcapRate, hanchorRate, hrouteRate, hCell⟩ :=
    exists_squareExposureLaw_goodCell_bound q hq ε U V (by dsimp [ε]; positivity)
      (by dsimp [U]; positivity) (by norm_num [V])
  obtain ⟨Khalf, hKhalf, hHalf⟩ := exists_finiteExposureLaw_halfDepth_bound q hq
  let cTail := Real.log 2 / 32
  let Cwire := Khalf * ((1440 / cTail^6) * (4 * Cpack / (cTail * β)))
  let E := (finiteEnergy q).toReal
  let Dcoef := 124848 * (2 * (capRate + 5))^2 * E^2 * 48 / (anchorRate * routeRate)
  let Nmin := max (5298^2) (⌈2 * Dcoef⌉₊^2)
  let Kcell := max K (max (2 / anchorRate) (2 / routeRate))
  have hcTail : 0 < cTail := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  refine ⟨cap,C,η,Kseed,Kcell,δ,τ,Cwire,Khalf,Nmin,hη,hsmall,hC,hKs,hK.trans_le (le_max_left _ _),
    hδ,hτ,by dsimp [Cwire]; positivity,hKhalf,?_⟩
  intro b hb hKb
  obtain ⟨hcapB,hCellB⟩ := hCell b hb hKb
  refine ⟨hcapB,?_⟩
  intro sites grid exterior anchor origin R N u large D M threshold a step k centers Q hba hSep hLarge
    hstepLarge hKcell hN hWindows hM hS hTime hα hDist hThreshold hInside hgsmall
    hMargin hShort hIntensityLow hIntensityHi hBudget hCrowd μ
  let tiles (i : grid) := (Q i).nominationTile (cap b)
  let mass := nominationConstant q hq b η
  let hcap (x : sites → Pairing) (i : grid) : (∑ y ∈ (tiles i).sites,
      (tiles i).siteMass q mass (fill sites exterior x) y) ≤ 1 :=
    ((Q i).nomination_mass_cap (cap b) q hq b η C (fill sites exterior x) hη hcapB hsmall).trans
      ENNReal.half_le_self
  let capCell := ⌈capRate * k⌉₊
  let anchors := ⌊anchorRate * k⌋₊
  let routes := ⌊routeRate * k⌋₊
  let w := Nat.sqrt N + 1
  have hk : 1 ≤ k := one_le_κ q hq a
  have hN' : 5298^2 ≤ N := (le_max_left _ _).trans hN
  have hw : 12 ≤ w := by
    have h := Nat.le_sqrt.mpr (show 12*12 ≤ N by omega)
    dsimp [w]
    omega
  have hDcoef : 0 ≤ Dcoef := by dsimp [Dcoef]; positivity
  have hDlarge : 2 * Dcoef ≤ (w : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    have hr := Nat.le_sqrt.mpr (by simpa only [pow_two] using
      ((le_max_right _ _).trans hN : (⌈2 * Dcoef⌉₊ : ℕ)^2 ≤ N))
    exact_mod_cast hr.trans (Nat.le_succ _)
  have hA : 2 ≤ anchorRate * k := (div_le_iff₀ hanchorRate).mp
    ((le_max_left _ _).trans ((le_max_right _ _).trans hKcell)) |>.trans_eq (mul_comm _ _)
  have hroute : 2 ≤ routeRate * k := (div_le_iff₀ hrouteRate).mp
    ((le_max_right _ _).trans ((le_max_right _ _).trans hKcell)) |>.trans_eq (mul_comm _ _)
  have hCoef := entrance_witness_coefficient_le hk hA hroute hcapRate.le (E := E) w hw
  have hRatio : (124848 * (2 * ((capCell : ℝ≥0∞) + 4))^2 * finiteEnergy q^2).toReal /
      ((w * anchors * routes / 6 : ℕ) : ℝ) ≤ 1/2 := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    exact hCoef.2.trans ((div_le_iff₀ (by exact_mod_cast (show 0 < w by omega))).mpr (by linarith only [hDlarge]))
  have hg : 0 ≤ D.threshold D.time := by
    rw [hThreshold]
    exact (by positivity : 0 ≤ ((2 : ℝ)^b * Real.exp (D.time/2)) / M).trans (le_max_right _ _)
  have hmono : Monotone D.threshold := by
    intro r t hrt
    rw [hThreshold, hThreshold]
    exact max_le_max le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hrt])) (by positivity)) hM.le)
  have hwidth (i : grid) : (Q i).size = (2 : ℝ)^b := by
    have he : b = (b-1)+1 := by omega
    change 2 * ((2^(b-1) : ℕ) : ℝ) = (2 : ℝ)^b
    push_cast
    conv_rhs => rw [he, pow_add, pow_one, mul_comm]
  have hTile (i : grid) : (Q i).rectangle.vertices ⊆ sites :=
    (centredNominationSquare_vertices_subset _ _ _).trans
      ((square_mono _ (Nat.pow_le_pow_right (by decide) (by omega))).trans (hWindows.tiles i))
  have hDcenter (i j : grid) : D.distance i j = dist (Q i).center (Q j).center :=
    (hDist i j).trans (centredNominationSquare_dist _ _ _ _).symm
  have hsep (i j : grid) (hij : i ≠ j) : 20*(2 : ℝ)^b ≤ dist (Q i).center (Q j).center := by
    rw [← hDcenter i j, hDist i j]
    exact gridTileCenter_dist_ge anchor b (fun he ↦ hij (Subtype.ext he))
  have hwidth' (i : grid) : (Q i).size / 2 ≤ min ((2 : ℝ)^b) (2^a) := by
    rw [hwidth]
    have hhalf : (2 : ℝ)^b / 2 ≤ 2^b := by linarith [show 0 < (2 : ℝ)^b by positivity]
    exact le_min hhalf (hhalf.trans (pow_le_pow_right₀ (by norm_num) hba))
  have hFail (v : Vertex) (hv : v ∈ wireCoverCenters origin R (N * step)) (cell : Vertex)
      (hc : cell ∈ entranceBandCellDomain (N*step) step) :
      μ (entranceSampleBadCell D exterior v step capCell anchors routes cell) ≤ ((324 : ℝ≥0∞)⁻¹)^882 := by
    let center := entranceCellCenter v step cell
    have hcSites := hWindows.cells v hv cell hc
    have hUpper := card_near_core_tiles_le grid anchor center hba
    have hLower := card_core_tiles_ge grid anchor center hba hSep (hWindows.coreGrid v hv cell hc)
    have hlow : V*k ≤ Real.exp (-D.time) * ((Finset.univ.filter fun i : grid ↦
        (Q i).rectangle.vertices ⊆ entranceAnchorCore center step).card : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hLower (Real.exp_pos (-D.time)).le
      calc
        _ ≤ V * (Real.exp (-D.time) * ((2 : ℝ)^a / 2^b)^2) :=
          mul_le_mul_of_nonneg_left hIntensityLow (by dsimp [V]; positivity)
        _ = Real.exp (-D.time) * (((2 : ℝ)^a / 2^b)^2 / 10000) := by dsimp [V]; ring
        _ ≤ _ := hh
    have hhigh : Real.exp (-D.time) * ((Finset.univ.filter fun i : grid ↦
        dist center.toPoint (Q i).center ≤ ((step/2 : ℕ) : ℝ) + 2^b).card : ℝ) ≤ U*k := by
      have hh := mul_le_mul_of_nonneg_left hUpper (Real.exp_pos (-D.time)).le
      calc
        _ ≤ Real.exp (-D.time) * (9 * ((2 : ℝ)^a / 2^b)^2) := hh
        _ = 9 * (Real.exp (-D.time) * ((2 : ℝ)^a / 2^b)^2) := by ring
        _ ≤ 9 * (U0 * k) := mul_le_mul_of_nonneg_left hIntensityHi (by norm_num)
        _ ≤ _ := by dsimp [U]; nlinarith only [hk]
    have hf := hCellB sites grid exterior anchor center u large D M hba hLarge hstepLarge
      ((le_max_left _ _).trans hKcell) ((square_mono _ (by omega)).trans hcSites) hWindows.tiles
      hWindows.arms hM hS hTime hα.1 hDist hThreshold (hInside v hv cell hc) hShort hlow hhigh
      (hIntensityHi.trans (mul_le_mul_of_nonneg_right (by dsimp [U]; linarith) (by linarith)))
      hBudget hCrowd
    have he : ENNReal.ofReal ε = ((324 : ℝ≥0∞)⁻¹)^882 := by
      dsimp [ε]
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rwa [he] at hf
  have hMean (v : Vertex) (hv : v ∈ wireCoverCenters origin R (N * step)) :
      sampleEntranceMean μ D exterior v (N * step) ((N/2) * step) ≤
        Khalf * (N : ℝ)^3 * k * (1/2 : ℝ)^(w/16) :=
    hHalf v N a capCell anchors routes hN' (by
      dsimp [a]
      have h : 1 ≤ (2 : ℕ)^u := one_le_pow₀ (by decide)
      rw [pow_add]
      norm_num
      omega)
      D sites exterior Q (fun _ ↦ cap b) b η C (2^b) (one_le_pow₀ (by norm_num)) hTime hg
      (by simpa [step] using hgsmall) hα hmono
      hDcenter (fun i ↦ (hwidth' i).trans ((min_le_left _ _).trans (by
        linarith [show (0 : ℝ) ≤ (2 : ℝ)^b by positivity]))) hwidth' hsep hMargin
      hη (fun _ ↦ hcapB) hsmall hcap hCoef.1 hRatio (hWindows.entrance v hv) hTile (hWindows.packing v hv)
      (hWindows.cells v hv) (hFail v hv)
  refine ⟨hMean,?_⟩
  intro hPack hWire hSpan hCover cutActive hcut
  have hSmall : 4 ≤ N * step := by
    have hs : 0 < step := by dsimp [step]; positivity
    exact (by omega : 4 ≤ N).trans (Nat.le_mul_of_pos_right N hs)
  exact measure_square_has_longWire_quadratic_decay μ D exterior origin R N step hSmall threshold hSpan
    hTime hmono hg hα.1 cutActive hcut M β Cpack k Khalf hβ hWire hCpack (by linarith) hKhalf hPack hCover hMean

/-- The regional probability retains the same physical law and the same
parameters as the local entrance count estimate. -/
theorem exists_squareExposureLaw_wire_tail (q : ℝ) (hq : 0 < q ∧ q < 1)
    (U0 Cpack β : ℝ) (hU0 : 0 ≤ U0) (hCpack : 0 ≤ Cpack) (hβ : 0 < β) :
    ∃ (cap : ℕ → ℕ) (C η Kseed Kcell δ τ Cwire : ℝ) (Nmin : ℕ)
      (hη : 0 ≤ η) (hsmall : (4*C^2)*η ≤ 1/2),
      0 < C ∧ 0 < Kseed ∧ 0 < Kcell ∧ 0 < δ ∧ 0 < τ ∧ 0 ≤ Cwire ∧
      ∀ b, 10 ≤ b → Kseed ≤ κ q hq b →
      ∃ hcap : (cap b : ℝ) ≤ C * κ q hq b,
      ∀ (sites grid : Finset Vertex) (exterior : Config) (anchor origin : Vertex)
        (R N u large : ℕ) (D : ClockTest grid) (M threshold : ℝ),
        let a := u+6
        let step := 2^a
        let k := κ q hq a
        let centers (i : grid) := tileCenter anchor b i.val
        let Q (i : grid) := centredNominationSquare (centers i) (2^(b-1)) (by positivity)
        b ≤ a → 200 ≤ 2^(a-b) → b+10 ≤ large → 9*step ≤ 2^large →
        Kcell ≤ k → k ≤ Cpack * M^2 → Nmin ≤ N → β^2 * M^4 ≤ N →
        WireExposureWindows sites grid anchor origin R N u b large →
        20 * ((N*step : ℕ) : ℝ) ≤ threshold →
        0 < M → 0 ≤ D.start → D.start ≤ D.time → 0 ≤ D.alpha ∧ D.alpha ≤ 1/4 →
        (∀ i j, D.distance i j = dist (centers i).toPoint (centers j).toPoint) →
        (∀ t, D.threshold t = max (((2 : ℝ)^b * Real.exp (D.start/2)) * D.alpha)
          (((2 : ℝ)^b * Real.exp (t/2)) / M)) →
        (∀ v ∈ wireCoverCenters origin R (N * step),
          ∀ cell ∈ entranceBandCellDomain (N * step) step,
            (entranceAnchorCore (entranceCellCenter v step cell) step : Set Vertex) ⊆ D.inside) →
        D.threshold D.time ≤ step →
        3 * (2 : ℝ)^b + 2 + D.alpha * D.threshold D.time < (((8*step : ℕ) : ℝ) + 1/2) / 2 →
        D.alpha * D.threshold D.time ≤ ((2^large : ℕ) : ℝ) →
        k ≤ Real.exp (-D.time) * ((2 : ℝ)^a / 2^b)^2 →
        Real.exp (-D.time) * ((2 : ℝ)^a / 2^b)^2 ≤ U0 * k →
        (∑ v ∈ Finset.Ico (b+10) large, (κ q hq v)⁻¹) ≤ δ →
        9 * D.alpha^2 + 9 * Real.exp 1 * (⌈D.time-D.start⌉₊ + 1 : ℕ) / M^2 ≤ τ →
        (((2 * ((R + 1) / (N * step / 8 + 1) + 1) + 1)^2 : ℕ) : ℝ) ≤
          Real.exp ((Real.log 2 / 32) * β * M^2 / 4) →
        ∀ (cutActive : ExposureOutcome grid sites → Finset Vertex),
        (∀ z, ∀ x ∈ spliceInterior (square origin R) (cutActive z),
          x ∉ entranceActiveVertices (entranceSampleTest D exterior z) z.2.2 ∅) →
        let μ := squareExposureLaw sites exterior Q (fun _ ↦ cap b) q hq b η C hη (fun _ ↦ hcap) hsmall
        μ {z | ∃ (wire : WireEnd (square origin R) (cutActive z)) (p t : ℝ),
          0 ≤ p ∧ t ≤ 1 ∧ wire.hasSpan (fill sites exterior z.1) p t threshold} ≤
          ENNReal.ofReal (Cwire * Real.exp (-(Real.log 2 / 32 * β / 2) * M^2)) := by
  obtain ⟨cap,C,η,Kseed,Kcell,δ,τ,Cwire,Kmean,Nmin,hη,hsmall,hC,hKs,hKc,hδ,hτ,hCwire,_,hmean⟩ :=
    exists_squareExposureLaw_entranceMeans_and_wire_tail q hq U0 Cpack β hU0 hCpack hβ
  refine ⟨cap,C,η,Kseed,Kcell,δ,τ,Cwire,Nmin,hη,hsmall,hC,hKs,hKc,hδ,hτ,hCwire,?_⟩
  intro b hb hKb
  obtain ⟨hcap,hmean⟩ := hmean b hb hKb
  refine ⟨hcap,?_⟩
  intro sites grid exterior anchor origin R N u large D M threshold a step k centers Q hba hSep hLarge
    hstepLarge hKcell hPack hN hWire hWindows hSpan hM hS hTime hα hDist hThreshold hInside hgsmall
    hMargin hShort hIntensityLow hIntensityHi hBudget hCrowd hCover cutActive hcut μ
  exact (hmean sites grid exterior anchor origin R N u large D M threshold hba hSep hLarge
    hstepLarge hKcell hN hWindows hM hS hTime hα hDist hThreshold hInside hgsmall
    hMargin hShort hIntensityLow hIntensityHi hBudget hCrowd).2 hPack hWire hSpan hCover cutActive hcut

end Lorentz.Exposure
