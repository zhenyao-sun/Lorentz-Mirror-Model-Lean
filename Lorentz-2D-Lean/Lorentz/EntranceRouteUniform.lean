module

public import Lorentz.EntranceRouteProbability
public import Lorentz.EntranceRouteExposure
public import Lorentz.EntranceAxialAdapter

@[expose] public section

namespace Lorentz.Exposure

open MeasureTheory Geometry LocalCounts PackingExits

private theorem exp_neg_le_inv_add_one {x : ℝ} (h : 0 ≤ x) : Real.exp (-x) ≤ (x+1)⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) (Real.add_one_le_exp _)

private theorem mean_entranceTube_le_routePaths (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c : Vertex) (r : ℕ) (g : Fin 9) :
    (∫ ω, (entranceTubeCount c ((r:ℝ)+1/2) (entranceGapCoordinate g) ω : ℝ) ∂iidLaw q hq) ≤
      ∫ ω, ((entranceRoutePaths c r g ω).card : ℝ) ∂iidLaw q hq := by
  let U := entranceUnionCut (entranceLegCut c ((r:ℝ)+1/2) (entranceGapCoordinate g))
  have h₁ := integrable_windowCount_comp (sites := U) (fun _ : CutStub U ↦ ()) (fun _ ↦ U) id
    (fun _ ↦ entranceTubeTraceTest c ((r:ℝ)+1/2) (entranceGapCoordinate g))
    (fun _ ↦ Finset.Subset.rfl) (iidLaw q hq) (Nat.cast : ℕ → ℝ)
  have h₂ : Integrable (fun ω ↦ ((entranceRoutePaths c r g ω).card : ℝ)) (iidLaw q hq) := by
    classical
    let V := square c r
    let read (ω : Config) (v : V) := ω v
    have hmeas : Measurable read := .of_eval fun v ↦ measurable_pi_apply v.val
    let F (f : V → Pairing) := ((entranceRoutePaths c r g (Adaptive.extendFilling V f)).card : ℝ)
    have hF : Integrable F ((iidLaw q hq).map read) := Integrable.of_finite
    have hCongr (ω : Config) : entranceRoutePaths c r g (Adaptive.extendFilling V (read ω)) =
        entranceRoutePaths c r g ω := by
      let Ω := Adaptive.extendFilling V (read ω)
      have ha (a : CutStub V) : a.trace Ω = a.trace ω :=
        a.trace_eq_of_agree fun x hx ↦ Adaptive.extendFilling_apply (read ω) ⟨x,hx⟩
      have hb (a : CutStub V) : otherEnd a Ω = otherEnd a ω := by
        apply stub_eq_of_dart_eq
        have h := congrArg List.getLast? (ha a)
        rw [AxialSeed.terminal_last, AxialSeed.terminal_last, Option.some.injEq] at h
        exact congrArg Dart.reverse h
      ext a
      simp only [entranceRoutePaths, Finset.mem_filter, ArmCollisionSums.terminals, Finset.mem_univ, true_and]
      change ((_ < Fintype.equivFin (CutStub V) (otherEnd a Ω)) ∧ crossesEntranceRoute c r g Ω a) ↔ _
      unfold crossesEntranceRoute
      simp only [ha, hb]
      rfl
    simpa only [Function.comp_def, F, hCongr] using hF.comp_aemeasurable hmeas.aemeasurable
  exact integral_mono h₁ h₂ (fun ω ↦ Nat.cast_le.mpr (entranceTubeCount_le_entranceRoutePaths c r g ω))

/-- Uniform linear mean for the full canonical seven-leg route catalog once
the seven axial cuts each have a uniform linear mean. All joins, caps and
scale comparisons are performed on the actual physical paths. -/
theorem exists_entrance_route_mean_of_axial_means (q : ℝ) (hq : 0 < q ∧ q < 1) (a : ℝ) (ha : 0 < a) :
    ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧
      ∀ (c : Vertex) (v r : ℕ), 14 ≤ v → 2^(v-1) ≤ r → r ≤ 8*2^v →
        K ≤ κ q hq v → ∀ g : Fin 9,
        (∀ j : Fin 7, let R : ℝ := (r : ℝ)+1/2
          a * κ q hq v ≤ ∫ ω, (orientedWindowCount (entranceLegCut c R (entranceGapCoordinate g) j)
            (entranceLegTest c R (entranceGapCoordinate g) j) ω : ℝ) ∂iidLaw q hq) →
        ζ * κ q hq v ≤ ∫ ω, ((entranceRoutePaths c r g ω).card : ℝ) ∂iidLaw q hq := by
  obtain ⟨B, hBack, _⟩ := ExactTubeParameters.backwardPackingBound_and_regularAt q hq
  let A := max 1 ((Fintype.card (ForwardPacking.DyadicGrid 32768) : ℝ) * B * (2 : ℝ)^14)
  let η := (finiteEnergy q).toReal
  have hη : 0 < η := ENNReal.toReal_pos
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (finiteEnergy_ne_top q hq)
  let D := 2*(2*η)^6*(2*(2*(A+1)+12))^6
  let ζ := (a/4)^7 / D
  have hA : 1 ≤ A := le_max_left _ _
  have hD : 0 < D := by dsimp [D]; positivity
  let cutoff := max 768 (100000/a)
  refine ⟨ζ, cutoff, div_pos (by positivity) hD, (by norm_num : (0:ℝ) < 768).trans_le (le_max_left _ _), ?_⟩
  intro c v r hv hrlo hrhi hKV g hLeg
  let R : ℝ := (r : ℝ)+1/2
  let P := κ q hq v
  have hP₁ : 1 ≤ P := one_le_κ q hq v
  have hP : 0 < P := zero_lt_one.trans_le hP₁
  have hFine : 1000 ≤ R := by
    have hh : (1024 : ℕ) ≤ r := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (show 10 ≤ v-1 by omega)).trans hrlo
    have hh' : (1024 : ℝ) ≤ r := by exact_mod_cast hh
    dsimp [R]
    linarith
  let k := ⌊a*P/2⌋₊
  let M := ⌈A*P⌉₊
  have hAP : 100000 ≤ a*P := (div_le_iff₀ ha).mp ((le_max_right (768:ℝ) _).trans hKV)
    |>.trans_eq (mul_comm _ _)
  have hkl : (a/4)*P ≤ (k:ℝ) := by
    have hl := Nat.lt_floor_add_one (a*P/2)
    dsimp [k]
    linarith
  have hkU : 2*(k:ℝ) ≤ a*P := by
    have h := Nat.floor_le (show 0 ≤ a*P/2 by positivity)
    dsimp [k]
    linarith
  have hM₁ : A*P ≤ (M:ℝ) := Nat.le_ceil _
  have hM₂ : (M:ℝ) ≤ (A+1)*P := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ A*P by positivity)
    dsimp [M]
    linarith
  have hCap := entranceTube_longCount_mean_le q hq B hBack c v r hv hrlo hrhi
    (entranceGapCoordinate g) (entranceGapCoordinate_abs_le g)
  have hN : (∫ ω, (longCount (entranceUnionCut (entranceLegCut c R (entranceGapCoordinate g)))
      Set.univ (R/1000) ω : ℝ) ∂iidLaw q hq) ≤ M :=
    hCap.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hP.le).trans hM₁)
  have hke : Real.exp (-(k:ℝ)/768) ≤ 1/28 := by
    have hs : 27 ≤ (k:ℝ)/768 := by linarith
    rw [neg_div]
    exact (exp_neg_le_inv_add_one (by positivity)).trans
      (by rw [one_div]; apply inv_anti₀ (by norm_num); linarith)
  have hMe : Real.exp (-(M:ℝ)/192) ≤ 1/4 := by
    have hMP : P ≤ (M:ℝ) := (by simpa using mul_le_mul_of_nonneg_right hA hP.le : P ≤ A*P).trans hM₁
    have hlarge : 768 ≤ P := (le_max_left _ _).trans hKV
    have hs : 3 ≤ (M:ℝ)/192 := by linarith
    rw [neg_div]
    exact (exp_neg_le_inv_add_one (by positivity)).trans
      (by rw [one_div]; apply inv_anti₀ (by norm_num); linarith)
  have hBudget : 7*Real.exp (-(k:ℝ)/768) + Real.exp (-(M:ℝ)/192) ≤ 1/2 := by linarith
  have hqMean := (entranceTube_mean_tail_from_leg_means q hq c hFine
    (entranceGapCoordinate_abs_le g) k M (fun j ↦ hkU.trans (hLeg j)) hN hBudget).1
  apply le_trans ?_ (hqMean.trans (mean_entranceTube_le_routePaths q hq c r g))
  have hDen : 2*(2*η)^6*(2*(2*(M:ℝ)+12))^6 ≤ D*P^6 := by
    have hM : 2*(2*(M:ℝ)+12) ≤ (2*(2*(A+1)+12))*P := by linarith
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(2*(M:ℝ)+12)) hM 6
    rw [show ((2*(2*(A+1)+12))*P)^6 = (2*(2*(A+1)+12))^6 * P^6 from mul_pow _ _ _] at he
    simpa only [D, mul_assoc] using mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(2*η)^6)
  calc
    ζ*P = ((a/4)*P)^7 / (D*P^6) := by
      dsimp [ζ]
      field_simp [hD.ne',hP.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkl _) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hDen

/-- Uniform lower mean for all nine gaps in the actual entrance route
catalog, including the exact rooted radius. -/
theorem exists_entranceRoutePaths_mean (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧
      ∀ (c : Vertex) (v r : ℕ), 2^(v-1) ≤ r → r ≤ 8*2^v → K ≤ κ q hq v →
        ∀ g : Fin 9, ζ*κ q hq v ≤ ∫ ω, ((entranceRoutePaths c r g ω).card : ℝ) ∂iidLaw q hq := by
  obtain ⟨a,K,ha,hK,hAxial⟩ := exists_entrance_leg_means q hq
  obtain ⟨ζ,L,hζ,hL,hRoute⟩ := exists_entrance_route_mean_of_axial_means q hq a ha
  let fine := 723*(1+(smallPackingCap : ℝ))*ExactTubeParameters.scale 14+1
  refine ⟨ζ,max (max K L) fine,hζ,hK.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro c v r hrlo hrhi hLarge g
  have hv := ExactTubeParameters.fine_index_of_kappa q hq v 14 ((le_max_right _ _).trans hLarge)
  have hKL := (le_max_left (max K L) fine).trans hLarge
  exact hRoute c v r hv hrlo hrhi ((le_max_right _ _).trans hKL) g
    (hAxial c v r hrlo hrhi ((le_max_left _ _).trans hKL) _ (entranceGapCoordinate_abs_le g))

/-- The same physical supply holds for every top gap in the rooted cut. -/
theorem exists_rooted_entranceRoutePaths_mean (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧ ∀ v, 1 ≤ v → K ≤ κ q hq v → ∀ g : Fin 9,
      ζ*κ q hq v ≤ ∫ ω, ((entranceRoutePaths 0 (2^v-1) g ω).card : ℝ) ∂iidLaw q hq := by
  obtain ⟨ζ,K,hζ,hK,h⟩ := exists_entranceRoutePaths_mean q hq
  refine ⟨ζ,K,hζ,hK,?_⟩
  intro v hv hκ g
  have hlo : (2 : ℕ)^(v-1) ≤ 2^v-1 := by
    have hpos : 0 < (2 : ℕ)^(v-1) := by positivity
    have hp : (2 : ℕ)^v = 2^(v-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hv]
    rw [hp]
    omega
  exact h 0 v (2^v-1) hlo (by omega) hκ g

/-- All nine exact entrance-cell route tests have one simultaneous physical
lower-tail bound. The trace orientation has already been quotiented out. -/
theorem exists_goodCell_nineGap_route_tail (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧ ∀ (c : Vertex) (v n : ℕ), K ≤ κ q hq v →
      (n : ℝ) ≤ (ζ*κ q hq v)/2 →
      (iidLaw q hq).real {ω | ∃ g : Fin 9, (entranceRoutePaths c (8*2^v) g ω).card < n} ≤
        9 * Real.exp (-(ζ*κ q hq v)/1536) := by
  obtain ⟨ζ,K,hζ,hK,h⟩ := exists_entranceRoutePaths_mean q hq
  refine ⟨ζ,K,hζ,hK,?_⟩
  intro c v n hκ hn
  have hlo : (2 : ℕ)^(v-1) ≤ 8*2^v :=
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans (by omega)
  exact goodCell_routePaths_lower_tail q hq c (2^v) n (ζ*κ q hq v) hn (h c v _ hlo le_rfl hκ)

end Lorentz.Exposure
