module

public import Lorentz.LowerUReturnBound
public import Lorentz.LowerULongCap
public import Lorentz.WestRankProbability

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.LocalCounts Lorentz.Adaptive MeasureTheory

/-- The three axial rectangle means at a single fixed scale. -/
def AxialURectangleMeansAt (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ) (u : ℕ) : Prop :=
  ∀ x y : ℤ,
    let m : ℕ := 2^(u-15)
    (c * κ q hq u ≤ ∫ ω, (orientedWindowCount (lowerULeft x y m) (lowerULeftTest x y m) ω : ℝ) ∂iidLaw q hq) ∧
    (c * κ q hq u ≤ ∫ ω, (orientedWindowCount (lowerUCenter x y m) (lowerUCenterTest x y m) ω : ℝ) ∂iidLaw q hq) ∧
    (c * κ q hq u ≤ ∫ ω, (orientedWindowCount (lowerURight x y m) (lowerURightTest x y m) ω : ℝ) ∂iidLaw q hq)

/-- Uniform exact axial means at all large regular scales. -/
def AxialURectangleMeans (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ) : Prop :=
  ∀ u : ℕ, 17 ≤ u → RegularOne (κ q hq) u → AxialURectangleMeansAt q hq c u

/-- The switching estimate only needs axial means once the packing
mean crosses a fixed threshold. -/
def AxialURectangleMeansAbove (q : ℝ) (hq : 0 < q ∧ q < 1) (c threshold : ℝ) : Prop :=
  ∀ u : ℕ, 17 ≤ u → RegularOne (κ q hq) u → threshold ≤ κ q hq u →
    AxialURectangleMeansAt q hq c u

private theorem exp_neg_div_le_sixteenth {r d : ℝ} (hd : 0 < d) (h : 15*d ≤ r) :
    Real.exp (-r/d) ≤ 1/16 := by
  rw [show -r/d = -(r/d) by ring, Real.exp_neg, inv_eq_one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have h₁ : (15 : ℝ) ≤ r/d := (le_div_iff₀ hd).mpr h
  linarith [Real.add_one_le_exp (r/d)]

/-- Natural count thresholds with the local rectangle and long-count means
left symbolic. This produces a uniform fraction of the same packing scale
as the return lower-tail threshold. -/
theorem lowerU_return_bound_scaled (near : Vertex) (m : ℕ) (hm : 0 < m)
    (inside : Finset Vertex) (q : ℝ) (hq : 0 < q ∧ q < 1) (c D K : ℝ)
    (hc : 0 < c) (hD : 0 ≤ D) (hK : 3072 ≤ K) (hcK : 65536 ≤ c*K)
    (hsub : lowerUCut (supportingTangentIndex near.1 (16*m) * (16*m : ℕ))
      (lowerSupportRow near.2 (16*m)) m ⊆ inside)
    (hline : ∀ z ∈ inside, lowerSupportRow near.2 (16*m) < z.2)
    (hMeans : let x : ℤ := supportingTangentIndex near.1 (16*m) * (16*m : ℕ)
      let y := lowerSupportRow near.2 (16*m)
      (c*K ≤ ∫ ω, (orientedWindowCount (lowerULeft x y m) (lowerULeftTest x y m) ω : ℝ) ∂iidLaw q hq) ∧
      (c*K ≤ ∫ ω, (orientedWindowCount (lowerUCenter x y m) (lowerUCenterTest x y m) ω : ℝ) ∂iidLaw q hq) ∧
      (c*K ≤ ∫ ω, (orientedWindowCount (lowerURight x y m) (lowerURightTest x y m) ω : ℝ) ∂iidLaw q hq) ∧
      (∫ ω, (longCount (lowerUCut x y m) Set.univ m ω : ℝ) ∂iidLaw q hq) ≤ D*K) :
    let ζ := c^3 / (512 * (finiteEnergy q).toReal^2 * (4*D+16)^2)
    (iidLaw q hq).real {ω | ((lowerReturnStarts inside near (16*m) ω).card : ℝ) ≤ ζ*K/2} ≤
      Real.exp (-(ζ*K)/1536) := by
  let k := ⌊c*K/2⌋₊
  let M := ⌈(D+1)*K⌉₊
  have hK₁ : 1 ≤ K := by linarith
  have hK₀ : 0 ≤ K := by linarith
  have hk : (k : ℝ) ≤ c*K/2 := Nat.floor_le (by positivity)
  have hk' : c*K/2 < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hkLower : c*K/4 ≤ (k : ℝ) := by linarith
  have hM : (D+1)*K ≤ (M : ℝ) := Nat.le_ceil _
  have hM' : (M : ℝ) < (D+1)*K+1 := Nat.ceil_lt_add_one (by positivity)
  have hMUpper : (M : ℝ) ≤ (D+2)*K := by linarith
  have hMlower : K ≤ (M : ℝ) := by nlinarith [mul_nonneg hD hK₀]
  have hBudget : 3 * Real.exp (-(k : ℝ)/768) + Real.exp (-(M : ℝ)/192) ≤ 1/2 := by
    have h₁ := exp_neg_div_le_sixteenth (show 0 < (768 : ℝ) by norm_num)
      (show 15*768 ≤ (k:ℝ) by linarith)
    have h₂ := exp_neg_div_le_sixteenth (show 0 < (192 : ℝ) by norm_num)
      (show 15*192 ≤ (M:ℝ) by linarith)
    linarith
  have hCap : D*K ≤ (M : ℝ) := by linarith
  have hCut := lowerU_return_bound_from_rectangle_means near m hm inside q hq k M hsub hline
    ⟨(show 2*(k:ℝ) ≤ c*K by linarith).trans hMeans.1,
     (show 2*(k:ℝ) ≤ c*K by linarith).trans hMeans.2.1,
     (show 2*(k:ℝ) ≤ c*K by linarith).trans hMeans.2.2.1,
     hMeans.2.2.2.trans hCap⟩ hBudget
  let η := (finiteEnergy q).toReal
  have hη : 0 < η := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (finiteEnergy_ne_top q hq)
  let ζ := c^3 / (512 * η^2 * (4*D+16)^2)
  let Z := (k : ℝ)^3 / (8 * η^2 * (2*(2*(M:ℝ)+4))^2)
  have hZZ : ζ*K ≤ Z := by
    have hn := pow_le_pow_left₀ (show 0 ≤ c*K/4 by positivity) hkLower 3
    have hd := pow_le_pow_left₀ (show 0 ≤ 2*(2*(M:ℝ)+4) by positivity)
      (show 2*(2*(M:ℝ)+4) ≤ (4*D+16)*K by linarith) 2
    have hKp : 0 < K := by linarith
    have hA : 0 < 8 * η^2 * (2*(2*(M:ℝ)+4))^2 := by positivity
    have hB : 0 < 8 * η^2 * ((4*D+16)*K)^2 := by positivity
    calc
      ζ*K = (c*K/4)^3 / (8 * η^2 * ((4*D+16)*K)^2) := by
        dsimp only [ζ]
        field_simp
        ring
      _ ≤ (k : ℝ)^3 / (8 * η^2 * ((4*D+16)*K)^2) := div_le_div_of_nonneg_right hn hB.le
      _ ≤ Z := div_le_div_of_nonneg_left (by positivity) hA (mul_le_mul_of_nonneg_left hd (by positivity))
  change _ ≤ Real.exp (-(ζ*K)/1536)
  have hset : {ω | ((lowerReturnStarts inside near (16*m) ω).card : ℝ) ≤ ζ*K/2} ⊆
      {ω | ((lowerReturnStarts inside near (16*m) ω).card : ℝ) ≤ Z/2} := by
    intro ω hω
    exact hω.trans (div_le_div_of_nonneg_right hZZ (by norm_num))
  exact ((measureReal_mono (μ := iidLaw q hq) hset (measure_ne_top _ _)).trans hCut.2).trans
    (Real.exp_le_exp.mpr (by linarith))

/-- Fraction of the packing scale guaranteed for the fixed U-return mean
from the axial crossing constant and the concrete common-cut cap. -/
noncomputable def backwardReturnFraction (q c : ℝ) : ℝ :=
  c^3 / (512 * (finiteEnergy q).toReal^2 *
    (4*((Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ)*131072)+16)^2)

theorem backwardReturnFraction_pos (q c : ℝ) (hq : 0 < q ∧ q < 1) (hc : 0 < c) :
    0 < backwardReturnFraction q c := by
  have hη : 0 < (finiteEnergy q).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (finiteEnergy_ne_top q hq)
  unfold backwardReturnFraction
  positivity

/-- Uniform tail for each realized rounded backward support template. -/
theorem backward_return_tails_of_axialURectanglesAt (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c : ℝ) (hc : 0 < c) (u v : ℕ) (hu : 17 ≤ u) (huv : u ≤ v)
    (hAxial : AxialURectangleMeansAt q hq c u) (hreg : RegularOne (κ q hq) u) (hK1 : 3072 ≤ κ q hq u) (hcK : 65536 ≤ c*κ q hq u)
    (hζK : 4 ≤ backwardReturnFraction q c * κ q hq u) :
    ∃ m₀ : ℕ, (backwardReturnFraction q c / 4) * κ q hq u ≤ m₀ ∧
      ∀ near ∈ Lorentz.BackwardMoments.outerCut v,
        let s := backwardSupportMesh u
        (iidLaw q hq).real {ω | (lowerReturnStarts (rankSupportCut v (lowerSupportRow near.2 s)) near s ω).card < m₀} ≤
          Real.exp (-(backwardReturnFraction q c / 1536) * κ q hq u) := by
  let K := κ q hq u
  let D : ℝ := (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ) * 131072
  let ζ := backwardReturnFraction q c
  have hD : 0 ≤ D := by positivity
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (one_le_κ q hq u)
  have hζ : 0 < ζ := backwardReturnFraction_pos q c hq hc
  let m₀ : ℕ := ⌊ζ*K/2⌋₊
  have hm₀ : (ζ/4)*K ≤ (m₀:ℝ) := by linarith [Nat.lt_floor_add_one (ζ*K/2)]
  have hcutoff : (m₀:ℝ) ≤ ζ*K/2 := Nat.floor_le (by positivity)
  refine ⟨m₀,hm₀,?_⟩
  intro near hnear
  let m : ℕ := 2^(u-15)
  let s := backwardSupportMesh u
  let x : ℤ := supportingTangentIndex near.1 s * (s : ℤ)
  let y := lowerSupportRow near.2 s
  let inside := rankSupportCut v y
  have hsM : s = 16*m := backwardSupportMesh_eq_sixteen_mul u (by omega)
  have hC := lowerUCut_subset_rankSupportCut u v (by omega) huv near hnear
  change lowerUCut (supportingTangentIndex near.1 (16*m) * (16*m : ℕ))
    (lowerSupportRow near.2 (16*m)) m ⊆ _ at hC
  rw [← hsM] at hC
  have hMean := hAxial x y
  have hN := lowerUCut_mean_longCount_le q hq u hu hreg x y
  change (∫ ω, (longCount (lowerUCut x y m) Set.univ (m:ℝ) ω : ℝ) ∂iidLaw q hq) ≤ D*K at hN
  have hh := lowerU_return_bound_scaled near m (by dsimp [m]; positivity) inside q hq c D K
    hc hD hK1 hcK (by rw [← hsM]; exact hC)
    (fun z hz ↦ by rw [← hsM]; exact (mem_rankSupportCut _ _ _).mp hz |>.2)
    (by rw [← hsM]; exact ⟨hMean.1,hMean.2.1,hMean.2.2,hN⟩)
  have hset : {ω | (lowerReturnStarts inside near s ω).card < m₀} ⊆
      {ω | ((lowerReturnStarts inside near (16*m) ω).card : ℝ) ≤ ζ*K/2} := by
    intro ω hω
    rw [← hsM]
    exact (Nat.cast_le.mpr (Nat.le_of_lt hω)).trans hcutoff
  have hb := (measureReal_mono (μ := iidLaw q hq) hset (measure_ne_top _ _)).trans hh
  change (iidLaw q hq).real {ω | (lowerReturnStarts inside near s ω).card < m₀} ≤
    Real.exp (-(ζ/1536)*K)
  rw [show -(ζ/1536)*K = -(ζ*K)/1536 by ring]
  exact hb

/-- The all-scale input specializes to the fixed-scale return tail. -/
theorem backward_return_tails_of_axialURectangles (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c : ℝ) (hc : 0 < c) (hAxial : AxialURectangleMeans q hq c) (u v : ℕ) (hu : 17 ≤ u) (huv : u ≤ v)
    (hreg : RegularOne (κ q hq) u) (hK1 : 3072 ≤ κ q hq u) (hcK : 65536 ≤ c*κ q hq u)
    (hζK : 4 ≤ backwardReturnFraction q c * κ q hq u) :
    ∃ m₀ : ℕ, (backwardReturnFraction q c / 4) * κ q hq u ≤ m₀ ∧
      ∀ near ∈ Lorentz.BackwardMoments.outerCut v,
        let s := backwardSupportMesh u
        (iidLaw q hq).real {ω | (lowerReturnStarts (rankSupportCut v (lowerSupportRow near.2 s)) near s ω).card < m₀} ≤
          Real.exp (-(backwardReturnFraction q c / 1536) * κ q hq u) :=
  backward_return_tails_of_axialURectanglesAt q hq c hc u v hu huv
    (hAxial u hu hreg) hreg hK1 hcK hζK

/-- Uniform large-scale one-rank loss estimate from the axial rectangle
supply. All geometric switches, caps, and the union over rounded places
are instantiated on the canonical rank events. -/
theorem rankLoss_measureReal_le_of_axialURectanglesAbove (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c threshold : ℝ) (hc : 0 < c) (hAxial : AxialURectangleMeansAbove q hq c threshold) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v cap : ℕ, 17 ≤ u → u ≤ v → RegularOne (κ q hq) u → ∀ i : Fin cap,
      (iidLaw q hq).real (Lorentz.BackwardMoments.rankLoss u v cap i) ≤ L * ((2:ℝ)^(v-u) / κ q hq u) := by
  let η := (finiteEnergy q).toReal
  have hη : 0 < η := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (finiteEnergy_ne_top q hq)
  let ζ := backwardReturnFraction q c
  have hζ : 0 < ζ := backwardReturnFraction_pos q c hq hc
  let K₀ := max (65536/c) (max 3072 (max (4/ζ) threshold))
  let L₀ := 4*η*32772/(ζ/4) + 4*268500996/(ζ/1536)^2
  let L := max 1 (max K₀ L₀)
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨L,by linarith,?_⟩
  intro u v cap hu huv hreg i
  let K := κ q hq u
  let B : ℝ := 2^(v-u)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (one_le_κ q hq u)
  have hB : 1 ≤ B := by dsimp [B]; exact one_le_pow₀ (by norm_num)
  by_cases hbig : K₀ ≤ K
  · by_cases hBK : B ≤ K
    · have hK1 : 3072 ≤ K := (le_max_left 3072 (max (4/ζ) threshold)).trans ((le_max_right _ _).trans hbig)
      have hcK : 65536 ≤ c*K := by
        have hh : 65536/c ≤ K := (le_max_left _ _).trans hbig
        simpa [mul_comm] using (div_le_iff₀ hc).mp hh
      have hAux : max (4/ζ) threshold ≤ K :=
        (le_max_right 3072 _).trans ((le_max_right _ _).trans hbig)
      have hζK : 4 ≤ ζ*K := by
        have hh : 4/ζ ≤ K := (le_max_left _ _).trans hAux
        simpa [mul_comm] using (div_le_iff₀ hζ).mp hh
      obtain ⟨m₀,hm₀,hTail⟩ := backward_return_tails_of_axialURectanglesAt q hq c hc u v hu huv
        (hAxial u hu hreg ((le_max_right _ _).trans hAux)) hreg hK1 hcK hζK
      have h := rankLoss_measureReal_le_of_west_return_tails u v cap m₀ i (by omega) huv q hq
        K B (ζ/1536) 1 (ζ/4) hK rfl hBK (by positivity) (by norm_num) (by positivity) hm₀
        (fun near hnear ↦ by simpa using hTail near hnear)
      have hL₀ : L₀ ≤ L := (le_max_right K₀ L₀).trans (le_max_right 1 _)
      exact (show _ ≤ L₀ * (B/K) by simpa [L₀,η] using h).trans
        (mul_le_mul_of_nonneg_right hL₀ (by positivity))
    · have hb : 1 ≤ B/K := (le_div_iff₀ hK).mpr (by linarith)
      exact measureReal_le_one.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hb)])
  · have hK' : K ≤ K₀ := le_of_not_ge hbig
    have hL₀ : K₀ ≤ L := (le_max_left K₀ L₀).trans (le_max_right 1 _)
    apply measureReal_le_one.trans
    change 1 ≤ L * (B/K)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hK).mpr
    simp only [one_mul]
    exact (hK'.trans hL₀).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hB)])

theorem rankLoss_measureReal_le_of_axialURectangles (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c : ℝ) (hc : 0 < c) (hAxial : AxialURectangleMeans q hq c) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v cap : ℕ, 17 ≤ u → u ≤ v → RegularOne (κ q hq) u → ∀ i : Fin cap,
      (iidLaw q hq).real (Lorentz.BackwardMoments.rankLoss u v cap i) ≤ L * ((2:ℝ)^(v-u) / κ q hq u) :=
  rankLoss_measureReal_le_of_axialURectanglesAbove q hq c 0 hc (fun u hu hreg _ ↦ hAxial u hu hreg)

/-- The finite set of initial indices is absorbed in the uniform constant,
so the one-rank loss estimate has exactly the scale range of the backward
comparison. -/
theorem rankLoss_measureReal_all_scales_of_axialURectanglesAbove (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c threshold : ℝ) (hc : 0 < c) (hAxial : AxialURectangleMeansAbove q hq c threshold) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v cap : ℕ, u ≤ v → RegularOne (κ q hq) u → ∀ i : Fin cap,
      (iidLaw q hq).real (Lorentz.BackwardMoments.rankLoss u v cap i) ≤ L * ((2:ℝ)^(v-u) / κ q hq u) := by
  obtain ⟨A,hA,hLarge⟩ := rankLoss_measureReal_le_of_axialURectanglesAbove q hq c threshold hc hAxial
  let C := ∑ j : Fin 17, κ q hq j.val
  let L := max A C
  refine ⟨L,hA.trans (le_max_left _ _),?_⟩
  intro u v cap huv hreg i
  have hκ : 0 < κ q hq u := lt_of_lt_of_le zero_lt_one (one_le_κ q hq u)
  have hB : (1 : ℝ) ≤ 2^(v-u) := one_le_pow₀ (by norm_num)
  by_cases hu : 17 ≤ u
  · exact (hLarge u v cap hu huv hreg i).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · let j : Fin 17 := ⟨u,lt_of_not_ge hu⟩
    have hsmall : κ q hq u ≤ C := Finset.single_le_sum
      (fun k _ ↦ (one_le_κ q hq k.val).trans' zero_le_one) (Finset.mem_univ j)
    have hC := (hsmall.trans (le_max_right A C))
    have hL : 0 ≤ L := hA.trans (le_max_left _ _)
    apply measureReal_le_one.trans
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hκ).mpr
    rw [one_mul]
    exact hC.trans (by nlinarith [mul_nonneg hL (sub_nonneg.mpr hB)])

theorem rankLoss_measureReal_all_scales_of_axialURectangles (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c : ℝ) (hc : 0 < c) (hAxial : AxialURectangleMeans q hq c) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v cap : ℕ, u ≤ v → RegularOne (κ q hq) u → ∀ i : Fin cap,
      (iidLaw q hq).real (Lorentz.BackwardMoments.rankLoss u v cap i) ≤ L * ((2:ℝ)^(v-u) / κ q hq u) :=
  rankLoss_measureReal_all_scales_of_axialURectanglesAbove q hq c 0 hc
    (fun u hu hreg _ ↦ hAxial u hu hreg)

end Lorentz.Geometry
