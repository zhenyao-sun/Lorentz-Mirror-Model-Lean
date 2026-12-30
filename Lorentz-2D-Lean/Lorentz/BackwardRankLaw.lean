module

public import Lorentz.BackwardUReturnLaw
public import Lorentz.CollisionRankProbability
public import Lorentz.BackwardMoments

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.BackwardMoments MeasureTheory
open scoped BigOperators

/-- The actual unordered pair-collision bound at all regular indices from
the same axial rectangle input used for one-rank losses. -/
theorem rankCollision_measureReal_all_scales_of_axialURectanglesAbove (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c threshold : ℝ) (hc : 0 < c) (hAxial : AxialURectangleMeansAbove q hq c threshold) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v cap : ℕ, u ≤ v → RegularOne (κ q hq) u → ∀ i j : Fin cap, i ≠ j →
      (iidLaw q hq).real (rankCollision u v cap i j) ≤ L * ((2:ℝ)^(v-u) / κ q hq u) := by
  let η := (finiteEnergy q).toReal
  let ζ := backwardReturnFraction q c
  have hζ : 0 < ζ := backwardReturnFraction_pos q c hq hc
  let K₀ := max (∑ u : Fin 17, κ q hq u.val) (max (65536/c) (max 3072 (max (4/ζ) threshold)))
  let L₀ := 4 * (24*η*32772/(ζ/4) + 4*268500996/(ζ/1536)^2)
  let L := max 1 (max K₀ L₀)
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨L,by linarith,?_⟩
  intro u v cap huv hreg i j hne
  let K := κ q hq u
  let B : ℝ := 2^(v-u)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (one_le_κ q hq u)
  have hB : 1 ≤ B := by dsimp [B]; exact one_le_pow₀ (by norm_num)
  by_cases hsmall : K ≤ K₀
  · have hLK : K ≤ L := hsmall.trans ((le_max_left _ _).trans (le_max_right 1 _))
    apply measureReal_le_one.trans
    change 1 ≤ L * (B/K)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hK).mpr
    rw [one_mul]
    exact hLK.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hB)])
  · by_cases hBK : B ≤ K
    · have hbig := le_of_lt (lt_of_not_ge hsmall)
      have hu : 17 ≤ u := by
        by_contra! hh
        let k : Fin 17 := ⟨u,hh⟩
        have hb : K ≤ ∑ j : Fin 17, κ q hq j.val := Finset.single_le_sum
          (fun j _ ↦ (one_le_κ q hq j.val).trans' zero_le_one) (Finset.mem_univ k)
        exact hsmall (hb.trans (le_max_left _ _))
      have hN : max (65536/c) (max 3072 (max (4/ζ) threshold)) ≤ K := (le_max_right _ _).trans hbig
      have hK1 : 3072 ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
      have hcK : 65536 ≤ c*K := by
        have hh : 65536/c ≤ K := (le_max_left _ _).trans hN
        simpa [mul_comm] using (div_le_iff₀ hc).mp hh
      have hAux : max (4/ζ) threshold ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
      have hζK : 4 ≤ ζ*K := by
        have hh : 4/ζ ≤ K := (le_max_left _ _).trans hAux
        simpa [mul_comm] using (div_le_iff₀ hζ).mp hh
      obtain ⟨m,hm,hTail⟩ := backward_return_tails_of_axialURectanglesAt q hq c hc u v hu huv
        (hAxial u hu hreg ((le_max_right _ _).trans hAux)) hreg hK1 hcK hζK
      have h := rankCollision_measureReal_le_of_return_tails u v cap m i j hne (by omega) huv q hq K B
        (ζ/1536) 1 (ζ/4) hK rfl hBK (by positivity) (by norm_num) (by positivity) hm
        (fun near hnear ↦ by simpa using hTail near hnear)
      exact (show _ ≤ L₀*(B/K) by simpa [L₀,η] using h).trans
        (mul_le_mul_of_nonneg_right ((le_max_right K₀ L₀).trans (le_max_right 1 _)) (by positivity))
    · have hb : 1 ≤ B/K := (le_div_iff₀ hK).mpr (by linarith)
      exact measureReal_le_one.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hb)])

theorem rankCollision_measureReal_all_scales_of_axialURectangles (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c : ℝ) (hc : 0 < c) (hAxial : AxialURectangleMeans q hq c) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v cap : ℕ, u ≤ v → RegularOne (κ q hq) u → ∀ i j : Fin cap, i ≠ j →
      (iidLaw q hq).real (rankCollision u v cap i j) ≤ L * ((2:ℝ)^(v-u) / κ q hq u) :=
  rankCollision_measureReal_all_scales_of_axialURectanglesAbove q hq c 0 hc
    (fun u hu hreg _ ↦ hAxial u hu hreg)

/-- Complete the canonical backward comparison whenever the two rectangle
supply inputs have been established. The selected-rank mean is needed only
at the large indices where the fixed seed geometry applies. -/
theorem backwardPackingBound_of_axialURectanglesAbove_and_seed (q : ℝ) (hq : 0 < q ∧ q < 1)
    {c A seed : ℝ} (hc : 0 < c) (hA : 0 < A) (hs : 0 < seed)
    (threshold : ℝ) (hAxial : AxialURectangleMeansAbove q hq c threshold)
    (hSeed : ∀ u : ℕ, 17 ≤ u → RegularOne (κ q hq) u → threshold ≤ κ q hq u →
      seed * κ q hq u ≤ ∫ ω, selectedCount u (rankCap q hq u A) ω ∂iidLaw q hq) :
    ∃ D : ℝ, ArmCollisionSums.BackwardPackingBound q hq D := by
  obtain ⟨L₁,h₁,hLoss⟩ := rankLoss_measureReal_all_scales_of_axialURectanglesAbove q hq c threshold hc hAxial
  obtain ⟨L₂,_,hCollision⟩ := rankCollision_measureReal_all_scales_of_axialURectanglesAbove q hq c threshold hc hAxial
  let C := max (∑ k : Fin 17, κ q hq k.val) threshold
  let L := max L₁ (max L₂ ((seed*C/2+1)/A))
  have hL : 0 ≤ L := h₁.trans (le_max_left _ _)
  have hdom : (seed*C/2+1)/A ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hdom' : seed*C/2+1 ≤ A*L := by
    simpa [mul_comm] using (div_le_iff₀ hA).mp hdom
  refine ⟨_, backwardPackingBound_of_regular_rankBounds q hq hA.le hs hL (picker := infixPicker) ?_⟩
  intro u v huv hreg hregime
  have hNot : ¬ κ q hq u ≤ C := by
    intro hκ
    have hB : (1 : ℝ) ≤ 2^(v-u) := one_le_pow₀ (by norm_num)
    have hn : A*L ≤ A*L*(2:ℝ)^(v-u) := by
      simpa using mul_le_mul_of_nonneg_left hB (mul_nonneg hA.le hL)
    have hs' := mul_le_mul_of_nonneg_left hκ hs.le
    linarith
  have hu : 17 ≤ u := by
    by_contra! h
    let k : Fin 17 := ⟨u,h⟩
    have hκ : κ q hq u ≤ ∑ j : Fin 17, κ q hq j.val := Finset.single_le_sum
      (fun j _ ↦ (one_le_κ q hq j.val).trans' zero_le_one) (Finset.mem_univ k)
    exact hNot (hκ.trans (le_max_left _ _))
  have hLarge : threshold ≤ κ q hq u :=
    (le_max_right _ _).trans (le_of_lt (lt_of_not_ge hNot))
  have hratio : 0 ≤ (2 : ℝ)^(v-u) / κ q hq u :=
    div_nonneg (by positivity) (zero_le_one.trans (one_le_κ q hq u))
  refine ⟨hSeed u hu hreg hLarge, ?_, ?_⟩
  · intro i
    rw [mul_div_assoc]
    exact (hLoss u v _ huv.le hreg i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hratio)
  · intro i j he
    rw [mul_div_assoc]
    exact (hCollision u v _ huv.le hreg i j he).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hratio)

theorem backwardPackingBound_of_axialURectangles_and_seed (q : ℝ) (hq : 0 < q ∧ q < 1)
    {c A seed : ℝ} (hc : 0 < c) (hA : 0 < A) (hs : 0 < seed)
    (hAxial : AxialURectangleMeans q hq c)
    (hSeed : ∀ u : ℕ, 17 ≤ u → RegularOne (κ q hq) u →
      seed * κ q hq u ≤ ∫ ω, selectedCount u (rankCap q hq u A) ω ∂iidLaw q hq) :
    ∃ D : ℝ, ArmCollisionSums.BackwardPackingBound q hq D :=
  backwardPackingBound_of_axialURectanglesAbove_and_seed q hq hc hA hs 0
    (fun u hu hreg _ ↦ hAxial u hu hreg) (fun u hu hreg _ ↦ hSeed u hu hreg)

end Lorentz.Geometry
