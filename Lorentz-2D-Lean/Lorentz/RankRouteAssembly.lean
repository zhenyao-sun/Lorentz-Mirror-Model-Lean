module

public import Lorentz.BackwardRegularity
public import Lorentz.LowerUFromCrossbar
public import Lorentz.AxialSeed.RankStripTemplate
public import Lorentz.RankedSeedBridge.SeedCap

@[expose] public section

namespace Lorentz.Geometry

open MeasureTheory Lorentz.Surgery Lorentz.LocalCounts
open Lorentz.AxialSeed Lorentz.BackwardMoments Lorentz.RankedSeedBridge

/-- The exact destination template of the ranked strip is the only
additional rectangle mean needed alongside the three axial U templates. -/
def RankStripTemplateMeanAbove (q : ℝ) (hq : 0 < q ∧ q < 1)
    (a threshold : ℝ) (mesh ε : ℕ → ℝ) : Prop :=
  ∀ u : ℕ, 17 ≤ u → RegularOne (κ q hq) u → threshold ≤ κ q hq u →
    a * κ q hq u ≤ ∫ ω, ((seedCrossings (rankStripCut u) (0,0) (mesh u) (ε u)
      (rankStripTemplate u (mesh u) (ε u)) ω).card : ℝ) ∂iidLaw q hq

/-- Both rectangle destinations produce the exact source backward packing
bound. The capped selected mean, one-rank loss and distinct-rank collision
all use the same canonical rank scheme. -/
theorem backwardPackingBound_of_axial_rectangle_destinations (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c a threshold : ℝ) (mesh ε : ℕ → ℝ) (hc : 0 < c) (ha : 0 < a) (hm : ∀ u, 0 < mesh u)
    (hReturns : AxialURectangleMeansAbove q hq c threshold)
    (hStrip : RankStripTemplateMeanAbove q hq a threshold mesh ε) :
    ∃ D : ℝ, ArmCollisionSums.BackwardPackingBound q hq D := by
  let A := max 1 (seedCapConstant a)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  apply backwardPackingBound_of_axialURectanglesAbove_and_seed q hq hc hA
    (half_pos ha) threshold hReturns
  intro u hu hreg hLarge
  have hMean : a * κ q hq u ≤ ∫ ω, stripCount u ω ∂iidLaw q hq :=
    (hStrip u hu hreg hLarge).trans (mean_rankStripTemplate_le_canonical q hq u (hm u))
  exact mean_selectedCount_infix_ge q hq u hreg ha (le_max_right 1 _) hMean

theorem backwardPackingBound_and_regularAt_of_axial_rectangle_destinations
    (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c a threshold : ℝ) (mesh ε : ℕ → ℝ) (hc : 0 < c) (ha : 0 < a) (hm : ∀ u, 0 < mesh u)
    (hReturns : AxialURectangleMeansAbove q hq c threshold)
    (hStrip : RankStripTemplateMeanAbove q hq a threshold mesh ε) :
    ∃ D : ℝ, ArmCollisionSums.BackwardPackingBound q hq D ∧
      ∃ exponent : ℕ, 1 ≤ exponent ∧ ∀ v, RegularAt q hq exponent v := by
  obtain ⟨D,hD⟩ := backwardPackingBound_of_axial_rectangle_destinations q hq
    c a threshold mesh ε hc ha hm hReturns hStrip
  exact ⟨D,hD,regularAt_all_of_backwardPackingBound q hq D hD⟩

/-- The U legs are shortened quarter-turns of the crossbar. It therefore
suffices to realize just the crossbar and rank-strip axial destinations
at the stated physical scales. -/
theorem backwardPackingBound_and_regularAt_of_two_axial_destinations
    (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c a threshold : ℝ) (mesh ε : ℕ → ℝ) (hc : 0 < c) (ha : 0 < a) (hm : ∀ u, 0 < mesh u)
    (hCrossbar : ∀ u : ℕ, 17 ≤ u → RegularOne (κ q hq) u → threshold ≤ κ q hq u →
      let m : ℕ := 2^(u-15)
      c * κ q hq u ≤ ∫ ω, ((seedCrossings (lowerUCenter 0 0 m) 0 (mesh u) (ε u)
        (lowerUCenterTemplate 0 0 m (mesh u) (ε u)) ω).card : ℝ) ∂iidLaw q hq)
    (hStrip : RankStripTemplateMeanAbove q hq a threshold mesh ε) :
    ∃ D : ℝ, ArmCollisionSums.BackwardPackingBound q hq D ∧
      ∃ exponent : ℕ, 1 ≤ exponent ∧ ∀ v, RegularAt q hq exponent v := by
  apply backwardPackingBound_and_regularAt_of_axial_rectangle_destinations q hq
    c a threshold mesh ε hc ha hm _ hStrip
  apply axialURectangleMeansAbove_of_crossbar_means q hq c threshold
  intro u hu hreg hLarge
  have h := hCrossbar u hu hreg hLarge
  simpa only [lowerUCenterTemplate_card 0 0 _ (hm u)] using h

end Lorentz.Geometry
