module

public import Lorentz.ExactTubeParameters.CheckedSeed
public import Lorentz.RankRouteAssembly
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ExactTubeParameters

open MeasureTheory Lorentz.Geometry Lorentz.LocalCounts

/-- The common axial supply closes the physical backward comparison
and supplies uniform regularity at every index. -/
theorem backwardPackingBound_and_regularAt (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ D : ℝ, Lorentz.ArmCollisionSums.BackwardPackingBound q hq D ∧
      ∃ exponent : ℕ, 1 ≤ exponent ∧ ∀ v, RegularAt q hq exponent v := by
  obtain ⟨out,K,ho,_,h⟩ := exists_exact_common_axial_template_means q hq
  apply backwardPackingBound_and_regularAt_of_two_axial_destinations
    q hq out out K (fun _ ↦ 1) (fun _ ↦ 0) ho ho (fun _ ↦ by norm_num)
  · intro u hu hReg hK
    have hh := (h u 1 0 (by norm_num) hReg hK).1
    have he : crossbarMesh u = ((2^(u-15) : ℕ) : ℤ) := by norm_num [crossbarMesh]
    rw [he] at hh
    exact hh
  · intro u hu hReg hK
    exact (h u 1 0 (by norm_num) hReg hK).2

/-- Actual canonical rank lower tail, including bounded packing means. -/
theorem exists_canonical_rank_strip_failure_bound (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ u, RegularOne (κ q hq) u →
        (iidLaw q hq).real {ω | Lorentz.RankedSeedBridge.stripCount u ω ≤ a*κ q hq u/2} ≤
          C*Real.exp (-(a*κ q hq u)/1536) := by
  obtain ⟨c,d,L,hc,hd,hL,hSeed⟩ := exists_checked_tilted_seed_input q hq
  obtain ⟨a,K,ha,hK,h⟩ := exists_canonical_rank_strip_supply q hq c d hc hd
  let cut := max L K
  let C := Real.exp (a*cut/1536)
  have hcut : 0 < cut := hL.trans_le (le_max_left _ _)
  have hC : 1 ≤ C := Real.one_le_exp (div_nonneg (mul_nonneg ha.le hcut.le) (by norm_num))
  refine ⟨a,C,ha,Real.exp_pos _,fun u hReg ↦ ?_⟩
  by_cases hLarge : cut ≤ κ q hq u
  · obtain ⟨m,α,hm,hm₁,hα,hα₁,hUnit,⟨S⟩⟩ := hSeed u hReg ((le_max_left _ _).trans hLarge)
    exact (h u m α hm hm₁ hα hα₁ hUnit hReg ((le_max_right _ _).trans hLarge) S).2.trans
      (le_mul_of_one_le_left (Real.exp_pos _).le hC)
  · refine measureReal_le_one.trans ?_
    rw [show C = Real.exp (a*cut/1536) from rfl,← Real.exp_add]
    apply Real.one_le_exp
    have hh := mul_le_mul_of_nonneg_left (lt_of_not_ge hLarge).le ha.le
    linarith only [hh]

end Lorentz.ExactTubeParameters
