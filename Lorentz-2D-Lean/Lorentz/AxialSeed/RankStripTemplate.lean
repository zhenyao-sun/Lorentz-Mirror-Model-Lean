module

public import Lorentz.AxialSeed.RankStrip
public import Lorentz.AxialSeed.SeedTemplate
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.AxialSeed

open Classical MeasureTheory Lorentz.Geometry Lorentz.RankedSeedBridge

/-- A mesh-scaled template whose expanded short lines and contracted
long lines cut exactly the canonical rank strip. -/
noncomputable def rankStripTemplate (u : ℕ) (mesh ε : ℝ) : SeedData :=
  let R : ℝ := ((2^u : ℕ) : ℝ)
  let r : ℝ := ((2^u / 32 : ℕ) : ℝ)
  ((1,0),(mesh*(-R-1/2)-2*ε,mesh*(R+1/2)+2*ε),
    (mesh*(-r-1/2)+2*ε,mesh*(r+1/2)-2*ε))

theorem rankStripTemplate_cut (u : ℕ) {mesh ε : ℝ} (hm : 0 < mesh) :
    seedCut (rankStripCut u) (0,0) mesh ε (rankStripTemplate u mesh ε) = rankStripCut u := by
  apply Finset.filter_eq_self.mpr
  intro v hv
  obtain ⟨hx₀,hx₁,hy⟩ := (mem_rankStripCut u v).mp hv
  have h₀ : -((2^u : ℕ) : ℝ) ≤ v.1 := by exact_mod_cast hx₀
  have h₁ : (v.1 : ℝ) ≤ ((2^u : ℕ) : ℝ) := by exact_mod_cast hx₁
  have h₂ : -((2^u / 32 : ℕ) : ℝ) ≤ v.2 := by exact_mod_cast (abs_le.mp hy).1
  have h₃ : (v.2 : ℝ) ≤ ((2^u / 32 : ℕ) : ℝ) := by
    have hc := (Int.cast_le (R := ℝ)).mpr (abs_le.mp hy).2
    simpa only [Int.cast_natCast] using hc
  simp only [rankStripTemplate, seedLong, seedShort, seedLatticePoint, sub_zero,
    one_mul, zero_mul, add_zero, neg_zero, zero_add, sub_add_cancel, add_sub_cancel_right]
  exact ⟨mul_lt_mul_of_pos_left (by linarith) hm,mul_lt_mul_of_pos_left (by linarith) hm,
    mul_lt_mul_of_pos_left (by linarith) hm,mul_lt_mul_of_pos_left (by linarith) hm⟩

theorem rankStripTemplate_gate (u : ℕ) {mesh ε : ℝ} (hm : 0 < mesh) (l : List Dart) :
    SeedGateCrossing (0,0) mesh ε (rankStripTemplate u mesh ε) l ↔
      crossesGates (-((2^u : ℕ) : ℤ)) (2^u : ℕ) l := by
  unfold SeedGateCrossing crossesGates
  apply exists_congr
  intro first
  apply exists_congr
  intro last
  simp only [rankStripTemplate, seedLong, seedLatticePoint, sub_zero, one_mul, zero_mul,
    add_zero, sub_add_cancel, add_sub_cancel_right, mul_le_mul_iff_right₀ hm]
  have hL : (first.tail.1 : ℝ) ≤ -((2^u : ℕ) : ℝ)-1/2 ↔ first.tail.1 < -((2^u : ℕ) : ℤ) := by
    constructor
    · intro h
      by_contra! hh
      have hc : -((2^u : ℕ) : ℝ) ≤ first.tail.1 := by exact_mod_cast hh
      linarith
    · intro h
      have hc : (first.tail.1 : ℝ) ≤ -((2^u : ℕ) : ℝ)-1 := by
        exact_mod_cast (show first.tail.1 ≤ -((2^u : ℕ) : ℤ)-1 by omega)
      linarith
  have hR : ((2^u : ℕ) : ℝ)+1/2 ≤ (last.head.1 : ℝ) ↔ ((2^u : ℕ) : ℤ) < last.head.1 := by
    constructor
    · intro h
      by_contra! hh
      have hc : (last.head.1 : ℝ) ≤ ((2^u : ℕ) : ℝ) := by exact_mod_cast hh
      linarith
    · intro h
      have hc : ((2^u : ℕ) : ℝ)+1 ≤ last.head.1 := by
        exact_mod_cast (show ((2^u : ℕ) : ℤ)+1 ≤ last.head.1 by omega)
      linarith
  rw [hL,hR]

theorem rankStripTemplate_card (u : ℕ) {mesh ε : ℝ} (hm : 0 < mesh) (ω : Config) :
    (seedCrossings (rankStripCut u) (0,0) mesh ε (rankStripTemplate u mesh ε) ω).card =
      (rankStripStarts u ω).card := by
  unfold seedCrossings rankStripStarts
  generalize rankStripTemplate_cut u (ε := ε) hm = he
  generalize seedCut (rankStripCut u) (0,0) mesh ε (rankStripTemplate u mesh ε) = W' at he ⊢
  subst W'
  congr 1
  exact Finset.filter_congr fun a _ ↦ rankStripTemplate_gate u hm (a.trace ω)

theorem mean_rankStripTemplate_le_canonical (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ)
    {mesh ε : ℝ} (hm : 0 < mesh) :
    (∫ ω, ((seedCrossings (rankStripCut u) (0,0) mesh ε
      (rankStripTemplate u mesh ε) ω).card : ℝ) ∂iidLaw q hq) ≤
      ∫ ω, stripCount u ω ∂iidLaw q hq := by
  simpa only [rankStripTemplate_card u hm] using mean_rankStrip_le_canonical q hq u

end Lorentz.AxialSeed
