import LorentzMirror.Moments.ActualJumpMoments
import LorentzMirror.Moments.JumpTailGap

namespace LorentzMirror.Moments
open Retention MeasureTheory CutVolume CutVolume.RouteSection
open scoped Classical BigOperators ENNReal unitInterval

/-- The decoder at a discrete branching threshold uses precisely the
next grid scale. The strict box-size test excludes the top. -/
theorem jumpScale_branching {B b top j : ℕ} (hB : 0 < B) (hb : 1 < b)
    (hfit : 2 * (b : ℝ) * (b : ℝ)^j < (b : ℝ)^top) :
    jumpScale B b top (2 * (b : ℝ) * (b : ℝ)^j) = j + 1 := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hpow : (b : ℝ)^(j+1) < (b : ℝ)^top := by
    rw [pow_succ]
    nlinarith only [hfit, pow_pos (zero_lt_one.trans hb') j, hb']
  have hj : j+1 ≤ top := (lt_of_not_ge fun h =>
    (not_le_of_gt hpow) (pow_le_pow_right₀ hb'.le h)).le
  classical
  unfold jumpScale
  have he : 2 * (b : ℝ) * (b : ℝ)^j * (B : ℝ) / 2 = (B : ℝ) * (b : ℝ)^(j+1) := by
    rw [pow_succ]
    ring
  rw [he]
  let fits (k : ℕ) := ((B * b^k : ℕ) : ℝ) ≤ (B : ℝ) * (b : ℝ)^(j+1)
  change Nat.findGreatest fits top = j+1
  have hfit₀ : fits (j+1) := by simp [fits]
  apply le_antisymm
  · have hh : fits (Nat.findGreatest fits top) := Nat.findGreatest_spec hj hfit₀
    have hp : (b : ℝ)^(Nat.findGreatest fits top) ≤ (b : ℝ)^(j+1) := by
      apply (mul_le_mul_iff_right₀ hB').mp
      have hz (k : ℕ) : (((B * b^k : ℕ) : ℝ)) = (B : ℝ) * (b : ℝ)^k := by
        simp only [Nat.cast_mul,Nat.cast_pow,mul_comm]
      change ((B * b^(Nat.findGreatest fits top) : ℕ) : ℝ) ≤ _ at hh
      rw [hz] at hh
      exact hh
    exact (pow_le_pow_iff_right₀ hb').mp hp
  · exact Nat.le_findGreatest hj hfit₀

private theorem branching_exp_mono (κ : ℝ) (hκ : 0 ≤ κ) {j k : ℕ} (h : j ≤ k) :
    Real.exp (-κ * (2^k : ℕ)) ≤ Real.exp (-κ * (2^j : ℕ)) := by
  apply Real.exp_le_exp.mpr
  have hk : (2^j : ℕ) ≤ 2^k := Nat.pow_le_pow_right (by norm_num) h
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hk) (neg_nonpos.mpr hκ)

variable {d B b : ℕ} [NeZero B]

/-- Pay a branching-scale decoder failure by the actual top and local
events and the nearby specified-tile nonretention tails. -/
theorem jumpTailGood_branching_gap (sites : Finset (Site d)) (p : ℝ) (rate : I)
    (anchor : Site d) (top j : ℕ) (hB : 0 < B) (hb : 1 < b)
    (hfit : 2 * (b : ℝ) * (b : ℝ)^j < (b : ℝ)^top)
    (base : MarkedSample sites × CutSample sites → Site d → Prop) (roots : Finset (Site d))
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → cellSites c B ⊆ sites)
    (transverse : Fin d → Fin d) (K M : ℕ)
    (a : ({x : Site d // x ∈ sites} × Port d) × Bool)
    (κ A₀ A₁ A₂ : ℝ) (hκ : 0 ≤ κ) (h₀ : 0 ≤ A₀) (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂) :
    let μ := markedFiniteLaw sites p rate
    let vol := fun z : MarkedSample sites × CutSample sites => sampleVolume sites z.2
    let env := fun z : MarkedSample sites × CutSample sites => extendSample sites (fun i => (z.1 i).2)
    let near := fixedCrossingTiles sites anchor ((B : ℤ) * (b : ℤ)^(j+1)) a
    μ {z | ¬ ∀ t ∈ roots, physicalTileGood b (base z) top t} ≤
      ENNReal.ofReal (A₀ * Real.exp (-κ * (2^top : ℕ))) →
    μ {z | ¬ ((∀ t ∈ physicalTileFrontier b top (base z) roots top,
        tileLower anchor B t ∈ corners z) ∧
      JumpLocalTests (vol z) (env z) (sampleMark z.1) anchor B (corners z)
        (inside z) transverse K M)} ≤ ENNReal.ofReal (A₁ * Real.exp (-κ * (2^top : ℕ))) →
    (∀ t ∈ near, μ {z | t ∉ physicalTileFrontier b top (base z) roots (top-(j+1))} ≤
      ENNReal.ofReal (A₂ * Real.exp (-κ * (2^(j+1) : ℕ)))) →
    μ {z | ¬ jumpTailGood (vol z) (env z) (sampleMark z.1) anchor B b top
      (jumpScale B b top (2 * (b : ℝ) * (b : ℝ)^j))
      (base z) roots (corners z) (inside z) transverse K M ((vol z).sampleDartLabel a)} ≤
      ENNReal.ofReal ((A₀ + A₁ + (2 * 3^d : ℕ) * A₂) * Real.exp (-κ * (2^j : ℕ))) := by
  intro μ vol env near ht hl hn
  have hs := jumpScale_branching hB hb hfit
  have hj : j ≤ top := by
    have hb' : 1 < (b : ℝ) := by exact_mod_cast hb
    by_contra h
    have hn := pow_le_pow_right₀ hb'.le (le_of_not_ge h)
    nlinarith only [hfit,hn,pow_pos (zero_lt_one.trans hb') j,hb']
  rw [hs]
  refine (jumpTailGood_gap_le sites p rate anchor top (j+1) base roots corners inside transverse K M a _
    hn).trans ?_
  let e := Real.exp (-κ * (2^j : ℕ))
  have hnon : 0 ≤ e := (Real.exp_pos _).le
  have he₀ := branching_exp_mono κ hκ hj
  have he₁ := branching_exp_mono κ hκ (Nat.le_succ j)
  refine (add_le_add (add_le_add
    (ht.trans (ENNReal.ofReal_mono (mul_le_mul_of_nonneg_left he₀ h₀)))
    (hl.trans (ENNReal.ofReal_mono (mul_le_mul_of_nonneg_left he₀ h₁))))
    (mul_le_mul_right (ENNReal.ofReal_mono (mul_le_mul_of_nonneg_left he₁ h₂)) _)).trans_eq ?_
  rw [add_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), mul_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The uniform physical jump power bound from the separate top,
local-test and specified nearby nonretention probabilities. It applies
to each fixed natural power, in particular 20 and 40. -/
theorem markedFiniteLaw_jumpMoment_of_physicalTails {d B b : ℕ} [NeZero B]
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16 * (3 ^ d + 2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (K M N : ℕ)
    (hbudget : 2 * d * N + (2 * (M + 1)) * K ≤ B / 3 + 1)
    (c κ A₀ A₁ A₂ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (h₀ : 0 ≤ A₀) (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂)
    (hcost : c + Real.log ((((3 * b) ^ d + 1) ^ (3 ^ d) : ℕ) : ℝ) ≤
      (flagLowerMass d p).toReal * N)
    (r : ℕ) :
    ∃ R : ℝ, ∀ (sites : Finset (Site d)) (rate : I)
      (anchor boxCorner : Site d) (top : ℕ)
      (box : ∀ x ∈ sites, ∀ k, boxCorner k ≤ x k ∧
        x k < boxCorner k + ((B * b ^ top : ℕ) : ℤ))
      (base : MarkedSample sites × CutSample sites → Site d → Prop) (roots : Finset (Site d))
      (corners : MarkedSample sites × CutSample sites → Finset (Site d))
      (inside : ∀ z c, c ∈ corners z → cellSites c B ⊆ sites),
      let μ := markedFiniteLaw sites p rate
      let vol := fun z : MarkedSample sites × CutSample sites => sampleVolume sites z.2
      let env := fun z : MarkedSample sites × CutSample sites => extendSample sites (fun i => (z.1 i).2)
      let core := fun z => (vol z).retainedCore (env z) (sampleMark z.1) (corners z) (inside z)
      μ {z | ¬ ∀ t ∈ roots, physicalTileGood b (base z) top t} ≤
        ENNReal.ofReal (A₀ * Real.exp (-κ * (2^top : ℕ))) →
      μ {z | ¬ ((∀ t ∈ physicalTileFrontier b top (base z) roots top,
          tileLower anchor B t ∈ corners z) ∧
        JumpLocalTests (vol z) (env z) (sampleMark z.1) anchor B (corners z)
          (inside z) transverse K M)} ≤ ENNReal.ofReal (A₁ * Real.exp (-κ * (2^top : ℕ))) →
      (∀ (a : ({x : Site d // x ∈ sites} × Port d) × Bool) (j : ℕ),
        0 < j → 2 * (b : ℝ) * (b : ℝ)^j < (b : ℝ)^top →
        ∀ t ∈ fixedCrossingTiles sites anchor ((B : ℤ) * (b : ℤ)^(j+1)) a,
          μ {z | t ∉ physicalTileFrontier b top (base z) roots (top-(j+1))} ≤
            ENNReal.ofReal (A₂ * Real.exp (-κ * (2^(j+1) : ℕ)))) →
      ∀ O : ∀ z, (vol z).Orientation (env z) (core z),
        (∫ z, ∑ e : (vol z).Arrow (env z) (core z) (O z),
          (((vol z).jumpSiteDiameter (env z) (core z) e.val + 1 : ℕ) : ℝ)^r ∂μ) ≤
          R * (sites.card : ℝ) := by
  have hb' : 1 < b := by
    have hn := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^d))
    omega
  obtain ⟨R,hR⟩ := markedFiniteLaw_jumpMoment_of_goodGap p hp hB hb hd transverse K M N
    hbudget c κ (A₀ + A₁ + (2 * 3^d : ℕ) * A₂) hc hκ (by positivity) hcost r
  refine ⟨R,?_⟩
  intro sites rate anchor boxCorner top box base roots corners inside μ vol env core ht hl hn O
  exact hR sites rate anchor boxCorner top box base roots corners inside
    (fun a j hj hfit => jumpTailGood_branching_gap sites p rate anchor top j (by omega) hb' hfit
      base roots corners inside transverse K M a κ A₀ A₁ A₂ hκ.le h₀ h₁ h₂ ht hl
      (hn a j hj hfit)) O

end LorentzMirror.Moments
