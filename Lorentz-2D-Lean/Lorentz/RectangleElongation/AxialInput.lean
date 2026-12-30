module

public import Lorentz.RectangleElongation.LayoutMean
public import Lorentz.RectangleElongation.RankAdapter
public import Lorentz.RectangleElongation.TubeAdapter
public import Lorentz.AxialSeed.SeedConsequence
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical MeasureTheory Lorentz.Geometry Lorentz.LocalCounts

theorem rising_supply_failure_of_mean {W : Finset Vertex} {s : ℤ} {m α : ℝ}
    (hs : 20 ≤ s) (hm : 0 ≤ m) (hm₁ : m ≤ 1) (hα : 1/2 ≤ α) (hα₁ : α ≤ 1)
    (hUnit : α^2+(m*α)^2=1) (q : ℝ) (hq : 0 < q ∧ q < 1) (J : ℕ) (K : ℝ)
    (hJ : (J : ℝ) ≤ K/2)
    (hMean : K ≤ ∫ ω, ((crossingStarts (boxCut W (risingAxis m α) (risingBox s α))
      (LeftGate (risingAxis m α) (risingBox s α))
      (RightGate (risingAxis m α) (risingBox s α)) ω).card : ℝ) ∂iidLaw q hq) :
    (iidLaw q hq).real (AxialSeed.risingSupply s m J)ᶜ ≤ Real.exp (-K/1536) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (gate_count_lower_tail _ _ _ q hq K hMean)
  intro ω h
  apply Set.mem_ofPred_eq.mpr
  have hCount : (crossingStarts (boxCut W (risingAxis m α) (risingBox s α))
      (LeftGate (risingAxis m α) (risingBox s α))
      (RightGate (risingAxis m α) (risingBox s α)) ω).card < J :=
    not_le.mp (fun hn ↦ h (rising_supply_from_projected_count (W := W) hs hm hm₁ hα hα₁ hUnit ω J hn))
  exact (Nat.cast_lt.mpr hCount).le.trans hJ

theorem falling_supply_failure_of_mean {W : Finset Vertex} {s : ℤ} {m α : ℝ}
    (hs : 20 ≤ s) (hm : 3/5 ≤ m) (hm₁ : m ≤ 1) (hα : 1/2 ≤ α) (hα₁ : α ≤ 1)
    (hUnit : α^2+(m*α)^2=1) (q : ℝ) (hq : 0 < q ∧ q < 1) (J : ℕ) (K : ℝ)
    (hJ : (J : ℝ) ≤ K/2)
    (hMean : K ≤ ∫ ω, ((crossingStarts (boxCut W (fallingAxis m α) (fallingBox s m α))
      (LeftGate (fallingAxis m α) (fallingBox s m α))
      (RightGate (fallingAxis m α) (fallingBox s m α)) ω).card : ℝ) ∂iidLaw q hq) :
    (iidLaw q hq).real (AxialSeed.fallingSupply s m J)ᶜ ≤ Real.exp (-K/1536) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (gate_count_lower_tail _ _ _ q hq K hMean)
  intro ω h
  apply Set.mem_ofPred_eq.mpr
  have hCount : (crossingStarts (boxCut W (fallingAxis m α) (fallingBox s m α))
      (LeftGate (fallingAxis m α) (fallingBox s m α))
      (RightGate (fallingAxis m α) (fallingBox s m α)) ω).card < J :=
    not_le.mp (fun hn ↦ h (falling_supply_from_projected_count (W := W) hs hm hm₁ hα hα₁ hUnit ω J hn))
  exact (Nat.cast_lt.mpr hCount).le.trans hJ

private theorem measure_of_failure {E : Set Config} (q : ℝ) (hq : 0 < q ∧ q < 1)
    {δ : ℝ} (h : (iidLaw q hq).real Eᶜ ≤ δ) : 1-δ ≤ (iidLaw q hq).real E := by
  have hu := measureReal_union_le (μ := iidLaw q hq) E Eᶜ
  rw [Set.union_compl_self,probReal_univ] at hu
  linarith

/-- Actual shallow input to a second iteration, now in projected-box form. -/
theorem projected_shallow_axial_mean {W : Finset Vertex} {s : ℤ} {m α : ℝ}
    (hs : 20 ≤ s) (hm : 0 ≤ m) (hm₁ : m ≤ 3/5) (hα : 1/2 ≤ α) (hα₁ : α ≤ 1)
    (hUnit : α^2+(m*α)^2=1) (q : ℝ) (hq : 0 < q ∧ q < 1) (J : ℕ) (K : ℝ)
    (hJ : (J : ℝ) ≤ K/2)
    (hMean : K ≤ ∫ ω, ((crossingStarts (boxCut W (risingAxis m α) (risingBox s α))
      (LeftGate (risingAxis m α) (risingBox s α))
      (RightGate (risingAxis m α) (risingBox s α)) ω).card : ℝ) ∂iidLaw q hq) :
    (J : ℝ)*(1-Real.exp (-K/1536)) ≤
      ∫ ω, ((crossingStarts (boxCut (AxialSeed.shallowCut s) axialDirection (axialSeedBox s (15*s)))
        (LeftGate axialDirection (axialSeedBox s (15*s)))
        (RightGate axialDirection (axialSeedBox s (15*s))) ω).card : ℝ) ∂iidLaw q hq := by
  have h := rising_supply_failure_of_mean hs hm (hm₁.trans (by norm_num)) hα hα₁ hUnit q hq J K hJ hMean
  have hl := (mul_le_mul_of_nonneg_left (measure_of_failure q hq h) (Nat.cast_nonneg J)).trans
    (AxialSeed.shallow_axial_mean (show 0 ≤ s by omega) hm hm₁ q hq J)
  simpa only [axial_projection_card,AxialSeed.shallowCut] using hl

/-- Actual steep axial input, with the two source events obtained by
concentration in the exact prolonged boxes. -/
theorem projected_steep_axial_mean {W₁ W₂ : Finset Vertex} (w : ℕ) {m α : ℝ}
    (hm : 3/5 ≤ m) (hm₁ : m ≤ 1) (hα : 1/2 ≤ α) (hα₁ : α ≤ 1)
    (hUnit : α^2+(m*α)^2=1) (q : ℝ) (hq : 0 < q ∧ q < 1) (J U : ℕ) (K M : ℝ)
    (hCap : (Fintype.card PackingExits.GridIndex : ℝ) * κ q hq w ≤ M) (hU : 2*M ≤ U)
    (hJ : (J : ℝ) ≤ K/2) (hs : 20 ≤ 4*(2 : ℤ)^w)
    (hRising : let s : ℤ := 4*(2 : ℤ)^w
      K ≤ ∫ ω, ((crossingStarts (boxCut W₁ (risingAxis m α) (risingBox s α))
        (LeftGate (risingAxis m α) (risingBox s α))
        (RightGate (risingAxis m α) (risingBox s α)) ω).card : ℝ) ∂iidLaw q hq)
    (hFalling : let s : ℤ := 4*(2 : ℤ)^w
      K ≤ ∫ ω, ((crossingStarts (boxCut W₂ (fallingAxis m α) (fallingBox s m α))
        (LeftGate (fallingAxis m α) (fallingBox s m α))
        (RightGate (fallingAxis m α) (fallingBox s m α)) ω).card : ℝ) ∂iidLaw q hq) :
    let s : ℤ := 4*(2 : ℤ)^w
    (J : ℝ)^2*(1-2*Real.exp (-K/1536)-Real.exp (-M/192)) ≤
      4*(finiteEnergy q).toReal*(U+2) *
        ∫ ω, ((crossingStarts (boxCut (AxialSeed.steepCut s) axialDirection (axialSeedBox s (11*s)))
          (LeftGate axialDirection (axialSeedBox s (11*s)))
          (RightGate axialDirection (axialSeedBox s (11*s))) ω).card : ℝ) ∂iidLaw q hq := by
  let s : ℤ := 4*(2 : ℤ)^w
  let E := Real.exp (-K/1536)
  have hl := rising_supply_failure_of_mean hs (show 0 ≤ m by linarith) hm₁ hα hα₁ hUnit q hq J K hJ hRising
  have hr := falling_supply_failure_of_mean hs hm hm₁ hα hα₁ hUnit q hq J K hJ hFalling
  have h := AxialSeed.steep_axial_mean q hq w m hm hm₁ J U (mesh := 1) (ε := 0) (by norm_num)
    M E E hCap hU hl hr
  have hCard (ω : Config) :
      (seedCrossings (AxialSeed.steepCut s) (0,0) 1 0 (AxialSeed.scaledAxialTemplate s (11*s) 1 0) ω).card =
        (crossingStarts (boxCut (AxialSeed.steepCut s) axialDirection (axialSeedBox s (11*s)))
          (LeftGate axialDirection (axialSeedBox s (11*s)))
          (RightGate axialDirection (axialSeedBox s (11*s))) ω).card := by
    exact (AxialSeed.scaledAxialTemplate_card s (11*s) (mesh := 1) (ε := 0) (by norm_num) ω).trans
      (axial_projection_card s (11*s) ω).symm
  have hMeanEq :
      (∫ ω, ((seedCrossings (AxialSeed.steepCut s) (0,0) 1 0
        (AxialSeed.scaledAxialTemplate s (11*s) 1 0) ω).card : ℝ) ∂iidLaw q hq) =
        ∫ ω, ((crossingStarts (boxCut (AxialSeed.steepCut s) axialDirection (axialSeedBox s (11*s)))
          (LeftGate axialDirection (axialSeedBox s (11*s)))
          (RightGate axialDirection (axialSeedBox s (11*s))) ω).card : ℝ) ∂iidLaw q hq :=
    integral_congr_ae (ae_of_all _ fun ω ↦ congrArg (fun n : ℕ ↦ (n : ℝ)) (hCard ω))
  change (J : ℝ)^2*(1-E-E-Real.exp (-M/192)) ≤ _ at h
  rw [hMeanEq] at h
  have he : 1 - 2*E - Real.exp (-M/192) = 1 - E - E - Real.exp (-M/192) := by ring
  change (J : ℝ)^2*(1-2*E-Real.exp (-M/192)) ≤ _
  rwa [he]

end Lorentz.RectangleElongation
