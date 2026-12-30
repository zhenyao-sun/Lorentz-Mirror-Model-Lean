module

public import Lorentz.LowerUAxialTemplates
public import Lorentz.BackwardRegularity

@[expose] public section

namespace Lorentz.Geometry

open MeasureTheory Lorentz.LocalCounts Lorentz.ArmCollisionSums

/-- A U-template at any chosen dyadic unit has the needed upper mean
when smaller-scale packing is controlled by the backward comparison.
The mesh exponent is (w+6), with rectangle parameter (4 · 2^w). -/
theorem lowerUCut_mean_le_of_backwardPackingBound (q : ℝ) (hq : 0 < q ∧ q < 1)
    (B : ℝ) (hb : BackwardPackingBound q hq B) {w k : ℕ} (hwk : w ≤ k) (x y : ℤ) :
    let m : ℕ := 4 * 2^w
    (∫ ω, (longCount (lowerUCut x y m) Set.univ (m : ℝ) ω : ℝ) ∂iidLaw q hq) ≤
      ((Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ) * B * (2 : ℝ)^(k-w)) * κ q hq k := by
  intro m
  have hl := lowerUCut_mean_longCount_le_local q hq w x y
  have hc : 0 ≤ (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ) := by positivity
  exact hl.trans ((mul_le_mul_of_nonneg_left (hb w k hwk) hc).trans_eq (by ring))

/-- The uniform quantitative tail at a general unit, using any proved
crossing means for the exact port rectangles. For each fixed gap
(k-w), the resulting exponent is a constant times the original
packing mean at (k). -/
theorem lowerU_mesh_return_bound (q : ℝ) (hq : 0 < q ∧ q < 1)
    (B : ℝ) (hB : 0 ≤ B) (hb : BackwardPackingBound q hq B)
    {w k : ℕ} (hwk : w ≤ k) (near : Vertex) (inside : Finset Vertex) (c : ℝ)
    (hc : 0 < c) (hK : 3072 ≤ κ q hq k) (hcK : 65536 ≤ c*κ q hq k)
    (hsub : let m : ℕ := 4 * 2^w
      lowerUCut (supportingTangentIndex near.1 (16*m) * (16*m : ℕ))
        (lowerSupportRow near.2 (16*m)) m ⊆ inside)
    (hline : ∀ z ∈ inside, lowerSupportRow near.2 (16*(4*2^w)) < z.2)
    (hMean : let m : ℕ := 4 * 2^w
      let x : ℤ := supportingTangentIndex near.1 (16*m) * (16*m : ℕ)
      let y := lowerSupportRow near.2 (16*m)
      (c * κ q hq k ≤ ∫ ω, (orientedWindowCount (lowerULeft x y m)
        (lowerULeftTest x y m) ω : ℝ) ∂iidLaw q hq) ∧
      (c * κ q hq k ≤ ∫ ω, (orientedWindowCount (lowerUCenter x y m)
        (lowerUCenterTest x y m) ω : ℝ) ∂iidLaw q hq) ∧
      (c * κ q hq k ≤ ∫ ω, (orientedWindowCount (lowerURight x y m)
        (lowerURightTest x y m) ω : ℝ) ∂iidLaw q hq)) :
    let m : ℕ := 4 * 2^w
    let D : ℝ := (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ) * B * (2 : ℝ)^(k-w)
    let ζ := c^3 / (512 * (finiteEnergy q).toReal^2 * (4*D+16)^2)
    (iidLaw q hq).real {ω | ((lowerReturnStarts inside near (16*m) ω).card : ℝ) ≤
      ζ * κ q hq k / 2} ≤ Real.exp (-(ζ*κ q hq k)/1536) := by
  intro m D ζ
  let x : ℤ := supportingTangentIndex near.1 (16*m) * (16*m : ℕ)
  let y := lowerSupportRow near.2 (16*m)
  have hL := lowerUCut_mean_le_of_backwardPackingBound q hq B hb hwk x y
  exact lowerU_return_bound_scaled near m (by dsimp [m]; positivity) inside q hq c D (κ q hq k)
    hc (by dsimp [D]; positivity) hK hcK hsub hline ⟨hMean.1,hMean.2.1,hMean.2.2,hL⟩

end Lorentz.Geometry
