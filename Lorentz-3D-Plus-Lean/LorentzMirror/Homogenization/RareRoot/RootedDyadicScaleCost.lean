import LorentzMirror.Homogenization.RareRoot.RootedRouteVariationMoment
import LorentzMirror.Homogenization.RootedDyadic

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter
open scoped Classical ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

/-- The physical grid coefficient times the two moment factors has
the two summable scales of (26). -/
theorem rootedDyadic_cost_scale (d : ℕ) {s prob J E N : ℝ}
    (hs : 0 < s) (hprob : 0 ≤ prob) (hJ : 0 ≤ J) (hE : 0 ≤ E) (hN : 0 ≤ N) :
    (10*s/s^d) * (Real.sqrt (E * (J * (1+prob*s^d))) * Real.sqrt (N*s^d)) ≤
      (10*Real.sqrt E*Real.sqrt N) * (Real.sqrt J * (s^(1-(d:ℝ)/2) + Real.sqrt prob*s)) := by
  let a := s^((d:ℝ)/2)
  have ha : 0 < a := Real.rpow_pos_of_pos hs _
  have ha₂ : a^2 = s^d := by
    dsimp [a]
    rw [← Real.rpow_natCast (s ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hs.le]
    rw [show ((d : ℝ) / 2 * (2 : ℕ) : ℝ) = d by norm_num]
    exact Real.rpow_natCast _ _
  have has : Real.sqrt (s^d) = a := by rw [← ha₂,Real.sqrt_sq ha.le]
  have hascale : s/a = s^(1-(d:ℝ)/2) := by
    unfold a
    rw [Real.rpow_sub hs,Real.rpow_one]
  have hsqrt : Real.sqrt (1+prob*s^d) ≤ 1 + Real.sqrt prob * a := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [← ha₂]
    have hsq := Real.sq_sqrt hprob
    have hz : 0 ≤ Real.sqrt prob * a := mul_nonneg (Real.sqrt_nonneg _) ha.le
    calc
      1 + prob*a^2 = 1 + (Real.sqrt prob * a)^2 := by rw [mul_pow,hsq]
      _ ≤ (1 + Real.sqrt prob * a)^2 := by nlinarith only [hz]
  rw [Real.sqrt_mul hE,Real.sqrt_mul hJ,Real.sqrt_mul hN,has,← ha₂]
  rw [← hascale]
  calc
    _ = (10*Real.sqrt E*Real.sqrt N) * (Real.sqrt J * ((s/a) * Real.sqrt (1+prob*a^2))) := by
      field_simp [ha.ne']
    _ ≤ _ := by
      have hh : Real.sqrt (1+prob*a^2) ≤ 1 + Real.sqrt prob*a := by rwa [ha₂]
      have he : (s/a) * (1 + Real.sqrt prob*a) = s/a + Real.sqrt prob*s := by
        field_simp [ha.ne']
      rw [← he]
      gcongr

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The original-law single-step dyadic cost, in explicit physical
constants. The bound holds on the same good event used at all scales. -/
theorem escapingSignedPalm_anchorMean_step_scale_le
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (k : Fin d → ℝ) (ε : ℝ)
    (ref : Port d) (r : PositiveRootSlot d)
    (hθ : environmentLaw d p {ω | Nonreturning ω r.state} ≠ 0)
    (hθf : environmentLaw d p {ω | Nonreturning ω r.state} ≠ ⊤)
    (hrCell : r.1 ∈ CutVolume.cellSites 0 B) (scale outer H : ℕ) (hscale : 0 < scale)
    (h₁ : scale ≤ outer) (h₂ : outer ≤ 2*scale)
    (G : Set (RootedSignedSample b d))
    (hfit : ∀ z ∈ G, rootedDyadicRouteGood (B := B) L M K h scale z)
    (hcap : ∀ z ∈ G, (groundedCoarseCutSlots B scale (sampleCut z.1)).card ≤ H)
    (J c : ℝ) (hJ : 0 ≤ J) (hc : 0 ≤ c)
    (hH : (H : ℝ) ≤ J*(1+(rate : ℝ)*(scale : ℝ)^d))
    (hload :
      let R := groundedComparisonRadius B scale
      let corner : Site d := fun _ => -(R : ℤ)
      (∫⁻ z, originalWindowLoadSq (B := B) (b := b) L M K h corner (2*R+1)
        (exclusionCubeEdges 0 (2*scale)) z ∂escapingSignedPalm p rate r.state rank) ≤
        ENNReal.ofReal (c * ((2*R+1 : ℕ) : ℝ)^d)) :
    let θ := (environmentLaw d p {ω | Nonreturning ω r.state}).toReal
    let f := groundedFourierPayoff k ε
    let μ := escapingSignedPalm (b := b) p rate r.state rank
    (∫⁻ z, if z ∈ G then ENNReal.ofReal
      ‖rootedAnchorMean (B := B) L M K h rank f ref 0 scale z -
        rootedAnchorMean (B := B) L M K h rank f ref 0 outer z‖ else 0 ∂μ) ≤
      ENNReal.ofReal ((10 * Real.sqrt ((24*d : ℝ) * (B : ℝ)^d / θ) *
        Real.sqrt (c * (11*B : ℝ)^d)) *
        (Real.sqrt J * ((scale : ℝ)^(1-(d:ℝ)/2) + Real.sqrt (rate : ℝ)*(scale : ℝ)))) := by
  intro θ f μ
  let D : ℝ := c * ((2*groundedComparisonRadius B scale+1 : ℕ) : ℝ)^d
  let E : ℝ := (24*d : ℝ) * (B : ℝ)^d / θ
  let N : ℝ := c * (11*B : ℝ)^d
  let W : ℝ := ((2*groundedComparisonRadius B scale+1 : ℕ) : ℝ)
  let C : ℝ := 2 * ((4*scale+1 : ℕ) : ℝ) / (((2*scale+1 : ℕ) : ℝ)^d)
  have hθp : 0 < θ := ENNReal.toReal_pos hθ hθf
  have hθe : ENNReal.ofReal θ = environmentLaw d p {ω | Nonreturning ω r.state} :=
    ENNReal.ofReal_toReal hθf
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hS : 0 < (scale : ℝ) := by exact_mod_cast hscale
  have hB : 0 < (B : ℝ) := by exact_mod_cast NeZero.pos B
  have hcoef : C ≤ 10 * (scale : ℝ) / (scale : ℝ)^d := by
    have hnum : (2 : ℝ) * ((4*scale+1 : ℕ) : ℝ) ≤ 10 * (scale : ℝ) := by
      push_cast
      linarith [show (1 : ℝ) ≤ scale by exact_mod_cast hscale]
    have hden : (scale : ℝ)^d ≤ (((2*scale+1 : ℕ) : ℝ)^d) := by
      apply pow_le_pow_left₀ hS.le
      push_cast
      linarith
    dsimp [C]
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have hW : W ≤ (11*B : ℝ) * (scale : ℝ) := by
    have h₁ : B ≤ B*scale := Nat.le_mul_of_pos_right B hscale
    have h₂ : 1 ≤ B*scale := (Nat.mul_pos (NeZero.pos B) hscale)
    have hn : 2*groundedComparisonRadius B scale+1 ≤ 11*B*scale := by
      unfold groundedComparisonRadius
      nlinarith only [h₁,h₂]
    dsimp [W]
    exact_mod_cast hn
  have hDp : D ≤ N*(scale : ℝ)^d := by
    unfold D N
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [W]; positivity) hW _) hc
  have hBase := escapingSignedPalm_anchorMean_step_lintegral_le L M K h rank hr hb p rate hpos
    k ε ref r hθ hrCell scale outer H hscale h₁ h₂ G hfit hcap (ENNReal.ofReal D) ENNReal.ofReal_ne_top hload
  refine hBase.trans ?_
  rw [← hθe,← ENNReal.ofReal_div_of_pos hθp,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),ENNReal.ofReal_rpow_of_nonneg hD (by norm_num),
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  have hEeq : (24 * (d:ℝ) * (H:ℝ) * (B:ℝ)^d) / θ = E * H := by
    dsimp [E]
    ring
  rw [hEeq]
  refine (mul_le_mul hcoef (mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH hE))
    (Real.sqrt_le_sqrt hDp) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (by positivity) (by positivity)).trans ?_
  exact rootedDyadic_cost_scale d hS rate.property.1 hJ hE hN

end LorentzMirror.Homogenization
