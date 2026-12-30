import LorentzMirror.Affine.PhysicalFaceScoreAverage
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine

open Moments DirectedNetwork

noncomputable section

variable {Ω A : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype A] [Nonempty A] {d : ℕ}
    (V : Ω → Moments.CutVolume d) (ω : Ω → Environment d) (core : Ω → Finset (Site d))
    (O : ∀ o, (V o).Orientation (ω o) (core o))
    (w : ∀ o, (V o).Arrow (ω o) (core o) (O o) → ℝ)
    (origin : Site d) (B : ℤ) (face : CutVolume.GridFace d)
    (index : ∀ o, A ≃ ↥(CutVolume.faceBonds (V o) origin B face)) (center : ℝ)

def centeredPhysicalFlux (o : Ω) : ℝ :=
  CutVolume.actualGridFlux (V o) (ω o) (core o) (O o) origin B (w o) face /
    (Fintype.card A : ℝ) - center

def centeredBondScore (o : Ω) (a : A) : ℝ :=
  CutVolume.bondScore (V o) (ω o) (core o) (O o) (w o) (index o a).val - center

theorem centeredPhysicalFlux_eq_average (o : Ω) :
    centeredPhysicalFlux (A := A) V ω core O w origin B face center o =
      (∑ a, centeredBondScore V ω core O w origin B face index center o a) / (Fintype.card A : ℝ) := by
  unfold centeredPhysicalFlux centeredBondScore
  have h : (∑ a, CutVolume.bondScore (V o) (ω o) (core o) (O o) (w o) (index o a).val) =
      CutVolume.actualGridFlux (V o) (ω o) (core o) (O o) origin B (w o) face := by
    rw [CutVolume.actualGridFlux_eq_sum_bondScore, ← Finset.sum_attach (CutVolume.faceBonds (V o) origin B face)]
    exact (index o).sum_comp (fun b => CutVolume.bondScore (V o) (ω o) (core o) (O o) (w o) b.val)
  rw [Finset.sum_sub_distrib,h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sub_div,
    mul_comm _ center,mul_div_assoc,div_self (by positivity),mul_one]

/-- Average the fourth moments of the actual bonds, without assuming
that different bonds are independent or that their scores have one sign. -/
theorem centeredPhysicalFlux_fourth_le (ν : Measure Ω) [IsFiniteMeasure ν]
    (J : ℝ) (hfour : ∀ a, (∫ o, (centeredBondScore V ω core O w origin B face index center o a)^4 ∂ν) ≤ J) :
    (∫ o, (centeredPhysicalFlux (A := A) V ω core O w origin B face center o)^4 ∂ν) ≤ J := by
  let U := centeredPhysicalFlux (A := A) V ω core O w origin B face center
  let v := centeredBondScore V ω core O w origin B face index center
  let n : ℝ := Fintype.card A
  have hn : 0 < n := by dsimp [n]; positivity
  have hi (g : Ω → ℝ) : Integrable g ν := Integrable.of_finite
  have hJ (o : Ω) : U o ^ 4 ≤ n⁻¹ * ∑ a, (v o a)^4 := by
    have hweights : (∑ _a : A, n⁻¹) = 1 := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_inv_cancel₀ hn.ne'
    have hcv : ConvexOn ℝ Set.univ (fun z : ℝ => z^(4 : ℕ)) :=
      Even.convexOn_pow (by decide : Even 4)
    have h := hcv.map_sum_le (t := (Finset.univ : Finset A)) (w := fun _ => n⁻¹)
      (p := v o) (fun _ _ => inv_nonneg.mpr hn.le) hweights (fun _ _ => Set.mem_univ _)
    rw [show U o = _ from centeredPhysicalFlux_eq_average V ω core O w origin B face index center o]
    change ((∑ a, v o a) / n)^4 ≤ n⁻¹ * ∑ a, (v o a)^4
    simp only [smul_eq_mul, ← Finset.mul_sum] at h
    rw [← inv_mul_eq_div]
    exact h
  calc
    _ ≤ ∫ o, n⁻¹ * ∑ a, (v o a)^4 ∂ν := integral_mono (hi _) (hi _) hJ
    _ = n⁻¹ * ∑ a, ∫ o, (v o a)^4 ∂ν := by
      rw [integral_const_mul,integral_finsetSum _ (fun _ _ => hi _)]
    _ ≤ n⁻¹ * (n*J) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n] using
        (Finset.sum_le_sum (s := (Finset.univ : Finset A)) fun a _ => hfour a)
    _ = J := by rw [← mul_assoc, inv_mul_cancel₀ hn.ne',one_mul]

/-- Center a physical bond score using the same finite volume law. -/
theorem centeredBondScore_fourth_le (ν : Measure Ω) [IsProbabilityMeasure ν]
    (a : A) (J : ℝ)
    (hfour : (∫ o, |CutVolume.bondScore (V o) (ω o) (core o) (O o) (w o) (index o a).val|^4 ∂ν) ≤ J) :
    (∫ o, (centeredBondScore V ω core O w origin B face index center o a)^4 ∂ν) ≤
      8*(J+center^4) := by
  let x (o : Ω) := CutVolume.bondScore (V o) (ω o) (core o) (O o) (w o) (index o a).val
  have hi (f : Ω → ℝ) : Integrable f ν := Integrable.of_finite
  calc
    _ ≤ ∫ o, 8*(|x o|^4+center^4) ∂ν := by
      apply integral_mono (hi _) (hi _)
      intro o
      change (x o-center)^4 ≤ 8*(|x o|^4+center^4)
      have h₁ : (x o-center)^2 ≤ 2*((x o)^2+center^2) := by nlinarith only [sq_nonneg (x o+center)]
      have h₂ := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
      have h₃ : ((x o)^2+center^2)^2 ≤ 2*((x o)^4+center^4) :=
        by nlinarith only [sq_nonneg ((x o)^2-center^2)]
      simp only [show (4 : ℕ) = 2*2 by decide,pow_mul,sq_abs]
      nlinarith only [h₂,h₃]
    _ = 8*((∫ o, |x o|^4 ∂ν)+center^4) := by
      rw [integral_const_mul,integral_add (hi _) (hi _),integral_const,probReal_univ,one_smul]
    _ ≤ _ := by linarith only [hfour]

/-- Put the two-root comparison and the actual fourth moments together
on the original physical flux. The route weight can depend on the
same marked and cut environment as the flux. -/
theorem weighted_physicalFlux_of_pair_bound (ν : Measure Ω) [IsFiniteMeasure ν]
    (W : Ω → ℝ) (hW : ∀ o, 0 ≤ W o) (M J δ Q : ℝ)
    (hroute : (∫ o, (W o)^4 ∂ν) ≤ M)
    (hfour : ∀ a, (∫ o, (centeredBondScore V ω core O w origin B face index center o a)^4 ∂ν) ≤ J)
    (hpair : (∫ o, (centeredPhysicalFlux (A := A) V ω core O w origin B face center o)^2 ∂ν) ≤ √δ * √Q) :
    (∫ o, W o * (centeredPhysicalFlux (A := A) V ω core O w origin B face center o)^2 ∂ν) ≤
      √(√M * √J) * √(√δ * √Q) := by
  let U := centeredPhysicalFlux (A := A) V ω core O w origin B face center
  have hp (f : Ω → ℝ) : MemLp f 2 ν :=
    (SimpleFunc.ofFinite f).memLp_of_isFiniteMeasure 2 ν
  have h := annealed_weighted_face_error W U (ae_of_all _ hW)
    (hp _) (hp _) (hp _) (hp _)
  refine h.trans (mul_le_mul ?_ (Real.sqrt_le_sqrt hpair) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (Real.sqrt_le_sqrt hroute)
    (Real.sqrt_le_sqrt (centeredPhysicalFlux_fourth_le V ω core O w origin B face index center ν J hfour))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end
end LorentzMirror.Affine
